#!/usr/bin/env python3
"""Driver for the AWS-LC <-> OpenSSL 4.1.1 DTLS 1.3 matrix (run by ../../run_dtls13_interop_integration.sh).

Reads openssl/cases.tsv (tab separated, '#' lines ignored):
  id role peer cipher group cert flags schedule expected opts checks
The first nine columns are the ones run_case.sh uses (see ../run_case.sh).
  role      role of the AWS-LC endpoint; the peer takes the other
  flags     "a:<awslc_dtls flags>;p:<peer flags>"; {sess} {out} are replaced
  schedule  proxy schedule ("-" none); looked up as given, interop/openssl/, interop/schedules/
  expected  pass | unsupported | known-bug:<id> | peer-bug:<id>
  opts      shlex tokens key=value:
              pin=SCRIPT   stdin script for the peer (see below), pin2=... for step 2..N
              flags2=...   flags for step 2 (flags3 ...), steps=N connections in sequence
              timeout=S    per endpoint wall limit (default 25)
              okre=REGEX   regex the peer log must match ("-" disables); default from peer.env
              px=1         force the passthrough proxy (wire log) even when schedule is "-"
              seed=N       proxy seed
  checks    ' ~~ ' separated python expressions, all must be true. Names: peer, aw (text of
            the logs), r (last RESULT dict), rs (all), px (proxy dgram records), m(re,text),
            cnt(re,text), steps.
Peer stdin script (pin), '|' separated:
  w:SEC  sleep   L:TEXT  send a line   K / k  KeyUpdate request/no-request line (s_client, s_server)
  W:REGEX[:SEC]  wait for REGEX in the peer log   A:REGEX  wait for REGEX in the AWS-LC log
  B:LINES:SIZE:DELAY_MS  bulk lines   EOF  close stdin   (stdin stays open until the case ends)
Usage: ossl_run.py [--id REGEX] [--reruns N] [--seed N] [--out DIR] [--jobs 1] [--file F]
"""
import argparse, json, os, random, re, shlex, shutil, signal, socket, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wire
import decrypt
IOP = os.path.dirname(HERE)
OUTROOT = os.environ.get("DTLS13_INTEROP_OUT", os.path.join(IOP, "out"))
PEERS = os.environ.get("DTLS13_INTEROP_PEERS", os.path.join(IOP, "peers"))
AWSLC = os.environ.get("AWSLC_DTLS", os.path.join(OUTROOT, "bin/awslc_dtls"))
PROXY = os.path.join(IOP, "proxy/proxy")
CERTS = os.path.join(IOP, "certs")

# CertificateVerify signature algorithm in an `openssl -trace` log
CV_RE = (r"CertificateVerify, Length=\d+\s+message_seq=\d+, fragment_offset=\d+, "
         r"fragment_length=\d+\s+Signature Algorithm: (\S+)")

DEFAULT_PIN = {
    "server": "W:CIPHER is:10|w:0.3|L:hello from openssl server",
    "client": "W:[NR][a-z]+, [A-Za-z0-9.]*, Cipher:15|w:0.3|L:hello from openssl client",
}


def load_peer(peer):
    names = ["PEER_SERVER_CMD", "PEER_CLIENT_CMD", "PEER_READY_REGEX", "PEER_OK_REGEX_SERVER",
             "PEER_OK_REGEX_CLIENT", "PEER_ENV"]
    sh = f'HERE={IOP}; . {IOP}/{peer}/peer.env; ' + \
        ''.join(f'printf "%s\\0" "${{{n}}}"; ' for n in names)
    out = subprocess.run(["bash", "-c", sh], capture_output=True, check=True).stdout.decode()
    vals = out.split("\0")
    return dict(zip(names, vals))


def free_port():
    for _ in range(200):
        p = random.randint(41000, 59000)
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.bind(("127.0.0.1", p))
            s.close()
            return p
        except OSError:
            s.close()
    raise RuntimeError("no free port")


def parse_result(line):
    d = {}
    for tok in line.split()[1:]:
        if "=" in tok:
            k, v = tok.split("=", 1)
            d[k] = v
    return d


class Case:
    def __init__(self, row):
        row = row + [""] * (11 - len(row))
        (self.id, self.role, self.peer, self.cipher, self.group, self.cert, self.flags,
         self.sched, self.expected, opts, checks) = row[:11]
        self.opts = {}
        for t in shlex.split(opts or ""):
            if "=" in t:
                k, v = t.split("=", 1)
                self.opts[k] = v
        self.checks = [c.strip() for c in checks.split(" ~~ ") if c.strip()] if checks else []

    def steps(self):
        return int(self.opts.get("steps", "1"))

    def step_flags(self, i):
        if i == 0:
            return self.flags
        return self.opts.get(f"flags{i + 1}", self.flags)


def split_flags(f):
    a = p = ""
    for part in (f or "").split(";"):
        if part.startswith("a:"):
            a += " " + part[2:]
        elif part.startswith("p:"):
            p += " " + part[2:]
        elif part.strip() and part.strip() != "-":
            a += " " + part
    return a, p


class Runner:
    def __init__(self, case, outdir, seed, tag=""):
        self.c = case
        self.out = outdir
        self.seed = int(case.opts.get("seed", seed))
        self.tag = tag
        self.base = os.path.join(outdir, case.id + tag)
        self.pids = []
        self.peer_cfg = load_peer(case.peer)

    # ----- placeholder expansion -----
    def expand(self, tmpl, pflags, port, target, kl, inter):
        cert = os.path.join(CERTS, self.c.cert + ".pem")
        key = os.path.join(CERTS, self.c.cert + ".key")
        leaf = os.path.join(CERTS, self.c.cert + ".leaf.pem")
        if not os.path.exists(leaf):
            leaf = cert
        ca = os.path.join(CERTS, "ca.pem")
        c, g = self.c.cipher, self.c.group
        t = tmpl

        def opt(m):
            name, flag = m.group(1), m.group(2)
            val = {"cipher": c, "group": g, "inter": inter}.get(name, "")
            return f"{flag} {val}" if val and val != "-" else ""

        t = re.sub(r"\{([a-z]+)_opt:([^}]*)\}", opt, t)
        rep = {"port": port, "target_port": target, "cert": cert, "leaf": leaf, "key": key,
               "ca": ca, "keylog": kl, "pflags": pflags, "cipher": c, "group": g, "inter": inter or "",
               "clientcert": os.path.join(CERTS, "client-ecdsa-p256.pem"),
               "clientkey": os.path.join(CERTS, "client-ecdsa-p256.key"),
               "sess": self.base + ".sess", "out": self.base}
        for k, v in rep.items():
            t = t.replace("{" + k + "}", str(v))
        return t

    def sub_flags(self, s):
        for k, v in (("{sess}", self.base + ".sess"), ("{out}", self.base),
                     ("{clientcert}", os.path.join(CERTS, "client-ecdsa-p256.pem")),
                     ("{clientkey}", os.path.join(CERTS, "client-ecdsa-p256.key")),
                     ("{rsacert}", os.path.join(CERTS, "client-rsa2048.pem")),
                     ("{rsakey}", os.path.join(CERTS, "client-rsa2048.key")),
                     ("{certs}", CERTS)):
            s = s.replace(k, v)
        return s

    # ----- process helpers -----
    def spawn(self, argv, logf, stdin=None, env=None):
        e = dict(os.environ)
        if env:
            e.update(env)
        p = subprocess.Popen(argv, stdout=logf, stderr=subprocess.STDOUT, stdin=stdin,
                             start_new_session=True, env=e)
        self.pids.append(p)
        return p

    def kill_all(self):
        for p in self.pids:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except Exception:
                pass
        for p in self.pids:
            try:
                p.wait(timeout=2)
            except Exception:
                pass

    def peer_cmd(self, role, pflags, port, target, kl, inter, step=0):
        tmpl = self.peer_cfg["PEER_SERVER_CMD" if role == "server" else "PEER_CLIENT_CMD"]
        cmd = self.expand(tmpl, pflags, port, target, kl, inter)
        pv = {"1.2": "-dtls1_2", "any": "-dtls"}.get(self.c.opts.get("peerver" if step == 0 else f"peerver{step + 1}",
                                                                      self.c.opts.get("peerver", "")))
        if pv:   # opts peerver=1.2|any replaces the peer's default -dtls1_3
            cmd = cmd.replace(" -dtls1_3 ", f" {pv} ", 1)
        env = {}
        for kv in shlex.split(self.peer_cfg["PEER_ENV"]):
            if "=" in kv:
                k, v = kv.split("=", 1)
                env[k] = v
        return shlex.split(cmd), env

    def stdin_script(self, script, peerlog, awlog, pipe):
        def fsize(path):
            try:
                return os.path.getsize(path)
            except OSError:
                return 0
        start = {"W": fsize(peerlog), "A": fsize(awlog)}   # only look at output produced by this step

        dbg = open(peerlog[:-len(".peer.log")] + ".stdin.log", "a", buffering=1)
        t00 = time.time()

        def run():
            try:
                for tok in script.split("|"):
                    tok = tok.strip("\n")
                    if not tok:
                        continue
                    dbg.write(f"{time.time() - t00:7.3f} {tok[:60]}\n")
                    if tok.startswith("w:"):
                        time.sleep(float(tok[2:]))
                    elif tok.startswith("L:"):
                        pipe.write((tok[2:] + "\n").encode()); pipe.flush()
                    elif tok in ("K", "k"):
                        pipe.write((tok + "\n").encode()); pipe.flush()
                    elif tok.startswith("W:") or tok.startswith("A:"):
                        body = tok[2:]
                        tmo = 10.0
                        mm = re.match(r"^(.*):(\d+(?:\.\d+)?)$", body)
                        if mm:
                            body, tmo = mm.group(1), float(mm.group(2))
                        path = peerlog if tok[0] == "W" else awlog
                        end = time.time() + tmo
                        while time.time() < end:
                            try:
                                if re.search(body, open(path, errors="replace").read()[start[tok[0]]:]):
                                    break
                            except OSError:
                                pass
                            time.sleep(0.05)
                    elif tok.startswith("B:"):
                        parts = tok.split(":")     # B:LINES:SIZE:DELAY_MS[:flush] ("flush": one write per line)
                        n, size, dl = int(parts[1]), int(parts[2]), float(parts[3]) / 1000.0
                        every = 1 if len(parts) > 4 else 8
                        line = ("b" * (size - 1) + "\n").encode()
                        nxt = time.time()
                        for i in range(n):
                            pipe.write(line)
                            if i % every == every - 1:
                                pipe.flush()
                            nxt += dl
                            d = nxt - time.time()
                            if d > 0:
                                time.sleep(d)
                        pipe.flush()
                    elif tok == "EOF":
                        pipe.close()
                        return
            except (BrokenPipeError, ValueError):
                pass
        t = threading.Thread(target=run, daemon=True)
        t.start()
        return t

    # ----- one case -----
    def run(self):
        c = self.c
        os.makedirs(self.out, exist_ok=True)
        tmo = int(c.opts.get("timeout", "25"))
        steps = c.steps()
        kl = self.base + ".keylog"
        for ext in (".keylog", ".sess", ".pcap", ".proxy.jsonl", ".stdin.log", ".strace"):
            try:
                os.remove(self.base + ext)
            except OSError:
                pass
        la, lp, lx = self.base + ".awslc.log", self.base + ".peer.log", self.base + ".proxy.log"
        for f in (la, lp, lx):
            open(f, "w").close()
        inter = os.path.join(CERTS, c.cert + ".inter.pem")
        inter = inter if os.path.exists(inter) else ""
        port = free_port()
        target = port
        t0 = time.time()
        use_proxy = (c.sched not in ("-", "")) or c.opts.get("px") == "1"
        self.proxy_cmd = None
        awlog = open(la, "ab", buffering=0)
        plog = open(lp, "ab", buffering=0)
        aw_role = c.role
        peer_role = "client" if aw_role == "server" else "server"
        a_common = ["--timeout", str(tmo), "-v", "--keylog", kl]
        if c.cipher != "-":
            a_common += ["--cipher", c.cipher]
        if c.group != "-":
            a_common += ["--groups", c.group]
        cert = os.path.join(CERTS, c.cert + ".pem")
        key = os.path.join(CERTS, c.cert + ".key")
        ca = os.path.join(CERTS, "ca.pem")
        aflags0, _ = split_flags(self.sub_flags(c.flags))
        procs = {}
        peer_ok = self.peer_cfg["PEER_OK_REGEX_SERVER" if peer_role == "server" else "PEER_OK_REGEX_CLIENT"]
        # NOTE: PEER_OK_REGEX_SERVER = what the peer must have seen when the peer was the server
        # (i.e. role==client for AWS-LC), as in run_case.sh.
        peer_ok = self.peer_cfg["PEER_OK_REGEX_SERVER" if aw_role == "client" else "PEER_OK_REGEX_CLIENT"]
        if "okre" in c.opts:
            peer_ok = "" if c.opts["okre"] == "-" else c.opts["okre"]
        rc_list = []
        try:
            def start_proxy():
                nonlocal target
                if not use_proxy:
                    return
                sf = c.sched
                if sf in ("-", ""):
                    sf = os.path.join(IOP, "schedules/passthrough.json")
                elif not os.path.isfile(sf):
                    for d in (HERE, os.path.join(HERE, "schedules"), os.path.join(IOP, "schedules"), IOP):
                        if os.path.isfile(os.path.join(d, sf)):
                            sf = os.path.join(d, sf)
                            break
                pf = self.base + ".proxyport"
                if os.path.exists(pf):
                    os.remove(pf)
                cmd = [PROXY, "--listen", "0", "--upstream", f"127.0.0.1:{port}", "--schedule", sf,
                       "--seed", str(self.seed), "--pcap", self.base + ".pcap", "--log",
                       self.base + ".proxy.jsonl", "--ready-file", pf, "--idle-timeout", str(tmo + 10)]
                self.proxy_cmd = " ".join(shlex.quote(x) for x in cmd)
                self.proxy_p = self.spawn(cmd, open(lx, "wb"))
                for _ in range(100):
                    if os.path.exists(pf) and os.path.getsize(pf) > 0:
                        break
                    time.sleep(0.05)
                target = int(open(pf).read().strip())

            def start_peer(step, role):
                _, pflags = split_flags(self.sub_flags(c.step_flags(step)))
                tgt = port if (step > 0 and c.opts.get("pxonly")) else target   # pxonly=1: the proxy only sees the first connection
                argv, env = self.peer_cmd(role, pflags, port, tgt, kl, inter, step)
                argv = ["stdbuf", "-oL"] + argv
                if os.environ.get("OSSL_PEER_STRACE"):   # debugging aid: strace the peer into <case>.strace
                    argv = ["strace", "-f", "-tt", "-o", self.base + ".strace", "-e",
                            "trace=read,sendto,recvfrom,select,pselect6,poll,ppoll,write"] + argv
                plog.write(f"# step {step + 1}: {' '.join(shlex.quote(x) for x in argv)}\n".encode())
                pin = c.opts.get("pin" if step == 0 else f"pin{step + 1}", DEFAULT_PIN[role])
                if role == "server" and c.peer == "openssl-listener":
                    pin = None
                p = subprocess.Popen(argv, stdout=plog, stderr=subprocess.STDOUT,
                                     stdin=subprocess.PIPE if pin is not None else subprocess.DEVNULL,
                                     start_new_session=True, env={**os.environ, **env})
                self.pids.append(p)
                if pin is not None:
                    self.stdin_script(pin, lp, la, p.stdin)
                if "killpeer" in c.opts:
                    def killer(pp=p, d=float(c.opts["killpeer"])):
                        time.sleep(d)
                        try:
                            os.killpg(pp.pid, signal.SIGKILL)
                        except Exception:
                            pass
                    threading.Thread(target=killer, daemon=True).start()
                return p

            ready_re = self.peer_cfg["PEER_READY_REGEX"]
            if aw_role == "client":
                pp = start_peer(0, "server")
                for _ in range(80):
                    if not ready_re or re.search(ready_re, open(lp, errors="replace").read()):
                        break
                    time.sleep(0.1)
                start_proxy()
                for s in range(steps):
                    if s > 0 and pp.stdin is not None:   # persistent server peer: feed this step's script
                        self.stdin_script(c.opts.get(f"pin{s + 1}", DEFAULT_PIN["server"]), lp, la, pp.stdin)
                    a, _ = split_flags(self.sub_flags(c.step_flags(s)))
                    argv = [AWSLC, "--role", "client", "--port", str(port if (s > 0 and c.opts.get("pxonly")) else target)] + a_common + \
                        ["--ca", ca, "--verify"] + shlex.split(a)
                    awlog.write(f"# step {s + 1}: {' '.join(shlex.quote(x) for x in argv)}\n".encode())
                    p = self.spawn(argv, awlog)
                    try:
                        rc = p.wait(timeout=tmo + 8)
                    except subprocess.TimeoutExpired:
                        os.killpg(p.pid, signal.SIGKILL)
                        rc = 99
                    rc_list.append(rc)
                    time.sleep(0.4)
                time.sleep(0.8)
            else:
                a_srv = shlex.split(aflags0)
                argv = [AWSLC, "--role", "server", "--port", str(port)] + a_common + \
                    ["--cert", cert, "--key", key, "--ca", ca] + a_srv
                if steps > 1 and "--conns" not in argv:
                    argv += ["--conns", str(steps)]
                awlog.write(f"# {' '.join(shlex.quote(x) for x in argv)}\n".encode())
                ap = self.spawn(argv, awlog)
                for _ in range(80):
                    if "LISTENING" in open(la, errors="replace").read():
                        break
                    time.sleep(0.1)
                if not c.opts.get("pxstep"):
                    start_proxy()
                pps = []
                for s in range(steps):
                    if s > 0 and c.opts.get("between"):   # e.g. patch the saved session between the connections
                        cmdb = self.sub_flags(c.opts["between"])
                        subprocess.run(cmdb, shell=True, stdout=plog, stderr=subprocess.STDOUT,
                                       env={**os.environ, "PATH": os.path.join(PEERS, "openssl-install/bin") + ":" + os.environ["PATH"]})
                    if c.opts.get("pxstep") == str(s + 1):   # the proxy only learns one client address: start it for this step
                        start_proxy()
                    pp = start_peer(s, "client")
                    pps.append(pp)
                    # wait for this step's peer to finish or for the AWS-LC side to end
                    end = time.time() + tmo + 5
                    while time.time() < end:
                        if ap.poll() is not None and s == steps - 1:
                            break
                        if pp.poll() is not None:
                            break
                        # RESULT count tells whether awslc finished step s
                        nres = open(la, errors="replace").read().count("\nRESULT ") + \
                            (1 if open(la, errors="replace").read().startswith("RESULT ") else 0)
                        if nres >= s + 1:
                            break
                        time.sleep(0.1)
                    time.sleep(0.5)
                    try:
                        os.killpg(pp.pid, signal.SIGKILL)
                    except Exception:
                        pass
                try:
                    rc = ap.wait(timeout=tmo + 8)
                except subprocess.TimeoutExpired:
                    os.killpg(ap.pid, signal.SIGKILL)
                    rc = 99
                rc_list.append(rc)
            if self.proxy_cmd:
                try:
                    os.killpg(self.proxy_p.pid, signal.SIGTERM)
                    self.proxy_p.wait(timeout=5)
                except Exception:
                    pass
        finally:
            self.kill_all()
        secs = time.time() - t0
        awtxt = open(la, errors="replace").read()
        ptxt = open(lp, errors="replace").read()
        rs = [parse_result(l) for l in awtxt.splitlines() if l.startswith("RESULT ")]
        r = rs[-1] if rs else {}
        aw_ok = bool(rs) and all(x.get("status") == "ok" for x in rs) and len(rs) >= steps \
            and all(x == 0 for x in rc_list)
        peer_saw = True
        if peer_ok:
            peer_saw = len(re.findall(peer_ok, ptxt, re.M)) >= (1 if aw_role == "server" else 1)
        outcome = "PASS" if (aw_ok and peer_saw) else "FAIL"
        notes = []
        if not aw_ok:
            notes.append("awslc:" + ",".join(f"{x.get('status')}/{x.get('reason')}" for x in rs) or "no RESULT")
            notes.append("rc=" + ",".join(map(str, rc_list)))
        if not peer_saw:
            notes.append("peer did not print " + peer_ok)
        if c.opts.get("neg") == "1":
            outcome = "PASS"   # negative case: only the checks decide
            notes = []
        # checks
        pxl = []
        pj = self.base + ".proxy.jsonl"
        if os.path.exists(pj) and any("px" in ck for ck in c.checks):
            for l in open(pj, errors="replace"):
                try:
                    j = json.loads(l)
                except ValueError:
                    continue
                if j.get("ev") == "dgram":
                    pxl.append(j)
        obs = []
        decl = []
        if any("dec" in ck for ck in c.checks) and os.path.exists(self.base + ".pcap"):
            try:
                decl = decrypt.events(self.base + ".pcap", kl)
            except Exception as ex:
                notes.append(f"decrypt error {ex}")
        awho = "c" if aw_role == "client" else "s"
        ns = {"re": re, "dec": decl, "awho": awho, "pwho": "s" if awho == "c" else "c",
              "rx_app": lambda t: len(re.findall(r"Received [^\n]*\n\n\s+Inner Content Type = ApplicationData \(23\)", t)),
              "peer": ptxt, "aw": awtxt, "r": r, "rs": rs, "px": pxl, "steps": steps,
              "m": lambda p, t, f=re.M: re.search(p, t, f) is not None,
              "cnt": lambda p, t: len(re.findall(p, t, re.M)),
              "cv": lambda t: re.findall(CV_RE, t),
              "base": self.base, "secs": secs, "wire": wire, "rc": rc_list,
              "adir": "c2s" if aw_role == "client" else "s2c", "pdir": "s2c" if aw_role == "client" else "c2s",
              "pcap": self.base + ".pcap", "role": aw_role}
        for i, ck in enumerate(c.checks):
            if ck.startswith("obs:"):   # observation: the value is recorded in the notes, never fails the case
                try:
                    obs.append(f"{ck[4:].split('|')[0].strip()}={eval(ck[4:].split('|', 1)[1], ns)}")
                except Exception as ex:
                    obs.append(f"obs error {type(ex).__name__}: {ex}")
                continue
            try:
                ok = bool(eval(ck, ns))
            except Exception as ex:
                ok = False
                notes.append(f"check{i + 1} error {type(ex).__name__}: {ex}")
            if not ok:
                outcome = "FAIL"
                notes.append(f"check{i + 1} false: {ck}")
        exp = c.expected
        if exp == "pass":
            verdict = outcome
        elif exp == "unsupported":
            verdict = "UNEXPECTED-PASS" if outcome == "PASS" else "EXPECTED-UNSUPPORTED"
        elif exp.startswith("known-bug:"):
            verdict = f"FIXED?:{exp[10:]}" if outcome == "PASS" else f"KNOWN-BUG:{exp[10:]}"
        elif exp.startswith("peer-bug:"):
            verdict = f"FIXED?:{exp[9:]}" if outcome == "PASS" else f"KNOWN-PEER-BUG:{exp[9:]}"
        else:
            verdict = "BAD-EXPECTED"
        row = dict(id=c.id, role=c.role, peer=c.peer, verdict=verdict, expected=exp, outcome=outcome,
                   version=r.get("version", ""), cipher=r.get("cipher", ""), group=r.get("group", ""),
                   sigalg=r.get("sigalg", ""), resumed=r.get("resumed", ""),
                   sentrecv=f"{r.get('sent', '')}/{r.get('recv', '')}", hrr=r.get("hrr", ""),
                   cookie=r.get("ch_cookie_echo", ""), secs=f"{secs:.1f}", sched=c.sched,
                   seed=self.seed, notes="; ".join(notes), obs="; ".join(obs), base=self.base)
        return row


def read_cases(path):
    cases = []
    for l in open(path):
        l = l.rstrip("\n")
        if not l.strip() or l.startswith("#"):
            continue
        cases.append(Case(l.split("\t")))
    return cases


FAILV = lambda v: v in ("FAIL", "UNEXPECTED-PASS") or v.startswith("FIXED?")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--id", default=".")
    ap.add_argument("--file", default=os.path.join(HERE, "cases.tsv"))
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--reruns", type=int, default=0, help="reruns of every FAIL/UNEXPECTED row")
    ap.add_argument("--results", default=os.path.join(HERE, "results.jsonl"))
    ap.add_argument("--append", action="store_true")
    a = ap.parse_args()
    cases = [c for c in read_cases(a.file) if re.search(a.id, c.id)]
    mode = "a" if a.append else "w"
    with open(a.results, mode) as res:
        for c in cases:
            out = os.path.join(OUTROOT, c.peer)
            row = Runner(c, out, a.seed).run()
            if FAILV(row["verdict"]) and a.reruns:
                outs = []
                for k in range(a.reruns):
                    rr = Runner(c, out, a.seed, tag=f".rerun{k + 1}").run()
                    outs.append(rr["outcome"])
                row["reruns"] = outs
            res.write(json.dumps(row) + "\n")
            res.flush()
            print(f"{row['verdict']:<24} {row['id']:<44} {row['role']:<6} {row['peer']:<16} "
                  f"{row['version']} {row['cipher']} {row['group']} {row['notes'][:160]}"
                  + (f" reruns={row.get('reruns')}" if "reruns" in row else ""), flush=True)


if __name__ == "__main__":
    main()
