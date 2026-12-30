#!/usr/bin/env python3
"""Post-checks for one wolfSSL interop case.

Usage: check.py LOG_BASE ROLE OUTCOME 'check1 check2 ...'
  LOG_BASE  path prefix of <id>.awslc.log, <id>.peer.log, <id>.pcap, <id>.proxy.jsonl
  ROLE      AWS-LC role (client|server)
  OUTCOME   PASS|FAIL from run_case.sh

Check syntax (space separated, all must hold):
  aw:KEY OP VAL     field of the first RESULT line in the AWS-LC log (aw2: second line)
  wf:KEY OP VAL     field of the first RESULT line in the wolfSSL log (wf2: second line)
  wire:KEY OP VAL   fact from the proxy pcap (needs a schedule, e.g. passthrough.json)
  log:aw~REGEX / log:wf~REGEX / log:aw!~REGEX   regex on the raw log
  mode=fail         the case is a negative test: base outcome must be FAIL, with
                    no timeout on the AWS-LC side (clean failure)
  mode=any          ignore the base outcome, only the checks count
OP: = != ~ (regex) !~ >= <=
Prints:  VERDICT<TAB>failed-checks<TAB>wire-summary
"""
import json
import re
import struct
import sys


HRR_RANDOM = bytes.fromhex("cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c")


def results(path):
    out = []
    try:
        for line in open(path, errors="replace"):
            if line.startswith("RESULT "):
                d = {}
                for kv in line.split()[1:]:
                    if "=" in kv:
                        k, v = kv.split("=", 1)
                        d[k] = v
                out.append(d)
            elif line.startswith("CLOSED ") and out:
                # wolf_dtls prints RESULT before closing and the close outcome after
                for kv in line.split()[1:]:
                    if "=" in kv:
                        k, v = kv.split("=", 1)
                        out[-1][k] = v
    except FileNotFoundError:
        pass
    return out


def read_pcap(path):
    pkts = []
    try:
        data = open(path, "rb").read()
    except FileNotFoundError:
        return None
    off = 24
    while off + 16 <= len(data):
        ts, tus, incl, orig = struct.unpack("<IIII", data[off:off + 16])
        off += 16
        p = data[off:off + incl]
        off += incl
        if len(p) < 28:
            continue
        ihl = (p[0] & 15) * 4
        src = ".".join(str(b) for b in p[12:16])
        sport, dport = struct.unpack(">HH", p[ihl:ihl + 4])
        pkts.append((src, sport, dport, p[ihl + 8:]))
    return pkts


def parse_records(dg):
    """Yield (kind, info) for the records of one datagram."""
    off = 0
    while off < len(dg):
        b = dg[off]
        if b & 0xE0 == 0x20:  # unified header
            c, s, l = bool(b & 0x10), bool(b & 0x08), bool(b & 0x04)
            ebits = b & 3
            if c:
                yield ("unified", {"cid": True, "ebits": ebits})
                return
            h = 1 + (2 if s else 1)
            if l:
                if off + h + 2 > len(dg):
                    return
                ln = struct.unpack(">H", dg[off + h:off + h + 2])[0]
                h += 2
            else:
                ln = len(dg) - off - h
            yield ("unified", {"cid": False, "ebits": ebits, "len": ln})
            off += h + ln
        elif off + 13 <= len(dg):
            ct = b
            epoch = struct.unpack(">H", dg[off + 3:off + 5])[0]
            ln = struct.unpack(">H", dg[off + 11:off + 13])[0]
            body = dg[off + 13:off + 13 + ln]
            yield ("plain", {"ct": ct, "epoch": epoch, "len": ln, "body": body,
                             "ver": dg[off + 1:off + 3].hex()})
            off += 13 + ln
        else:
            return


def wire_facts(base):
    pk = read_pcap(base + ".pcap")
    if pk is None:
        return None
    upstream = None
    try:
        for line in open(base + ".proxy.jsonl"):
            j = json.loads(line)
            if j.get("ev") == "start":
                upstream = int(str(j["upstream"]).rsplit(":", 1)[1])
                break
    except Exception:
        pass
    f = {"drops": 0, "holds": 0, "dups": 0}
    try:
        for line in open(base + ".proxy.jsonl"):
            j = json.loads(line)
            if j.get("ev") == "dgram":
                f["drops"] += j.get("final") == "drop"
                acts = [a.get("action") for a in j.get("actions", [])]
                f["holds"] += "hold" in acts
                f["dups"] += "dup" in acts
    except Exception:
        pass
    conns = []  # one {"c2s": {}, "s2c": {}} per connection (new one at each fresh ClientHello)
    msgs = None
    ebits = {"c2s": [], "s2c": []}
    f["cid_c2s"] = f["cid_s2c"] = 0
    f["dgrams_c2s"] = f["dgrams_s2c"] = 0
    f["max_dgram_c2s"] = f["max_dgram_s2c"] = 0
    f["ch_frags"] = 0
    f["plain_appdata"] = 0
    f["rec_ver"] = set()
    useq = []  # (dir, len) of post-handshake single-record unified datagrams, in order
    for src, sport, dport, dg in pk:
        if src != "127.0.0.1":  # received view only (original bytes)
            continue
        d = "s2c" if sport == upstream else "c2s"
        if dg and dg[0] & 0xE0 == 0x20:
            useq.append((d, len(dg)))
        f["dgrams_" + d] += 1
        f["max_dgram_" + d] = max(f["max_dgram_" + d], len(dg))
        for kind, r in parse_records(dg):
            if kind == "unified":
                if r["cid"]:
                    f["cid_" + d] += 1
                if not ebits[d] or ebits[d][-1] != r["ebits"]:
                    ebits[d].append(r["ebits"])
                continue
            f["rec_ver"].add(r["ver"])
            if r["ct"] == 23:
                f["plain_appdata"] += 1
            if r["ct"] == 22 and r["epoch"] == 0 and len(r["body"]) >= 12:
                bd = r["body"]
                mt = bd[0]
                mlen = int.from_bytes(bd[1:4], "big")
                seq = int.from_bytes(bd[4:6], "big")
                fo = int.from_bytes(bd[6:9], "big")
                fl = int.from_bytes(bd[9:12], "big")
                if mt == 1 and fl < mlen:
                    f["ch_frags"] += 1
                if d == "c2s" and mt == 1 and seq == 0 and fo == 0 and (
                        msgs is None or any(k[0] == 2 and bytes(v[2:34]) != HRR_RANDOM
                                            for k, v in msgs["s2c"].items())):
                    msgs = {"c2s": {}, "s2c": {}}
                    conns.append(msgs)
                if msgs is None:
                    continue
                key = (mt, seq)
                m = msgs[d].setdefault(key, bytearray(mlen))
                if len(m) == mlen:
                    m[fo:fo + fl] = bd[12:12 + fl]
    # KeyUpdate heuristics: a 35-byte unified datagram is a KeyUpdate (12+1 byte message,
    # inner type, 16-byte tag, 5-byte header); ACKs are 24+16n, close_notify 24.
    def is_ctl(n):
        return n == 35 or (n >= 24 and (n - 24) % 16 == 0 and n <= 24 + 16 * 8)
    for d, o in (("c2s", "s2c"), ("s2c", "c2s")):
        f["ku_" + d] = sum(1 for x, n in useq if x == d and n == 35)
        # data datagrams the other side sent between our first KeyUpdate and its first KeyUpdate
        first = next((i for i, (x, n) in enumerate(useq) if x == d and n == 35), None)
        if first is None:
            f[o + "_data_before_ku"] = "noku_" + d
            continue
        cnt = 0
        resp = False
        for x, n in useq[first + 1:]:
            if x != o:
                continue
            if n == 35:
                resp = True
                break
            if not is_ctl(n):
                cnt += 1
        f[o + "_data_before_ku"] = cnt if resp else "noresp(%d)" % cnt
    f["c2s_ebits"] = ",".join(str(x) for x in ebits["c2s"])
    f["s2c_ebits"] = ",".join(str(x) for x in ebits["s2c"])
    f["rec_ver"] = ",".join(sorted(f["rec_ver"]))

    def hello(body, is_ch):
        p = 2 + 32
        sid = body[p + 1:p + 1 + body[p]]
        p += 1 + body[p]
        out = {"sid_len": len(sid), "ver": body[0:2].hex(), "random": body[2:34]}
        if is_ch:
            out["legacy_cookie_len"] = body[p]
            p += 1 + body[p]
            cs = int.from_bytes(body[p:p + 2], "big")
            p += 2 + cs
            p += 1 + body[p]
        else:
            out["cipher"] = body[p:p + 2].hex()
            p += 3
        exts = []
        if p + 2 <= len(body):
            el = int.from_bytes(body[p:p + 2], "big")
            p += 2
            end = min(p + el, len(body))
            while p + 4 <= end:
                t = int.from_bytes(body[p:p + 2], "big")
                ln = int.from_bytes(body[p + 2:p + 4], "big")
                exts.append(t)
                if t == 43 and not is_ch and ln == 2:
                    out["selected_version"] = body[p + 4:p + 6].hex()
                p += 4 + ln
        out["exts"] = exts
        return out

    f["n_conns"] = len(conns)
    hrr_random = bytes.fromhex("cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c")
    for ci, msgs in enumerate(conns):
        pre = "" if ci == 0 else "c%d_" % (ci + 1)
        conn_facts(f, pre, msgs, hello, hrr_random)
    return f


def conn_facts(f, pre, msgs, hello, hrr_random):
    chs = sorted(k for k in msgs["c2s"] if k[0] == 1)
    shs = sorted(k for k in msgs["s2c"] if k[0] == 2)
    f[pre + "n_ch"] = len(chs)
    f[pre + "n_sh"] = len(shs)
    f[pre + "hrr"] = 0
    for i, k in enumerate(chs):
        try:
            h = hello(bytes(msgs["c2s"][k]), True)
        except Exception:
            continue
        sfx = "" if i == 0 else str(i + 1)
        f[pre + "ch%s_sid_len" % sfx] = h["sid_len"]
        f[pre + "ch%s_ext" % sfx] = "," + ",".join(str(x) for x in h["exts"]) + ","
        f[pre + "ch%s_legacy_cookie_len" % sfx] = h["legacy_cookie_len"]
    for k in shs:
        try:
            h = hello(bytes(msgs["s2c"][k]), False)
        except Exception:
            continue
        if h["random"] == hrr_random:
            f[pre + "hrr"] += 1
            f[pre + "hrr_ext"] = "," + ",".join(str(x) for x in h["exts"]) + ","
            continue
        f[pre + "sh_sid_len"] = h["sid_len"]
        f[pre + "sh_ext"] = "," + ",".join(str(x) for x in h["exts"]) + ","
        f[pre + "sh_ver"] = h.get("selected_version", h["ver"])
        tail = h["random"][24:]
        f[pre + "sh_downgrd"] = {b"DOWNGRD\x01": "12", b"DOWNGRD\x00": "11"}.get(tail, "none")


def cmp(actual, op, val):
    if actual is None:
        return False
    a = str(actual)
    if op == "=":
        return a == val
    if op == "!=":
        return a != val
    if op == "~":
        return re.search(val, a) is not None
    if op == "!~":
        return re.search(val, a) is None
    try:
        if op == ">=":
            return float(a) >= float(val)
        if op == "<=":
            return float(a) <= float(val)
    except ValueError:
        return False
    return False


def main():
    base, role, outcome, checks = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    aw = results(base + ".awslc.log")
    wf = results(base + ".peer.log")
    wire = None
    failed = []
    mode = "pass"
    for c in checks.split():
        if c in ("-", ""):
            continue
        if c.startswith("mode="):
            mode = c[5:]
            continue
        m = re.match(r"^eq:(aw2?|wf2?)\.(\w+)=(aw2?|wf2?)\.(\w+)$", c)
        if m:
            def get(src, k):
                lst = aw if src.startswith("aw") else wf
                i = 1 if src.endswith("2") else 0
                return lst[i].get(k) if len(lst) > i else None
            x, y = get(m.group(1), m.group(2)), get(m.group(3), m.group(4))
            if not x or x in ("-", "") or x != y:
                failed.append(c)
            continue
        m = re.match(r"^(aw2?|wf2?|wire|log):(.+?)(!=|!~|>=|<=|=|~)(.*)$", c)
        if not m:
            failed.append("badcheck:" + c)
            continue
        src, key, op, val = m.groups()
        if src == "log":
            path = base + (".awslc.log" if key == "aw" else ".peer.log")
            try:
                text = open(path, errors="replace").read()
            except FileNotFoundError:
                text = ""
            ok = (re.search(val, text) is not None) == (op == "~")
        elif src == "wire":
            if wire is None:
                wire = wire_facts(base) or {}
            ok = cmp(wire.get(key), op, val)
        else:
            lst = aw if src.startswith("aw") else wf
            idx = 1 if src.endswith("2") else 0
            ok = cmp(lst[idx].get(key) if len(lst) > idx else None, op, val)
        if not ok:
            failed.append(c)
    if mode == "fail":
        # negative test: must fail, and fail promptly (no AWS-LC timeout)
        a = aw[0] if aw else {}
        clean = outcome == "FAIL" and "timeout" not in a.get("reason", "timeout")
        if not clean:
            failed.append("mode=fail(outcome=%s,reason=%s)" % (outcome, a.get("reason")))
    elif mode == "pass" and outcome != "PASS":
        failed.append("base=" + outcome)
    verdict = "PASS" if not failed else "FAIL"
    ws = ""
    if wire:
        keys = ["drops", "holds", "dups", "n_conns", "n_ch", "hrr", "ch_frags", "ch_sid_len", "ch2_sid_len", "sh_sid_len", "sh_ver",
                "sh_downgrd", "cid_c2s", "cid_s2c", "c2s_ebits", "s2c_ebits", "dgrams_c2s",
                "dgrams_s2c", "max_dgram_c2s", "max_dgram_s2c", "ku_c2s", "ku_s2c", "s2c_data_before_ku", "c2s_data_before_ku", "c2_ch_sid_len", "c2_sh_sid_len", "c2_sh_ver"]
        ws = " ".join("%s=%s" % (k, wire[k]) for k in keys if k in wire)
    print("%s\t%s\t%s" % (verdict, ",".join(failed) or "-", ws or "-"))


if __name__ == "__main__":
    main()
