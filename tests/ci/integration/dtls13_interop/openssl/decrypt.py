#!/usr/bin/env python3
"""Decrypt the DTLS 1.3 records in a proxy pcap using an SSLKEYLOGFILE (stdlib + `cryptography`).

Usage: decrypt.py CASE_BASE [--all]      (reads CASE_BASE.pcap and CASE_BASE.keylog)
Library: events(pcap, keylog) -> list of dicts
  {t, sport, dport, who ("c"|"s"), epoch, seq, ctype, kind, info}
Keys: handshake epoch 2 from *_HANDSHAKE_TRAFFIC_SECRET, epoch 3 from *_TRAFFIC_SECRET_0, later
epochs derived with the "traffic upd" label (RFC 8446 7.2 with the "dtls13" prefix of RFC 9147 5.9).
Only the received side (ip.src 127.0.0.1) of the pcap is used, so dropped datagrams are included.
The direction is found by trying the client and the server secret (the AEAD tag decides).
Cipher suite: AES-128-GCM-SHA256, AES-256-GCM-SHA384 or ChaCha20-Poly1305 are tried in turn.
Limit: no connection IDs, record numbers are rebuilt from 16-bit sequence fields only (what both
peers send); 8-bit sequence numbers are completed from the last number seen in that epoch.
"""
import hashlib, hmac, struct, sys, os

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wire

SUITES = [("aes128", 16, hashlib.sha256), ("aes256", 32, hashlib.sha384), ("chacha", 32, hashlib.sha256)]


def hkdf_expand(h, prk, info, n):
    out, t, i = b"", b"", 1
    while len(out) < n:
        t = hmac.new(prk, t + info + bytes([i]), h).digest()
        out += t
        i += 1
    return out[:n]


def expand_label(h, secret, label, ctx, n):
    full = b"dtls13" + label
    info = struct.pack(">H", n) + bytes([len(full)]) + full + bytes([len(ctx)]) + ctx
    return hkdf_expand(h, secret, info, n)


def read_keylog(path):
    d = {}
    for l in open(path, errors="replace"):
        p = l.split()
        if len(p) == 3:
            d.setdefault(p[1], {})[p[0]] = bytes.fromhex(p[2])
    return d


class Keys:
    def __init__(self, suite, secret):
        self.name, self.klen, self.h = suite
        self.secret = secret
        self.key = expand_label(self.h, secret, b"key", b"", self.klen)
        self.iv = expand_label(self.h, secret, b"iv", b"", 12)
        self.sn = expand_label(self.h, secret, b"sn", b"", self.klen)

    def mask(self, sample):
        if self.name == "chacha":
            ctr, nonce = sample[:4], sample[4:16]
            c = Cipher(algorithms.ChaCha20(self.sn, ctr + nonce), mode=None).encryptor()
            return c.update(b"\0" * 5)
        c = Cipher(algorithms.AES(self.sn), modes.ECB()).encryptor()
        return c.update(sample[:16])

    def open(self, epoch, seq, aad, ct):
        nonce = bytes(a ^ b for a, b in zip(self.iv, b"\0" * 4 + struct.pack(">Q", seq)))
        a = ChaCha20Poly1305(self.key) if self.name == "chacha" else AESGCM(self.key)
        return a.decrypt(nonce, ct, aad)


def next_secret(k):
    return expand_label(k.h, k.secret, b"traffic upd", b"", k.h().digest_size)


def parse_inner(pt):
    i = len(pt)
    while i > 0 and pt[i - 1] == 0:
        i -= 1
    if i == 0:
        return None, b""
    return pt[i - 1], pt[:i - 1]


HS = {1: "ClientHello", 2: "ServerHello", 4: "NewSessionTicket", 5: "EndOfEarlyData", 8: "EncryptedExtensions",
      11: "Certificate", 13: "CertificateRequest", 15: "CertificateVerify", 20: "Finished", 24: "KeyUpdate"}


def describe(ctype, body):
    if ctype == 22:
        out, p = [], 0
        while p + 12 <= len(body):
            mt = body[p]
            ln = int.from_bytes(body[p + 1:p + 4], "big")
            seq = struct.unpack(">H", body[p + 4:p + 6])[0]
            fo = int.from_bytes(body[p + 6:p + 9], "big")
            fl = int.from_bytes(body[p + 9:p + 12], "big")
            extra = ""
            if mt == 24 and fl >= 1:
                extra = " update_requested" if body[p + 12] == 1 else " update_not_requested"
            if mt == 15 and fo == 0 and fl >= 2:
                extra = " sigalg=0x%04x" % struct.unpack(">H", body[p + 12:p + 14])[0]
            out.append(f"{HS.get(mt, mt)}(seq={seq},off={fo},len={fl}/{ln}){extra}")
            p += 12 + fl
        return "handshake", ";".join(out)
    if ctype == 26:
        n = struct.unpack(">H", body[:2])[0] // 16 if len(body) >= 2 else 0
        recs = [(struct.unpack(">Q", body[2 + 16 * i:10 + 16 * i])[0], struct.unpack(">Q", body[10 + 16 * i:18 + 16 * i])[0])
                for i in range(n) if len(body) >= 18 + 16 * i]
        return "ack", " ".join(f"{e}/{s}" for e, s in recs)
    if ctype == 23:
        return "appdata", f"{len(body)} bytes {body[:24]!r}"
    if ctype == 21:
        return "alert", f"level={body[0]} desc={body[1]}" if len(body) >= 2 else "short"
    return str(ctype), ""


def events(pcap, keylog):
    import struct as st
    kl = read_keylog(keylog)
    # client random -> secrets; take the ClientHello of the pcap
    chs = [m for m in wire.plaintext_messages(pcap) if m["type"] == 1 and m["complete"]]
    if not chs:
        return []
    cr = chs[0]["body"][2:34].hex()
    sec = kl.get(cr, {})
    if not sec:
        return []
    d = open(pcap, "rb").read()
    off = 24
    pkts = []
    while off + 16 <= len(d):
        ts, tus, cap, _ = st.unpack("<IIII", d[off:off + 16])
        off += 16
        pkt = d[off:off + cap]
        off += cap
        if len(pkt) < 28 or pkt[0] >> 4 != 4 or pkt[9] != 17 or ".".join(map(str, pkt[12:16])) != "127.0.0.1":
            continue
        ihl = (pkt[0] & 15) * 4
        sport, dport = st.unpack(">HH", pkt[ihl:ihl + 4])
        pkts.append((ts + tus / 1e6, sport, dport, pkt[ihl + 8:]))
    t0 = pkts[0][0] if pkts else 0
    # per (who, suite) chain of keys by epoch
    chain = {}

    def keys(who, suite, epoch):
        k = (who, suite[0])
        if k not in chain:
            name = {"c": "CLIENT", "s": "SERVER"}[who]
            chain[k] = {}
            if f"{name}_HANDSHAKE_TRAFFIC_SECRET" in sec:
                chain[k][2] = Keys(suite, sec[f"{name}_HANDSHAKE_TRAFFIC_SECRET"])
            if f"{name}_TRAFFIC_SECRET_0" in sec:
                chain[k][3] = Keys(suite, sec[f"{name}_TRAFFIC_SECRET_0"])
        c = chain[k]
        if epoch in c:
            return c[epoch]
        if epoch > 3 and 3 in c:
            e = max(x for x in c if x <= epoch and x >= 3)
            while e < epoch:
                c[e + 1] = Keys(suite, next_secret(c[e]))
                e += 1
            return c[epoch]
        return None

    last_seq = {}
    suite_found = {}
    out = []
    for dgi, (t, sport, dport, payload) in enumerate(pkts):
        o = 0
        while o < len(payload):
            b0 = payload[o]
            if b0 & 0xe0 != 0x20:   # not a unified header (plaintext record or junk)
                break
            C, S, L, ee = (b0 >> 4) & 1, (b0 >> 3) & 1, (b0 >> 2) & 1, b0 & 3
            if C:
                break
            p = o + 1
            sl = 2 if S else 1
            seqenc = payload[p:p + sl]
            p += sl
            if L:
                ln = struct.unpack(">H", payload[p:p + 2])[0]
                p += 2
                rec_end = p + ln
            else:
                rec_end = len(payload)
            ct = payload[p:rec_end]
            hdr_len = p - o
            done = False
            if len(ct) >= 16:
                for who in ("c", "s"):
                    for suite in ([s for s in SUITES if s[0] == suite_found.get(who)] or SUITES):
                        for epoch in [e for e in range(2, 40) if e & 3 == ee]:
                            kk = keys(who, suite, epoch)
                            if kk is None:
                                continue
                            mk = kk.mask(ct[:16])
                            seqb = bytes(a ^ b for a, b in zip(seqenc, mk[:sl]))
                            seq = int.from_bytes(seqb, "big")
                            if not S:
                                base = last_seq.get((who, epoch), 0)
                                seq = (base & ~0xff) | seq
                            aad = bytes([b0]) + (seqb) + (payload[p - 2:p] if L else b"")
                            try:
                                pt = kk.open(epoch, seq, aad, ct)
                            except Exception:
                                continue
                            suite_found[who] = suite[0]
                            last_seq[(who, epoch)] = seq
                            cty, body = parse_inner(pt)
                            kind, info = describe(cty, body)
                            out.append(dict(t=round(t - t0, 3), sport=sport, dport=dport, who=who, epoch=epoch, seq=seq,
                                            ctype=cty, kind=kind, info=info, len=len(payload), dg=dgi))
                            done = True
                            break
                        if done:
                            break
                    if done:
                        break
            if not done:
                out.append(dict(t=round(t - t0, 3), sport=sport, dport=dport, who="?", epoch=ee, seq=-1, ctype=None,
                                kind="undecrypted", info=f"{len(ct)} bytes", len=len(payload), dg=dgi))
            o = rec_end
    return out


if __name__ == "__main__":
    base = sys.argv[1]
    for e in events(base + ".pcap", base + ".keylog"):
        print(f"{e['t']:7.3f} {e['who']} e{e['epoch']} #{e['seq']:<5} {e['kind']:<9} {e['info']}")
