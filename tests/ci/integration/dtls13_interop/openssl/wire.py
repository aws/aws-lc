"""Read the proxy's pcap (LINKTYPE_RAW, IPv4/UDP) and decode plaintext DTLS handshake messages.

Only epoch-0 records are readable without keys: ClientHello, HelloRetryRequest/ServerHello,
HelloVerifyRequest. Used by cases.tsv checks (DOWNGRD sentinel, legacy_session_id, cookie, ...).
Received side only (ip.src 127.0.0.1) so dropped datagrams are included.
"""
import struct

HRR_RANDOM = bytes.fromhex("CF21AD74E59A6111BE1D8C021E65B891C2A211167ABB8C5E079E09E2C8A8339C")


def datagrams(path, src="127.0.0.1"):
    d = open(path, "rb").read()
    if len(d) < 24:
        return
    off = 24
    while off + 16 <= len(d):
        _, _, cap, _ = struct.unpack("<IIII", d[off:off + 16])
        off += 16
        pkt = d[off:off + cap]
        off += cap
        if len(pkt) < 28 or pkt[0] >> 4 != 4:
            continue
        ihl = (pkt[0] & 15) * 4
        if pkt[9] != 17:
            continue
        s = ".".join(map(str, pkt[12:16]))
        if s != src:
            continue
        sport, dport = struct.unpack(">HH", pkt[ihl:ihl + 4])
        yield sport, dport, pkt[ihl + 8:]


def plaintext_messages(path):
    """Yield dicts: dir_port (sport, dport), type, msg_seq, body (reassembled)."""
    frags = {}
    order = []
    for sport, dport, payload in datagrams(path):
        o = 0
        while o + 13 <= len(payload):
            ct = payload[o]
            if ct != 22:
                break
            epoch = struct.unpack(">H", payload[o + 3:o + 5])[0]
            ln = struct.unpack(">H", payload[o + 11:o + 13])[0]
            rec = payload[o + 13:o + 13 + ln]
            o += 13 + ln
            if epoch != 0:
                continue
            p = 0
            while p + 12 <= len(rec):
                mt = rec[p]
                tl = int.from_bytes(rec[p + 1:p + 4], "big")
                seq = struct.unpack(">H", rec[p + 4:p + 6])[0]
                fo = int.from_bytes(rec[p + 6:p + 9], "big")
                fl = int.from_bytes(rec[p + 9:p + 12], "big")
                key = (sport, dport, mt, seq, tl)
                if key not in frags:
                    frags[key] = {}
                    order.append(key)
                frags[key][fo] = rec[p + 12:p + 12 + fl]
                p += 12 + fl
    for key in order:
        sport, dport, mt, seq, tl = key
        buf = bytearray(tl)
        got = bytearray(tl)
        for fo, data in frags[key].items():
            buf[fo:fo + len(data)] = data
            got[fo:fo + len(data)] = b"\x01" * len(data)
        yield {"ports": (sport, dport), "type": mt, "msg_seq": seq,
               "body": bytes(buf), "complete": all(got)}


def _exts(b):
    out = {}
    if len(b) < 2:
        return out
    n = struct.unpack(">H", b[:2])[0]
    p = 2
    while p + 4 <= min(len(b), 2 + n):
        t, l = struct.unpack(">HH", b[p:p + 4])
        out[t] = b[p + 4:p + 4 + l]
        p += 4 + l
    return out


def parse_client_hello(b):
    r = {"version": b[:2], "random": b[2:34]}
    p = 34
    sl = b[p]
    r["session_id"] = b[p + 1:p + 1 + sl]
    p += 1 + sl
    cl = b[p]
    r["cookie"] = b[p + 1:p + 1 + cl]
    p += 1 + cl
    n = struct.unpack(">H", b[p:p + 2])[0]
    r["ciphers"] = [struct.unpack(">H", b[p + 2 + i:p + 4 + i])[0] for i in range(0, n, 2)]
    p += 2 + n
    p += 1 + b[p]
    r["exts"] = _exts(b[p:])
    return r


def parse_server_hello(b):
    r = {"version": b[:2], "random": b[2:34]}
    p = 34
    sl = b[p]
    r["session_id"] = b[p + 1:p + 1 + sl]
    p += 1 + sl
    r["cipher"] = struct.unpack(">H", b[p:p + 2])[0]
    p += 3
    r["exts"] = _exts(b[p:])
    r["hrr"] = r["random"] == HRR_RANDOM
    if 43 in r["exts"]:
        r["selected_version"] = struct.unpack(">H", r["exts"][43][:2])[0]
    return r


def client_hellos(path):
    return [parse_client_hello(m["body"]) for m in plaintext_messages(path) if m["type"] == 1 and m["complete"]]


def server_hellos(path):
    return [parse_server_hello(m["body"]) for m in plaintext_messages(path) if m["type"] == 2 and m["complete"]]
