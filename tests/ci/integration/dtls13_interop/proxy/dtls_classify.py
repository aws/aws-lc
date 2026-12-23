"""Keyless DTLS datagram classifier.

classify(datagram) -> {"records": [...], "labels": [...]}

Only what is readable without keys is reported:
  * DTLSPlaintext records (RFC 9147 sec 4 / RFC 6347): content type, version,
    epoch, 48-bit sequence number, length.  Epoch 0 handshake records also get
    the handshake type, msg_seq and fragment offset/length; ServerHello with the
    HelloRetryRequest random is labelled hello_retry_request; epoch 0 ACK
    records (content type 26) get the number of acked record numbers.
  * DTLSCiphertext unified headers (RFC 9147 sec 4): C, S, L bits, the two low
    epoch bits, the sequence number bytes (1 or 2, low bits only), the length.
    Content type, handshake type and the true epoch are encrypted.
  * A heuristic label "enc:ack?" for a unified-header record whose ciphertext
    length is 19+8n (n = 0..8): an ACK body (2 + 8n bytes) + inner content
    type (1) + 16 byte AEAD tag, no padding.  Application data of a matching
    length gives a false positive.
"""

import struct

HS_TYPES = {
    1: "client_hello", 2: "server_hello", 3: "hello_verify_request",
    4: "new_session_ticket", 5: "end_of_early_data", 8: "encrypted_extensions",
    11: "certificate", 12: "server_key_exchange", 13: "certificate_request",
    14: "server_hello_done", 15: "certificate_verify",
    16: "client_key_exchange", 20: "finished", 24: "key_update",
    254: "message_hash",
}
CT_NAMES = {20: "ccs", 21: "alert", 22: "handshake", 23: "appdata", 26: "ack"}
HRR_RANDOM = bytes.fromhex(
    "cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c")
ACK_OVERHEAD = 2 + 1 + 16  # array length + inner type + AEAD tag


def _plaintext(d, p):
    if len(d) - p < 13:
        return None
    ct = d[p]
    ver = d[p + 1:p + 3]
    epoch = struct.unpack(">H", d[p + 3:p + 5])[0]
    seq = int.from_bytes(d[p + 5:p + 11], "big")
    ln = struct.unpack(">H", d[p + 11:p + 13])[0]
    body = d[p + 13:p + 13 + ln]
    rec = {"form": "plaintext", "ct": ct, "version": ver.hex(),
           "epoch": epoch, "seq": seq, "len": ln, "off": p,
           "truncated": len(body) < ln}
    name = CT_NAMES.get(ct, "ct%d" % ct)
    labels = []
    if epoch == 0 and ct == 22 and len(body) >= 12:
        mt = body[0]
        mlen = int.from_bytes(body[1:4], "big")
        mseq = struct.unpack(">H", body[4:6])[0]
        foff = int.from_bytes(body[6:9], "big")
        flen = int.from_bytes(body[9:12], "big")
        hs = HS_TYPES.get(mt, "hs%d" % mt)
        if (mt == 2 and foff == 0 and len(body) >= 12 + 34
                and body[14:46] == HRR_RANDOM):
            hs = "hello_retry_request"
        rec["hs"] = {"type": mt, "name": hs, "msg_len": mlen, "msg_seq": mseq,
                     "frag_off": foff, "frag_len": flen}
        labels.append("hs:" + hs)
        if foff != 0 or flen != mlen:
            labels.append("hs:fragment")
    elif epoch == 0 and ct == 26 and len(body) >= 2:
        n = struct.unpack(">H", body[:2])[0] // 8
        rec["ack_records"] = n
        labels.append("ack")
    elif epoch == 0 and ct == 21 and len(body) >= 2:
        rec["alert"] = {"level": body[0], "desc": body[1]}
        labels.append("alert")
    elif epoch == 0:
        labels.append(name)
    elif ct == 23:
        labels.append("appdata")  # DTLS 1.2 record layer
    else:
        labels.append("enc:" + name)  # DTLS 1.2 encrypted epoch
    return rec, labels, 13 + ln


def _unified(d, p):
    b = d[p]
    c, s, l, ee = bool(b & 0x10), bool(b & 0x08), bool(b & 0x04), b & 3
    q = p + 1
    if c:
        # CID length is negotiated; it cannot be parsed without state.
        return ({"form": "unified", "C": True, "S": s, "L": l,
                 "epoch_bits": ee, "off": p, "cid": True, "len": len(d) - p - 1},
                ["u:cid", "u:e%d" % ee], len(d) - p)
    sl = 2 if s else 1
    if len(d) - q < sl:
        return None
    seq = int.from_bytes(d[q:q + sl], "big")
    q += sl
    if l:
        if len(d) - q < 2:
            return None
        ln = struct.unpack(">H", d[q:q + 2])[0]
        q += 2
    else:
        ln = len(d) - q
    rec = {"form": "unified", "C": c, "S": s, "L": l, "epoch_bits": ee,
           "seq_low": seq, "seq_bytes": sl, "len": ln, "off": p,
           "truncated": len(d) - q < ln}
    labels = ["enc:e%d" % ee, "u:e%d" % ee]
    if ln >= ACK_OVERHEAD and (ln - ACK_OVERHEAD) % 8 == 0 and ln <= ACK_OVERHEAD + 64:
        labels.append("enc:ack?")
    return rec, labels, (q - p) + ln


def classify(d):
    """Return {"records": [...], "labels": [...]} for one UDP payload."""
    recs, labels, p = [], [], 0
    while p < len(d):
        b = d[p]
        r = None
        if 20 <= b <= 26:
            r = _plaintext(d, p)
        elif b & 0xE0 == 0x20:
            r = _unified(d, p)
        if r is None:
            labels.append("malformed")
            break
        rec, lab, used = r
        recs.append(rec)
        labels.extend(lab)
        p += used
    if len(recs) > 1:
        labels.append("coalesced")
    if not d:
        labels.append("empty")
    seen, out = set(), []
    for x in labels:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return {"records": recs, "labels": out}
