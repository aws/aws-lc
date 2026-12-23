#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC
"""Fail unless every case in the given interop results passed.

Usage: check_results.py CASES RESULTS [CASES RESULTS ...]
  CASES    the case list that was run (tab separated, '#' lines ignored)
  RESULTS  openssl/ossl_run.py output (.jsonl) or wolfssl/run.sh output (.tsv)

Every case in CASES must appear in RESULTS with verdict PASS. Exit 0 if so, 1 otherwise.
"""
import json
import sys


def case_ids(path):
    ids = []
    for line in open(path):
        if not line.strip() or line.startswith("#") or line.startswith("id\t"):
            continue
        ids.append(line.split("\t", 1)[0])
    return ids


def verdicts(path):
    out = {}
    if path.endswith(".jsonl"):
        for line in open(path):
            if line.strip():
                r = json.loads(line)
                out[r["id"]] = (r["verdict"], r.get("notes", ""))
    else:
        rows = [l.rstrip("\n").split("\t") for l in open(path) if l.strip()]
        hdr = rows[0]
        iv, ifc = hdr.index("verdict"), hdr.index("failed_checks")
        for r in rows[1:]:
            out[r[0]] = (r[iv], r[ifc] if len(r) > ifc else "")
    return out


def main(argv):
    if len(argv) < 2 or len(argv) % 2:
        print(__doc__, file=sys.stderr)
        return 2
    bad = 0
    total = 0
    for cases, results in zip(argv[0::2], argv[1::2]):
        got = verdicts(results)
        for cid in case_ids(cases):
            total += 1
            verdict, why = got.get(cid, ("MISSING", "no result row"))
            if verdict != "PASS":
                bad += 1
                print(f"FAILED {results}: {cid} {verdict} {why}")
    print(f"{total - bad}/{total} cases passed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
