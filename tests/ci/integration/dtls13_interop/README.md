# DTLS 1.3 interop tests

`../run_dtls13_interop_integration.sh [openssl|wolfssl|all]` builds AWS-LC, builds
OpenSSL `openssl-4.1.1` and wolfSSL `v5.9.6-stable` from source, builds the AWS-LC test
endpoint and runs every case in `openssl/cases.tsv` and `wolfssl/cases.tsv`. AWS-LC
takes both roles. The job fails if any case does not pass.

## Layout

| Path | Purpose |
|---|---|
| `awslc_dtls/awslc_dtls.cc` | AWS-LC DTLS client and server. Run it with no arguments for its flags. The last stdout line is `RESULT key=value ...` (version, cipher, group, signature algorithm, resumption, byte counts, KeyUpdates, HRR and cookie observations). |
| `build_peers.sh` | Builds the two peers and their helpers: `openssl/listener_echo.c` (OpenSSL listener API server, sends HRR cookies), `openssl/patch_session.c`, `wolfssl/wolf_dtls.c` (wolfSSL client and server). |
| `run_case.sh` | Runs one case against one peer and prints one result row. |
| `openssl/ossl_run.py` | OpenSSL case runner. Checks in the case file are Python expressions over the logs, the proxy log and the records decrypted from the capture with the keylog (`decrypt.py`, `wire.py`). |
| `wolfssl/run.sh`, `wolfssl/check.py` | wolfSSL case runner (wraps `run_case.sh`) and its post-checks. Proxy checks count datagrams by length. |
| `*/peer.env` | Peer command templates for the runners. `wolfssl/ex` uses the wolfSSL example client and server. |
| `proxy/proxy` | Seeded UDP proxy on loopback. JSON schedules (`*/schedules/`) drop, duplicate, hold, reorder, truncate or corrupt datagrams. Writes a pcap and a JSON-lines log. |
| `certs/` | Test PKI, valid until 2036. `certs/gen-certs.sh` regenerates it. |
| `check_results.py` | Fails unless every listed case passed. |

Case file columns are described in the header of each `cases.tsv`. `role` is the
AWS-LC role. The header also lists the cases of the full matrices that are not run here,
each with its reason: features AWS-LC does not have (CCM suites, post-handshake
authentication, Ed25519 in the default verify list), known peer tool bugs, peer MTU
limits, one timing-dependent KeyUpdate case, and the seeded random soaks.

## Environment

| Variable | Default | Meaning |
|---|---|---|
| `DTLS13_INTEROP_PEERS` | `peers/` here | Where `build_peers.sh` put the peers |
| `DTLS13_INTEROP_OUT` | `out/` here | Logs, captures, keylogs and results |
| `AWSLC_DTLS` | `$DTLS13_INTEROP_OUT/bin/awslc_dtls` | The AWS-LC endpoint |

Run one case by hand after the script has built everything, for example:

```
export DTLS13_INTEROP_PEERS=../SCRATCH_DTLS13_INTEROP/peers DTLS13_INTEROP_OUT=/tmp/iop
export AWSLC_DTLS=../SCRATCH_DTLS13_INTEROP/out/bin/awslc_dtls
python3 tests/ci/integration/dtls13_interop/openssl/ossl_run.py --id '^ku-awslc-write-only-c$' --results /tmp/iop/r.jsonl
tests/ci/integration/dtls13_interop/wolfssl/run.sh --fresh --id '^ex-ku-s$' --out /tmp/iop/r.tsv
```

Python 3 with the `cryptography` package is needed for `decrypt.py`.
