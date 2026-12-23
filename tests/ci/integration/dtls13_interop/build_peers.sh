#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC
#
# Build the pinned DTLS 1.3 interop peers from source, plus their helper programs.
# Usage: build_peers.sh PEERS_DIR [openssl|wolfssl|all]
#
# PEERS_DIR/openssl-install  OpenSSL (openssl, listener_echo, patch_session in bin/)
# PEERS_DIR/wolfssl-src      wolfSSL source tree with the example client and server
# PEERS_DIR/wolfssl-install  wolfSSL (wolf_dtls in bin/)
# PEERS_DIR/BUILD-INFO.txt   tags, commits and configure lines
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
P="$(mkdir -p "$1" && cd "$1" && pwd)"
WHICH="${2:-all}"
JOBS="${NUM_CPU_THREADS:-$(nproc)}"
OPENSSL_TAG=openssl-4.1.1
WOLFSSL_TAG=v5.9.6-stable
INFO="$P/BUILD-INFO.txt"

build_openssl() {
  rm -rf "$P/openssl-src" "$P/openssl-install"
  git clone --depth 1 --branch "$OPENSSL_TAG" https://github.com/openssl/openssl "$P/openssl-src"
  pushd "$P/openssl-src"
  # enable-trace: ossl_run.py reads the CertificateVerify algorithm from -trace output.
  local cfg=(./Configure --prefix="$P/openssl-install" --libdir=lib enable-trace no-docs no-tests)
  "${cfg[@]}"
  make -j"$JOBS" > "$P/openssl-build.log" 2>&1 || { tail -50 "$P/openssl-build.log"; exit 1; }
  make install_sw > "$P/openssl-install.log" 2>&1
  local I="$P/openssl-install"
  for prog in listener_echo patch_session; do
    "${CC:-cc}" -O1 -g -Wall -I"$I/include" "$HERE/openssl/$prog.c" -L"$I/lib" -Wl,-rpath,"$I/lib" \
      -lssl -lcrypto -o "$I/bin/$prog"
  done
  { echo "openssl tag=$OPENSSL_TAG commit=$(git rev-parse HEAD)"
    echo "openssl configure: ${cfg[*]}"; } >> "$INFO"
  popd
}

build_wolfssl() {
  rm -rf "$P/wolfssl-src" "$P/wolfssl-install"
  git clone --depth 1 --branch "$WOLFSSL_TAG" https://github.com/wolfSSL/wolfssl "$P/wolfssl-src"
  pushd "$P/wolfssl-src"
  ./autogen.sh > "$P/wolfssl-autogen.log" 2>&1
  # AES-CCM, early data and post-handshake auth are on so the peer can offer them;
  # --enable-debug gives wolf_dtls -v its logging. The extra ML-KEM hybrids need
  # --enable-experimental.
  local cfg=(./configure --prefix="$P/wolfssl-install"
    --enable-dtls --enable-dtls13 --enable-dtlscid
    --enable-mlkem --enable-dtls-mtu --enable-dtls-frag-ch --enable-srtp --enable-session-ticket
    --enable-alpn --enable-sni --enable-ed25519 --enable-curve25519 --enable-keylog-export
    --enable-opensslextra --enable-psk --enable-tls13 --enable-supportedcurves
    --enable-certgen --enable-keygen --enable-pkcallbacks --enable-secure-renegotiation
    --enable-examples --enable-crypttests=no
    --enable-aesccm --enable-earlydata --enable-postauth --enable-debug --enable-sessioncerts
    --enable-tls-mlkem-standalone --enable-extra-pqc-hybrids --enable-experimental)
  "${cfg[@]}" > "$P/wolfssl-configure.log" 2>&1 || { tail -50 "$P/wolfssl-configure.log"; exit 1; }
  make -j"$JOBS" > "$P/wolfssl-build.log" 2>&1 || { tail -50 "$P/wolfssl-build.log"; exit 1; }
  make install > "$P/wolfssl-install.log" 2>&1
  local W="$P/wolfssl-install"
  mkdir -p "$W/bin"
  # wolf_dtls reads a few internal fields (WOLF_INTERNAL), so it also needs the source tree.
  "${CC:-cc}" -O1 -g -Wall -Wextra -Wno-unused-parameter -DWOLF_INTERNAL -I"$W/include" -I"$P/wolfssl-src" \
    "$HERE/wolfssl/wolf_dtls.c" -L"$W/lib" -Wl,-rpath,"$W/lib" -lwolfssl -o "$W/bin/wolf_dtls"
  { echo "wolfssl tag=$WOLFSSL_TAG commit=$(git rev-parse HEAD)"
    echo "wolfssl configure: ${cfg[*]}"; } >> "$INFO"
  popd
}

case "$WHICH" in
  openssl) build_openssl ;;
  wolfssl) build_wolfssl ;;
  all) build_openssl; build_wolfssl ;;
  *) echo "usage: $0 PEERS_DIR [openssl|wolfssl|all]" >&2; exit 2 ;;
esac
