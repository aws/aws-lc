#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -exu

# DTLS 1.3 interop between AWS-LC and OpenSSL 4.1.1 and wolfSSL 5.9.6, both built from
# source. AWS-LC runs through the dtls13_interop/awslc_dtls endpoint in both roles,
# directly and through a UDP impairment proxy. See dtls13_interop/README.md.
#
# Usage: run_dtls13_interop_integration.sh [openssl|wolfssl|all]   (default all)

source tests/ci/common_posix_setup.sh

PEER_SET="${1:-all}"
case "$PEER_SET" in openssl|wolfssl|all) ;; *) echo "unknown peer set $PEER_SET" >&2; exit 2 ;; esac

# Set up environment.
# SYS_ROOT
#  - SRC_ROOT(aws-lc)
#  - SCRATCH_FOLDER
#    - AWS_LC_BUILD_FOLDER
#    - peers (DTLS13_INTEROP_PEERS)
#    - out (DTLS13_INTEROP_OUT: awslc_dtls binary, logs, results)

# Assumes script is executed from the root of aws-lc directory
SCRATCH_FOLDER="${SYS_ROOT}/SCRATCH_DTLS13_INTEROP"
AWS_LC_BUILD_FOLDER="${SCRATCH_FOLDER}/aws-lc-build"
INTEROP_DIR="${SRC_ROOT}/tests/ci/integration/dtls13_interop"
export DTLS13_INTEROP_PEERS="${SCRATCH_FOLDER}/peers"
export DTLS13_INTEROP_OUT="${SCRATCH_FOLDER}/out"
export AWSLC_DTLS="${DTLS13_INTEROP_OUT}/bin/awslc_dtls"
# The runners import helper modules from the source tree; keep it clean.
export PYTHONDONTWRITEBYTECODE=1

# Make script execution idempotent.
mkdir -p "${SCRATCH_FOLDER}"
rm -rf "${SCRATCH_FOLDER:?}"/*
mkdir -p "${AWS_LC_BUILD_FOLDER}" "${DTLS13_INTEROP_OUT}/bin"

# awslc_dtls links the static libraries directly.
${CMAKE_COMMAND} "${SRC_ROOT}" -GNinja "-B${AWS_LC_BUILD_FOLDER}" -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DBUILD_SHARED_LIBS=0 -DBUILD_TESTING=0
${CMAKE_COMMAND} --build "${AWS_LC_BUILD_FOLDER}" --target ssl crypto
"${CXX:-c++}" -std=c++17 -O1 -g -Wall -Wextra -Wno-unused-parameter -I"${SRC_ROOT}/include" \
  "${INTEROP_DIR}/awslc_dtls/awslc_dtls.cc" \
  "${AWS_LC_BUILD_FOLDER}/ssl/libssl.a" "${AWS_LC_BUILD_FOLDER}/crypto/libcrypto.a" \
  -lpthread -ldl -o "${AWSLC_DTLS}"

"${INTEROP_DIR}/build_peers.sh" "${DTLS13_INTEROP_PEERS}" "${PEER_SET}"
cat "${DTLS13_INTEROP_PEERS}/BUILD-INFO.txt"

# Each runner reruns a failing case once so its logs show whether the failure repeats.
# The first run decides: check_results.py fails the job on any case that did not pass.
CHECK_ARGS=()
if [[ "$PEER_SET" == openssl || "$PEER_SET" == all ]]; then
  python3 "${INTEROP_DIR}/openssl/ossl_run.py" --file "${INTEROP_DIR}/openssl/cases.tsv" \
    --reruns 1 --results "${DTLS13_INTEROP_OUT}/openssl-results.jsonl"
  CHECK_ARGS+=("${INTEROP_DIR}/openssl/cases.tsv" "${DTLS13_INTEROP_OUT}/openssl-results.jsonl")
fi
if [[ "$PEER_SET" == wolfssl || "$PEER_SET" == all ]]; then
  "${INTEROP_DIR}/wolfssl/run.sh" --fresh --reruns 1 --file "${INTEROP_DIR}/wolfssl/cases.tsv" \
    --out "${DTLS13_INTEROP_OUT}/wolfssl-results.tsv"
  CHECK_ARGS+=("${INTEROP_DIR}/wolfssl/cases.tsv" "${DTLS13_INTEROP_OUT}/wolfssl-results.tsv")
fi

python3 "${INTEROP_DIR}/check_results.py" "${CHECK_ARGS[@]}"
