#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -exu

source tests/ci/common_posix_setup.sh

# Set up environment.

# SYS_ROOT
#  - SRC_ROOT(aws-lc)
#  - SCRATCH_FOLDER
#    - XMLSEC_SRC_FOLDER
#    - AWS_LC_BUILD_FOLDER
#    - AWS_LC_INSTALL_FOLDER

# xmlsec master (since lsh123/xmlsec@5a9f4ed) requires libxml2 >= 2.13.5 and
# libxslt >= 1.1.42, which are newer than what the ubuntu:22.04 CI image ships.
XMLSEC_REF="${1:-xmlsec_1_3_14}"

# Assumes script is executed from the root of aws-lc directory
SCRATCH_FOLDER="${SYS_ROOT}/XMLSEC_BUILD_ROOT"
XMLSEC_SRC_FOLDER="${SCRATCH_FOLDER}/xmlsec"
XMLSEC_SRC_FOLDER_BUILD_PREFIX="${XMLSEC_SRC_FOLDER}/build/install"
XMLSEC_SRC_FOLDER_BUILD_EPREFIX="${XMLSEC_SRC_FOLDER}/build/exec-install"

AWS_LC_BUILD_FOLDER="${SCRATCH_FOLDER}/aws-lc-build"
AWS_LC_INSTALL_FOLDER="${SCRATCH_FOLDER}/aws-lc-install"

mkdir -p ${SCRATCH_FOLDER}
rm -rf "${SCRATCH_FOLDER:?}"/*
cd ${SCRATCH_FOLDER}

function xmlsec_build() {
  export OPENSSL_CFLAGS="-I${AWS_LC_INSTALL_FOLDER}/include"
  export OPENSSL_LIBS="-L${AWS_LC_INSTALL_FOLDER}/lib -lssl -lcrypto"
  export LD_FLAGS="-Wl,-rpath=${AWS_LC_INSTALL_FOLDER}/lib"

  ./autogen.sh --prefix="$XMLSEC_SRC_FOLDER_BUILD_PREFIX" \
              --exec-prefix="$XMLSEC_SRC_FOLDER_BUILD_EPREFIX"

  make -j install

  local xmlsec_executable="${XMLSEC_SRC_FOLDER}/build/exec-install/lib/libxmlsec1-openssl.so"
  ${AWS_LC_BUILD_FOLDER}/check-linkage.sh "${xmlsec_executable}" crypto || exit 1
}

function xmlsec_run_tests() {
  make check XMLSEC_TEST_IGNORE_PERCENT_SUCCESS=y
}

git clone --depth 1 --branch "${XMLSEC_REF}" https://github.com/lsh123/xmlsec.git ${XMLSEC_SRC_FOLDER}
record_repo_commit "${XMLSEC_SRC_FOLDER}"
mkdir -p ${AWS_LC_BUILD_FOLDER} ${AWS_LC_INSTALL_FOLDER}
ls

aws_lc_build "$SRC_ROOT" "$AWS_LC_BUILD_FOLDER" "$AWS_LC_INSTALL_FOLDER" -DCMAKE_INSTALL_LIBDIR=lib  -DBUILD_TESTING=OFF -DBUILD_TOOL=OFF -DCMAKE_BUILD_TYPE=Debug -DBUILD_SHARED_LIBS=1

# Build xmlsec from source.
apt update -y
apt install -y libtool libtool-bin libltdl-dev
export LD_LIBRARY_PATH="${AWS_LC_INSTALL_FOLDER}/lib"
pushd ${XMLSEC_SRC_FOLDER}
xmlsec_build
xmlsec_run_tests
