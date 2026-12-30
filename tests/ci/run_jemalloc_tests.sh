#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -exo pipefail

source tests/ci/common_posix_setup.sh
source tests/ci/gtest_util.sh

# OPENSSL_free must only use sdallocx when the allocator that provides it also
# provides malloc. These tests need glibc and libjemalloc.so.2.

# glibc provides malloc and jemalloc only sdallocx, as when jemalloc is merely
# a dependency of some library in the process.
GLIBC_THEN_JEMALLOC="libc.so.6:libjemalloc.so.2"
# jemalloc provides both.
JEMALLOC="libjemalloc.so.2"

# Fails unless the dynamic linker binds this build's references to |symbol| to
# the library |expected| (empty: to nothing) when |preload| is preloaded. Like
# "ldd -r", this runs nothing from the build.
function expect_provider {
  local symbol="$1" preload="$2" expected="$3" actual
  actual="$(LD_PRELOAD="${preload}" LD_TRACE_LOADED_OBJECTS=1 LD_WARN=1 \
    LD_BIND_NOW=1 LD_DEBUG=bindings "${BUILD_ROOT}/tool/bssl" 2>&1 |
    sed -n "s|.*binding file ${BUILD_ROOT}/[^ ]* \[0\] to [^ ]*/\([^/ ]*\) \[0\]: normal symbol \`${symbol}'.*|\1|p" |
    sort -u)"
  if [[ "${actual}" != "${expected}" ]]; then
    echo "With LD_PRELOAD='${preload}', ${symbol} is provided by '${actual}'" \
      "instead of '${expected}'."
    exit 1
  fi
}

function run_fips_tests_with {
  local preload="$1" isfips
  isfips="$(LD_PRELOAD="${preload}" "${BUILD_ROOT}/tool/bssl" isfips)"
  [[ "${isfips}" == 1 ]]
  LD_PRELOAD="${preload}" "${BUILD_ROOT}/util/fipstools/test_fips"
}

echo "Testing a build of AWS-LC that looks for sdallocx."
configure_build -DCMAKE_BUILD_TYPE=Release -DFIPS=1 -DBUILD_SHARED_LIBS=1 \
  -DCMAKE_C_FLAGS=-DBORINGSSL_DETECT_SDALLOCX
run_cmake_custom_target bssl test_fips

# No sdallocx: memory is released with free.
expect_provider malloc "" libc.so.6
expect_provider sdallocx "" ""
run_fips_tests_with ""

# jemalloc is the allocator: memory is released with its sdallocx.
expect_provider malloc "${JEMALLOC}" libjemalloc.so.2
expect_provider sdallocx "${JEMALLOC}" libjemalloc.so.2
run_fips_tests_with "${JEMALLOC}"

# Control, not run: the scenario in which looking for sdallocx is unsafe.
expect_provider malloc "${GLIBC_THEN_JEMALLOC}" libc.so.6
expect_provider sdallocx "${GLIBC_THEN_JEMALLOC}" libjemalloc.so.2

for linkage in -DBUILD_SHARED_LIBS=1 -DBUILD_SHARED_LIBS=0; do
  echo "Testing a default build of AWS-LC (${linkage}) with an unrelated jemalloc loaded."
  configure_build -DCMAKE_BUILD_TYPE=Release -DFIPS=1 "${linkage}"
  run_cmake_custom_target bssl test_fips crypto_test

  expect_provider malloc "${GLIBC_THEN_JEMALLOC}" libc.so.6
  expect_provider sdallocx "${GLIBC_THEN_JEMALLOC}" ""
  run_fips_tests_with "${GLIBC_THEN_JEMALLOC}"
  shard_gtest "env LD_PRELOAD=${GLIBC_THEN_JEMALLOC} ${BUILD_ROOT}/crypto/crypto_test"
done
