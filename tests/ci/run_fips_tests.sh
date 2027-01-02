#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -exo pipefail

source tests/ci/common_posix_setup.sh
source tests/ci/gtest_util.sh

function static_linux_supported() {
  if [[ ("$(uname -s)" == 'Linux'*) && (("$(uname -p)" == 'x86_64'*) || ("$(uname -p)" == 'aarch64'*)) ]]; then
    return 0
  fi
  return 1
}

function static_openbsd_supported() {
  if [[ "$(uname -s)" == 'OpenBSD' && "$(uname -p)" == 'x86_64'* ]]; then
    return 0
  fi
  return 1
}

# Fails if a function in bcm.o is outside the module markers in libcrypto.dylib.
# The build-time and runtime hashes use the same markers, so they'd still agree.
function check_apple_module_markers() {
  # bcm.o's functions. ltmp labels are assembler-generated and don't reach the dylib.
  nm -s __TEXT __text "${BUILD_ROOT}/crypto/fipsmodule/bcm.o" | awk '{print $3}' | grep -v '^ltmp' | sort -u > "${BUILD_ROOT}/module_functions.txt"
  # The functions from the start marker to the end marker in libcrypto.dylib.
  nm -n "${BUILD_ROOT}/crypto/libcrypto.dylib" | sed -n '/_BORINGSSL_bcm_text_start$/,/_BORINGSSL_bcm_text_end$/p' | awk '{print $3}' | sort -u > "${BUILD_ROOT}/hashed_functions.txt"
  if comm -23 "${BUILD_ROOT}/module_functions.txt" "${BUILD_ROOT}/hashed_functions.txt" | grep .; then
    echo "These bcm.o functions are outside the module markers in libcrypto.dylib."
    return 1
  fi
}

echo "Testing AWS-LC shared library in FIPS Release mode."
fips_build_and_test -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=1
if [[ "$(uname -s)" == 'Darwin' ]]; then
  check_apple_module_markers
fi

echo "Testing AWS-LC shared library in FIPS Release mode with FIPS entropy source method CPU Jitter."
fips_build_and_test -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=1 -DENABLE_FIPS_ENTROPY_CPU_JITTER=ON

# Static FIPS build works only on Linux and OpenBSD platforms.
if static_linux_supported || static_openbsd_supported; then
  echo "Testing AWS-LC static library in FIPS Release mode."
  fips_build_and_test -DCMAKE_BUILD_TYPE=Release

  echo "Testing AWS-LC static breakable release build"
  run_build -DFIPS=1 -DCMAKE_C_FLAGS="-DBORINGSSL_FIPS_BREAK_TESTS"
  ./util/fipstools/test-break-kat.sh
  ./util/fipstools/test-runtime-pwct.sh
  export BORINGSSL_FIPS_BREAK_TEST="RSA_PWCT"
  ${BUILD_ROOT}/crypto/crypto_test --gtest_filter="RSADeathTest.KeygenFailAndDie"
  unset BORINGSSL_FIPS_BREAK_TEST

  MODULE_HASH=$(go run util/fipstools/break-hash.go "${BUILD_ROOT}/util/fipstools/test_fips" ./libcrypto.so | \
    egrep "Hash of module was:.* ([a-f0-9]*)")

  echo "Testing AWS-LC static breakable release build while keeping local symbols"
  echo "to check that module hash didn't change."
  run_build -DFIPS=1 -DKEEP_ASM_LOCAL_SYMBOLS=1 -DCMAKE_C_FLAGS="-DBORINGSSL_FIPS_BREAK_TESTS"
  MODULE_HASH_LOCALSYMS=$(go run util/fipstools/break-hash.go "${BUILD_ROOT}/util/fipstools/test_fips" ./libcrypto.so | \
                            egrep "Hash of module was:.* ([a-f0-9]*)")
  if [ "$MODULE_HASH" == "$MODULE_HASH_LOCALSYMS" ]; then
    echo "Module hash didn't change"
  else
    echo "Module hashed changed with local symbols unexpectedly"
    exit 1
  fi

  # These build parameters may be needed by our aws-lc-fips-sys Rust package
  run_build -DFIPS=1 -DBUILD_LIBSSL=OFF -DBUILD_TESTING=OFF

  echo "Testing AWS-LC static library in FIPS Release mode with FIPS entropy source method CPU Jitter."
  fips_build_and_test -DCMAKE_BUILD_TYPE=Release -DENABLE_FIPS_ENTROPY_CPU_JITTER=ON

  # VM UBE detection has two backends (vmclock preferred, SysGenID fallback).
  # They are tested in separate builds because enabling both would never
  # exercise the SysGenID path at runtime. The DISABLED_ value round-trip and
  # seqlock tests mutate the shared stand-in device file, so they are run in a
  # dedicated single-process invocation rather than interleaved with the suite.
  echo "Testing AWS-LC static library in FIPS Debug with VM UBE detection (vmclock backend)."
  TEST_VMCLOCK_PATH=$(mktemp)
  dd if=/dev/zero of="${TEST_VMCLOCK_PATH}" bs=1 count=4096
  fips_build_and_test -DTEST_VMCLOCK_PATH="${TEST_VMCLOCK_PATH}"
  "${BUILD_ROOT}/crypto/crypto_test" \
    --gtest_also_run_disabled_tests \
    --gtest_filter='VmUbeGenerationTest.DISABLED_Vmclock*'

  echo "Testing AWS-LC static library in FIPS Debug with VM UBE detection (SysGenId backend)."
  TEST_SYSGENID_PATH=$(mktemp)
  dd if=/dev/zero of="${TEST_SYSGENID_PATH}" bs=1 count=4096
  fips_build_and_test -DTEST_SYSGENID_PATH="${TEST_SYSGENID_PATH}"
  "${BUILD_ROOT}/crypto/crypto_test" \
    --gtest_also_run_disabled_tests \
    --gtest_filter='VmUbeGenerationTest.DISABLED_SysGenID*'
fi

# The AL2 version of Clang does not have all of the required artifacts for address sanitizer, see P45594051
if [[ "${AWSLC_ENABLE_FIPS_ASAN:-0}" == "1" ]]; then
  if [[ ("$(uname -p)" == 'x86_64'*) ]]; then
    echo "Building with Clang and testing AWS-LC in FIPS Release mode with address sanitizer."
    fips_build_and_test -DASAN=1 -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=1
  else
    # See the comment in run_posix_santizers.sh for more context. ASAN on Arm has a huge performance impact on ssl_test
    # which causes it to take over 2 hours to complete.
    echo "Building with Clang and testing AWS-LC in FIPS Release mode with address sanitizer only running crypto_test"
    run_build -DFIPS=1 -DASAN=1 -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=1
    go run util/all_tests.go -build-dir "$BUILD_ROOT"
  fi
fi

if [[ "${AWSLC_ENABLE_FIPS_MSAN:-0}" == "1" ]]; then
  # The ACVP modulewrapper subprocess crashes under MSAN, so we use
  # run_build + all_tests.go instead of fips_build_and_test to skip the
  # ACVP tests. On ARM, MSAN also gets stuck on PoolTest.Threads
  # (https://github.com/aws/aws-lc/issues/13).
  echo "Building with Clang and testing AWS-LC in FIPS Release mode with memory sanitizer."
  run_build -DFIPS=1 -DMSAN=1 -DUSE_CUSTOM_LIBCXX=1 -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=1
  go run util/all_tests.go -build-dir "$BUILD_ROOT"
fi

echo "Testing shared AWS-LC in FIPS Debug mode in a different folder."
BUILD_ROOT=$(mktemp -d)
fips_build_and_test -DCMAKE_BUILD_TYPE=Debug -DBUILD_SHARED_LIBS=1
