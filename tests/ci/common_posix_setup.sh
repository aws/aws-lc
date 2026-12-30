# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

SRC_ROOT="$(pwd)"
if [ -n "${CODEBUILD_SRC_DIR:-}" ] && [ -z "${CODEBUILD_WEBHOOK_JOB_ID:-}" ]; then
  SRC_ROOT="$CODEBUILD_SRC_DIR"
elif [ "$(basename "${SRC_ROOT}")" != 'aws-lc' ]; then
  SCRIPT_DIR="$( cd -- "$( dirname -- "${BASH_SOURCE[0]}" )" &> /dev/null && pwd )"
  SRC_ROOT="${SCRIPT_DIR}/../.."
fi
SRC_ROOT="$(readlink -f "${SRC_ROOT}")"
echo SRC_ROOT="$SRC_ROOT"

SYS_ROOT="$(readlink -f "${SRC_ROOT}/..")"
echo SYS_ROOT="$SYS_ROOT"

cd $SRC_ROOT

BUILD_ROOT="${SRC_ROOT}/test_build_dir"
echo BUILD_ROOT="$BUILD_ROOT"

INTEGRATION_FAILURE_FILE="${SRC_ROOT}/integration-failure.txt"

# Create the failure artifact with the integration name and optional version.
# Example: run_python_integration.sh 3.13 records "python<TAB>3.13".
function record_integration() {
  local runner="${1##*/}"
  local integration="${runner#run_}"
  integration="${integration%_integration.sh}"
  printf '%s\t%s\n' "${integration}" "${2:-}" > "${INTEGRATION_FAILURE_FILE}"
}

# Publish an AWS-LC CloudWatch metric, tolerating the absence of credentials.
# Pull request runs deliberately have none, and an upstream-version reminder is
# not worth failing a test over.
function put_aws_lc_metric() {
  aws cloudwatch put-metric-data --namespace AWS-LC --metric-name "$1" --value "$2" \
    || echo "Could not publish metric $1; continuing."
}

# Append the cloned repository's URL and exact commit to the failure artifact.
# A URL is required only for repositories without an origin remote.
function record_repo_commit() {
  local dir="$1"
  local url="${2:-}"
  local sha

  if [[ -z "${url}" ]]; then
    url="$(git -C "${dir}" remote get-url origin)" || return 1
  fi
  sha="$(git -C "${dir}" rev-parse HEAD)" || return 1
  printf 'commit=%s %s\n' "${url}" "${sha}" >> "${INTEGRATION_FAILURE_FILE}"
}

# Every integration runner sources this setup file when it starts, so BASH_SOURCE[1]
# identifies the integration runner and automatically records its name, version, and AWS-LC commit.
# Build and setup scripts are skipped so unrelated CI jobs do not create artifacts.
integration_runner="${BASH_SOURCE[1]:-}"
if [[ "${integration_runner##*/}" == run_*_integration.sh ]]; then
  record_integration "${integration_runner}" "${1:-}"
fi

PLATFORM=$(uname -m)

NUM_CPU_THREADS=''
KERNEL_NAME=$(uname -s)
if [[ "${KERNEL_NAME}" == "Darwin" || "${KERNEL_NAME}" =~ .*BSD ]]; then
  # sysctl is typically in /sbin or /usr/sbin on BSD systems
  if command -v sysctl &> /dev/null; then
    NUM_CPU_THREADS=$(sysctl -n hw.ncpu)
  elif [[ -x /sbin/sysctl ]]; then
    NUM_CPU_THREADS=$(/sbin/sysctl -n hw.ncpu)
  elif [[ -x /usr/sbin/sysctl ]]; then
    NUM_CPU_THREADS=$(/usr/sbin/sysctl -n hw.ncpu)
  else
    echo "Warning: Could not find sysctl, defaulting to 2 CPU threads"
    NUM
  fi
else
  # Assume KERNEL_NAME is Linux.
  NUM_CPU_THREADS=$(grep -c ^processor /proc/cpuinfo)
fi

# Pick cmake3 if possible. We don't know of any OS that installs a cmake3
# executable that is not at least version 3.0.
if [[ -x "$(command -v cmake3)" ]] ; then
  CMAKE_COMMAND="cmake3"
else
  CMAKE_COMMAND="cmake"
fi

function configure_build {
  local cflags=("$@")
  rm -rf "${BUILD_ROOT:?}"
  mkdir -p "$BUILD_ROOT"
  cd "$BUILD_ROOT" || exit 1

  if [[ "${AWSLC_32BIT:-0}" == "1" ]]; then
    cflags+=("-DCMAKE_TOOLCHAIN_FILE=${SRC_ROOT}/util/32-bit-toolchain.cmake")
  fi

  if [[ -x "$(command -v ninja)" ]]; then
    echo "Using Ninja build system (ninja)."
    BUILD_COMMAND="ninja"
    cflags+=(-GNinja)
  elif [[ -x "$(command -v ninja-build)" ]]; then
    echo "Using Ninja build system (ninja-build)."
    BUILD_COMMAND="ninja-build"
    cflags+=(-GNinja)
  else
    echo "Using Make."
    BUILD_COMMAND="make -j${NUM_CPU_THREADS}"
  fi

  ${CMAKE_COMMAND} "${cflags[@]}" "$SRC_ROOT"
  cd "$SRC_ROOT"
}

function run_cmake_custom_target {
  $BUILD_COMMAND -C "$BUILD_ROOT" "$@"
}

function run_build {
  configure_build "$@"
  run_cmake_custom_target
}

function build_and_test {
  run_build "$@"
  run_cmake_custom_target 'run_tests'
}

function test_c_rehash {
  if [ -f "${BUILD_ROOT}/tool-openssl/c_rehash_test" ]; then
    "${BUILD_ROOT}/tool-openssl/c_rehash_test"
    local test_result=$?
    if [ $test_result -ne 0 ]; then
        echo "c_rehash test failed with exit code ${test_result}"
        exit 1
    fi
  else
    echo "c_rehash test script not found in ${BUILD_ROOT}/tool-openssl/"
    exit 1
  fi
}

function generate_symbols_file {
  # read_symbols.go currently only support static libraries
  if [ ! -f  "$BUILD_ROOT"/crypto/libcrypto.a ]; then
    echo "Static library not found: ${BUILD_ROOT}/crypto/libcrypto.a"
    exit 1
  fi

  go run "$SRC_ROOT"/util/read_symbols.go -out "$BUILD_ROOT"/symbols_crypto.txt "$BUILD_ROOT"/crypto/libcrypto.a
  go run "$SRC_ROOT"/util/read_symbols.go -out "$BUILD_ROOT"/symbols_ssl.txt "$BUILD_ROOT"/ssl/libssl.a

  # The $BUILD_ROOT gets deleted on each run. symbols.txt must be placed elsewhere.
  cat "$BUILD_ROOT"/symbols_crypto.txt  "$BUILD_ROOT"/symbols_ssl.txt >  "$SRC_ROOT"/symbols.txt
}


function verify_symbols_prefixed {
  go run "$SRC_ROOT"/util/read_symbols.go -out "$BUILD_ROOT"/symbols_final_crypto.txt "$BUILD_ROOT"/crypto/libcrypto.a
  go run "$SRC_ROOT"/util/read_symbols.go -out "$BUILD_ROOT"/symbols_final_ssl.txt "$BUILD_ROOT"/ssl/libssl.a
  cat "$BUILD_ROOT"/symbols_final_crypto.txt  "$BUILD_ROOT"/symbols_final_ssl.txt >  "$SRC_ROOT"/symbols_final.txt
  # Now filter out every line that has the unique prefix $CUSTOM_PREFIX. If we
  # have any lines left, then some symbol(s) weren't prefixed, unexpectedly.
  if [ $(grep -c -v ${CUSTOM_PREFIX}  "$SRC_ROOT"/symbols_final.txt) -ne 0 ]; then
    echo "Symbol(s) missing prefix!"
    exit 1
  fi
}


function build_prefix_and_test {
  CUSTOM_PREFIX=aws_lc_1_1_0
  run_build "$@"
  generate_symbols_file
  run_build "$@" "-DBORINGSSL_PREFIX=${CUSTOM_PREFIX}" "-DBORINGSSL_PREFIX_SYMBOLS=${SRC_ROOT}/symbols.txt"
  verify_symbols_prefixed
  run_cmake_custom_target 'run_tests'
}

function fips_build_and_test {
  run_build "$@" -DFIPS=1
  # Upon completion of the build process. The module’s status can be verified by 'tool/bssl isfips'.
  # https://csrc.nist.gov/CSRC/media/projects/cryptographic-module-validation-program/documents/security-policies/140sp3678.pdf
  # FIPS mode is enabled when 'defined(BORINGSSL_FIPS) && !defined(OPENSSL_ASAN) && !defined(OPENSSL_MSAN)'.
  expect_fips_mode=1
  for build_flag in "$@"
  do
    if [[ "${build_flag}" == '-DASAN=1' || "${build_flag}" == '-DMSAN=1' ]]; then
      expect_fips_mode=0
      break
    fi
  done
  # Locate the bssl tool. ENABLE_DIST_PKG builds set COHABITANT_BINARIES, which
  # prefixes the tool name (e.g. aws-lc-bssl), so check both names.
  bssl_tool=""
  for candidate in "${BUILD_ROOT}/tool/bssl" "${BUILD_ROOT}/tool/aws-lc-bssl"; do
    if [[ -x "${candidate}" ]]; then
      bssl_tool="${candidate}"
      break
    fi
  done
  if [[ -z "${bssl_tool}" ]]; then
    echo >&2 "bssl tool not found under ${BUILD_ROOT}/tool (looked for bssl and aws-lc-bssl)."
    exit 1
  fi
  module_status=$("${bssl_tool}" isfips)
  [[ "${expect_fips_mode}" == "${module_status}" ]] || { echo >&2 "FIPS Mode validation failed."; exit 1; }
  # Run tests.
  run_cmake_custom_target 'run_tests'
  "${BUILD_ROOT}/util/fipstools/test_fips"
}

function build_and_test_valgrind {
  run_build "$@"
  run_cmake_custom_target 'run_tests_valgrind'
}

function build_and_test_ssl_runner_valgrind {
  run_build "$@"
  run_cmake_custom_target 'run_ssl_runner_tests_valgrind'
}

function build_and_test_with_sde {
  run_build "$@"
  run_cmake_custom_target 'run_tests_with_sde'
}

function build_and_run_minimal_test {
  run_build "$@"
  run_cmake_custom_target 'run_minimal_tests'
}

# Install local build of AWS-LC for integration testing.
function aws_lc_build() {
  AWS_LC_DIR=${1}
  BUILD_FOLDER=${2}
  INSTALL_FOLDER=${3}

  echo "Building AWS-LC to ${BUILD_FOLDER} and installing to ${INSTALL_FOLDER} with CFlags "${@:4}""
  ${CMAKE_COMMAND} ${AWS_LC_DIR} -GNinja "-B${BUILD_FOLDER}" "-DCMAKE_INSTALL_PREFIX=${INSTALL_FOLDER}" "-DCMAKE_INSTALL_LIBDIR=lib" "${@:4}"
  ${CMAKE_COMMAND} --build ${BUILD_FOLDER} -- install
  ls -R ${INSTALL_FOLDER}
}

function print_executable_information {
  EXE_NAME=${1}
  EXE_ARGUMENT=${2}
  LABEL=${3}

  echo ""
  echo "${LABEL}:"
  if command -v ${EXE_NAME} &> /dev/null
  then
    ${EXE_NAME} ${EXE_ARGUMENT}
  else
    echo "${EXE_NAME} not found"
  fi
}

function sde_getenforce_check {
  # Based on Intel SDE README, SELinux should be turned off to allow pin to work.
  # https://software.intel.com/content/www/us/en/develop/articles/intel-software-development-emulator.html#system-configuration
  if [[ "$(getenforce)" == 'Disabled' ]]; then
    echo "SELinux is disabled. Disabling SELinux is needed by sde to allow pin work.";
  else
    echo "SELinux should be turned off to allow sde pin to work." && exit 1;
  fi
}

function build_openssl {
    branch=$1
    echo "building OpenSSL ${branch}"
    git clone --depth 1 --branch "${branch}" "${openssl_url}" "${scratch_folder}/openssl-${branch}"
    pushd "${scratch_folder}/openssl-${branch}"
    mkdir -p "${install_dir}/openssl-${branch}"
    ./config --prefix="${install_dir}/openssl-${branch}" --openssldir="${install_dir}/openssl-${branch}" -d
    make "-j${NUM_CPU_THREADS}" > /dev/null
    make install_sw

    # Copy openssl.cnf to openssldir
    cp "${scratch_folder}/openssl-${branch}/apps/openssl.cnf" "${install_dir}/openssl-${branch}/openssl.cnf"

    popd
    rm -rf "${scratch_folder}/openssl-${branch}"
}

function build_openssl_no_debug {
    branch=$1
    echo "building OpenSSL ${branch}"
    git clone --depth 1 --branch "${branch}" "${openssl_url}" "${scratch_folder}/openssl-${branch}"
    pushd "${scratch_folder}/openssl-${branch}"
    mkdir -p "${install_dir}/openssl-${branch}"
    ./config --prefix="${install_dir}/openssl-${branch}" --openssldir="${install_dir}/openssl-${branch}"
    make "-j${NUM_CPU_THREADS}" > /dev/null
    make install_sw
    popd
    rm -rf "${scratch_folder}/openssl-${branch}"
}

print_executable_information "cmake" "--version" "CMake version"
print_executable_information "cmake3" "--version" "CMake version (cmake3 executable)"
print_executable_information "go" "version" "Go version"
print_executable_information "perl" "--version" "Perl version"
# Ninja executable names are not uniform over operating systems
print_executable_information "ninja-build" "--version" "Ninja version (ninja-build executable)"
print_executable_information "ninja" "--version" "Ninja version (ninja executable)"
print_executable_information "gcc" "--version" "gcc version"
print_executable_information "g++" "--version" "g++ version"
print_executable_information "clang" "--version" "clang version"
print_executable_information "clang++" "--version" "clang++ version"
print_executable_information "cc" "--version" "cc version"
print_executable_information "c++" "--version" "c++ version"
print_executable_information "make" "--version" "Make version"
print_executable_information "rustup" "show" "Rust toolchain"
echo ""
echo "Operating system information:"
uname -a
echo ""
echo "Environment variables:"
env
