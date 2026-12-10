#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
test_dir=$(mktemp -d)
trap 'rm -rf -- "$test_dir"' EXIT
export BUILD_SCRIPT="$script_dir/awslc_build.sh"
export SRC_DIR="$test_dir/source with spaces"
export MOCK_BUILD_DIR="$test_dir/build with spaces"
export MOCK_ARGS="$test_dir/configure.args" MOCK_TESTS="$test_dir/tests.log"
export MOCK_GOFLAGS="$test_dir/goflags"
mkdir -p "$test_dir/bin" "$SRC_DIR" "$MOCK_BUILD_DIR"
export MOCK_BIN="$test_dir/bin"
export PATH="$MOCK_BIN:$PATH"

# Relocate container paths without changing the arguments. Expand variables
# when running the relocated script, and keep installed CMake behind the mocks.
# shellcheck disable=SC2016
sed -e 's|^/awslc_build.sh |bash "$BUILD_SCRIPT" |' \
    -e 's|^export PATH=.*|export PATH="$MOCK_BIN:$PATH"|' \
    "$script_dir/entry.sh" > "$test_dir/entry.sh"

cat > "$test_dir/bin/mktemp" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$MOCK_BUILD_DIR"
EOF

cat > "$test_dir/bin/cmake" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
printf '%s\n' "${GOFLAGS-}" > "$MOCK_GOFLAGS"
case "$1" in
  --version) echo 'cmake version mock' ;;
  --build)
    mkdir -p crypto ssl
    for test in crypto/crypto_test ssl/ssl_test; do
      printf '#!/usr/bin/env bash\nprintf "%%s\\n" "%s" >> "$MOCK_TESTS"\n' "$test" > "$test"
      chmod +x "$test"
    done
    ;;
  *) printf '%s\n' "$@" > "$MOCK_ARGS" ;;
esac
EOF
chmod +x "$test_dir/bin/mktemp" "$test_dir/bin/cmake"

for generator in 'Unix Makefiles' Ninja; do
  for fips in 0 1; do
    for shared in 0 1; do
      args=(-G "$generator" -DCMAKE_BUILD_TYPE=Release "-DFIPS=$fips" "-DBUILD_SHARED_LIBS=$shared")
      for goflags in '' '-mod=readonly -trimpath'; do
        : > "$MOCK_TESTS"
        GOFLAGS="$goflags" bash "$test_dir/entry.sh" "${args[@]}" > "$test_dir/run.log" 2>&1
        printf '%s\n' "$SRC_DIR" "${args[@]}" | diff -u - "$MOCK_ARGS"
        printf '%s\n' crypto/crypto_test ssl/ssl_test | diff -u - "$MOCK_TESTS"
        printf '%s\n' "${goflags:+${goflags} }-buildvcs=false" | diff -u - "$MOCK_GOFLAGS"
      done
    done
  done
done

(unset GOFLAGS; bash "$test_dir/entry.sh" -G Ninja > "$test_dir/run.log" 2>&1)
printf '%s\n' '-buildvcs=false' | diff -u - "$MOCK_GOFLAGS"

echo 'CMake matrix argument forwarding and Go build flags tests passed'
