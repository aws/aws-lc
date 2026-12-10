#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
test_dir=$(mktemp -d "${TMPDIR:-/tmp}/rust-abi-diff.XXXXXXXX")
trap 'rm -rf -- "$test_dir"' EXIT
fixture="$test_dir/test root"
mkdir -p "$fixture/previous" "$fixture/next" "$test_dir/bin"
export PATH="$test_dir/bin:$PATH"
export MOCK_BUILD_LOG="$test_dir/build.log" MOCK_ABIDIFF_LOG="$test_dir/abidiff.log"

cat > "$fixture/build.sh" <<'EOF'
#!/usr/bin/env bash
set -eu
printf '%s\n' "$PWD" >> "$MOCK_BUILD_LOG"
EOF

cat > "$test_dir/bin/abidiff" <<'EOF'
#!/usr/bin/env bash
set -eu
printf '%s\n' "$@" > "$MOCK_ABIDIFF_LOG"
exit "$MOCK_ABIDIFF_STATUS"
EOF
chmod +x "$fixture/build.sh" "$test_dir/bin/abidiff"

run_case() {
  local expected="$1" actual=0
  shift
  : > "$MOCK_BUILD_LOG"
  : > "$MOCK_ABIDIFF_LOG"
  bash -ec 'source "$1"; shift; compare_abi "$@"' -- \
    "$script_dir/diff.sh" "$fixture" "$@" > "$test_dir/run.log" 2>&1 || actual=$?
  if [[ "$actual" != "$expected" ]]; then
    cat "$test_dir/run.log" >&2
    printf 'Expected status %s, got %s for %s\n' "$expected" "$actual" "$*" >&2
    return 1
  fi
}

check_comparison() {
  local library="$1"
  shift
  printf '%s\n' "$fixture/previous" "$fixture/next" | diff -u - "$MOCK_BUILD_LOG"
  printf '%s\n' "$@" --hd1 "$fixture/previous/include" --hd2 "$fixture/next/include" \
    "$fixture/previous/build/$library/lib$library.so" \
    "$fixture/next/build/$library/lib$library.so" | diff -u - "$MOCK_ABIDIFF_LOG"
}

for status in 0 1 2 4 8 12; do
  MOCK_ABIDIFF_STATUS="$status" run_case "$status" crypto
  check_comparison crypto
  MOCK_ABIDIFF_STATUS="$status" run_case "$status" ssl ignore-additions
  check_comparison ssl --no-added-syms
done

MOCK_ABIDIFF_STATUS=0 run_case 0 ssl all-changes
check_comparison ssl

MOCK_ABIDIFF_STATUS=0 run_case 2 crypto invalid-mode
grep -Fq 'unknown mode: invalid-mode' "$test_dir/run.log"
if [[ -s "$MOCK_BUILD_LOG" || -s "$MOCK_ABIDIFF_LOG" ]]; then
  echo 'Invalid mode ran a build or abidiff' >&2
  exit 1
fi

echo 'ABI diff wrapper tests passed'
