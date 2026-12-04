#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
test_dir=$(mktemp -d "${TMPDIR:-/tmp}/rust-abi-latest-semver-tag.XXXXXXXX")
trap 'rm -rf -- "$test_dir"' EXIT
export INPUT_RELEASE=fips4 INPUT_PATH="$test_dir/test repo" GITHUB_OUTPUT="$test_dir/github output"
mkdir -p "$INPUT_PATH/.git" "$test_dir/bin"
export PATH="$test_dir/bin:$PATH"

# The fips4 path must not fall back to fetching git tags.
cat > "$test_dir/bin/git" <<'EOF'
#!/usr/bin/env bash
printf 'Unexpected git command: %s\n' "$*" >&2
exit 1
EOF

cat > "$test_dir/bin/gh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [[ "$PWD" != "$INPUT_PATH" || $# != 5 || $1 != api || $2 != --paginate ||
      $3 != 'repos/{owner}/{repo}/releases?per_page=100' || $4 != --jq ]]; then
  printf 'Unexpected gh command in %s: %s\n' "$PWD" "$*" >&2
  exit 1
fi
jq -r "$5" <<< "$MOCK_RELEASE_PAGES"
if [[ ${MOCK_GH_FAIL:-0} == 1 ]]; then
  echo 'Mock release API failure' >&2
  exit 1
fi
EOF
chmod +x "$test_dir/bin/git" "$test_dir/bin/gh"

excluded='[
  {"tag_name":"v5.15.0","draft":false,"prerelease":false},
  {"tag_name":"AWS-LC-FIPS-3.0.0","draft":false,"prerelease":false},
  {"tag_name":"v4.99.0-rc.1","draft":false,"prerelease":false},
  {"tag_name":"v4.99.1","draft":false,"prerelease":true},
  {"tag_name":"v4.99.2","draft":true,"prerelease":false}
]'

# gh --paginate --jq evaluates the filter against each page's array.
export MOCK_RELEASE_PAGES="$excluded"'
[
  {"tag_name":"v4.10.9","draft":false,"prerelease":false},
  {"tag_name":"v4.9.99","draft":false,"prerelease":false}
]
[
  {"tag_name":"v4.10.10","draft":false,"prerelease":false}
]'
bash "$script_dir/get-latest-tag.sh"
diff -u - "$GITHUB_OUTPUT" <<'EOF'
latest-tag=v4.10.10
latest-version=4.10.10
EOF

expect_failure() {
  : > "$GITHUB_OUTPUT"
  if bash "$script_dir/get-latest-tag.sh" > "$test_dir/log" 2>&1; then
    echo 'Expected the release selector to fail' >&2
    return 1
  fi
  if [[ -s "$GITHUB_OUTPUT" ]] || ! grep -Fq "$1" "$test_dir/log"; then
    cat "$test_dir/log" >&2
    printf 'Expected no outputs and an error containing: %s\n' "$1" >&2
    return 1
  fi
}

# Do not select a partial result if pagination fails after emitting a match.
MOCK_GH_FAIL=1 expect_failure 'Mock release API failure'
MOCK_RELEASE_PAGES="$excluded" expect_failure 'No matching tags found for release type: fips4'
MOCK_RELEASE_PAGES='[]' expect_failure 'No matching tags found for release type: fips4'

echo 'FIPS 4 release selector tests passed'
