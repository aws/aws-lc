#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

compare_abi() {
  local root="${1%/}"
  local check_lib="${2:-}"
  local mode="${3:-all-changes}"
  local -a abidiff_args=()

  case "${check_lib}" in
    crypto|ssl) ;;
    *) echo "unknown library: ${check_lib}" >&2; return 1 ;;
  esac

  # New symbols and type changes can both set ABIDIFF_ABI_CHANGE. Filter
  # additions in the tool rather than ignoring that status bit.
  case "${mode}" in
    all-changes) ;;
    ignore-additions) abidiff_args+=(--no-added-syms) ;;
    *) echo "unknown mode: ${mode}" >&2; return 2 ;;
  esac

  local previous="${root}/previous" next="${root}/next"
  local artifact_path="build/${check_lib}/lib${check_lib}.so"
  (cd "${previous}" && "${root}/build.sh") || return
  (cd "${next}" && "${root}/build.sh") || return

  # Return abidiff's full status, including tool and usage errors (1 and 2).
  abidiff "${abidiff_args[@]}" --hd1 "${previous}/include" --hd2 "${next}/include" \
    "${previous}/${artifact_path}" "${next}/${artifact_path}"
}

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
  set -ex
  compare_abi / "$@"
fi
