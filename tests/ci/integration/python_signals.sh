# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

# Legacy CodeBuild can pass SIG_IGN for SIGINT all the way to CPython's test
# workers. CPython preserves it at startup, which can hang tests that expect
# KeyboardInterrupt. GNU env resets only SIGINT before exec; a noninteractive
# shell cannot reset a signal that was ignored when it started.
function run_with_default_sigint() {
    env --default-signal=INT -- "$@"
}
