#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -ex -o pipefail

export PATH="/opt/cmake/bin:${PATH}"
# Go build tools do not need VCS metadata from the bind-mounted checkout.
export GOFLAGS="${GOFLAGS:+${GOFLAGS} }-buildvcs=false"

/awslc_build.sh "$@"
