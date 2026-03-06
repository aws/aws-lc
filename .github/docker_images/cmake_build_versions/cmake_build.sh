#!/usr/bin/env bash

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -ex -o pipefail

echo "Building CMake Version: ${CMAKE_VERSION:-unknown}"

NUM_CPU_THREADS=$(grep -c ^processor /proc/cpuinfo)

# Newer system curl headers define enum constants as long integers, which
# breaks the CMake versions tested here (including 4.0). Use bundled curl.
CONFIGURE_OPTS="--prefix=/opt/cmake --system-libarchive"

echo "Using bundled curl for CMake ${CMAKE_VERSION}"

./configure ${CONFIGURE_OPTS}
make -j"${NUM_CPU_THREADS}"
make install
