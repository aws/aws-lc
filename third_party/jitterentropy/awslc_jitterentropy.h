// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// AWS-LC code includes this header instead of jitterentropy.h directly, so
// that its calls use the same awslc_jent_* names as the bundled library. See
// awslc_jent_symbols.h.

#ifndef AWSLC_JITTERENTROPY_H
#define AWSLC_JITTERENTROPY_H

#include "awslc_jent_symbols.h"
#include "jitterentropy-library/jitterentropy.h"

#endif  // AWSLC_JITTERENTROPY_H
