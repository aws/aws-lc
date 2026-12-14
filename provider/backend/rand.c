// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/rand.h>

#include "boundary.h"

int awslc_prov_rand_bytes(unsigned char *buf, size_t len) {
  return RAND_bytes(buf, len);
}
