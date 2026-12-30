// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <cstdint>
#include <vector>

#include <openssl/pkcs7.h>

#include "../tool-openssl/smime_util.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *buf, size_t len) {
  std::vector<uint8_t> input(buf, buf + len);
  ParsedSmimeSignedMessage message;
  if (!ParseSmimeSignedMessage(input, &message)) {
    return 0;
  }

  const uint8_t *der = message.signature_der.data();
  PKCS7 *p7 = d2i_PKCS7(nullptr, &der, message.signature_der.size());
  PKCS7_free(p7);
  return 0;
}
