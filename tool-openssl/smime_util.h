// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef TOOL_OPENSSL_SMIME_UTIL_H
#define TOOL_OPENSSL_SMIME_UTIL_H

#include <cstdio>
#include <string>
#include <vector>

#include <openssl/base.h>
#include <openssl/x509.h>

struct ParsedSmimeSignedMessage {
  std::vector<uint8_t> content;
  std::vector<uint8_t> signature_der;
};

bool ReadSmimeInput(FILE *in, std::vector<uint8_t> *out);
bool ParseSmimeSignedMessage(const std::vector<uint8_t> &input,
                             ParsedSmimeSignedMessage *out);
bool VerifySmimeSignedMessage(const ParsedSmimeSignedMessage &message,
                              STACK_OF(X509) *certs,
                              std::vector<uint8_t> *verified_content);

#endif  // TOOL_OPENSSL_SMIME_UTIL_H
