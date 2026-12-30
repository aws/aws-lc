// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <cstdio>
#include <string>

#include <openssl/bio.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/pkcs7.h>
#include <openssl/x509.h>

#include "internal.h"

static const argument_t kArguments[] = {
    {"-help", kBooleanArgument, "Display option summary"},
    {"-encrypt", kBooleanArgument, "Encrypt input"},
    {"-binary", kBooleanArgument, "Treat input as binary"},
    {"-aes256", kBooleanArgument, "Encrypt with AES-256-CBC"},
    {"-in", kOptionalArgument, "Input file"},
    {"-out", kOptionalArgument, "Output file"},
    {"-outform", kOptionalArgument, "Output format"},
    {"", kOptionalArgument, "Recipient certificate"},
};

int smimeTool(const args_list_t &args) {
  using namespace ordered_args;
  ordered_args_map_t parsed_args;
  args_list_t extra_args;
  if (!ParseOrderedKeyValueArguments(parsed_args, extra_args, args,
                                     kArguments)) {
    PrintUsage(kArguments);
    return kToolExitFailure;
  }

  if (HasArgument(parsed_args, "-help")) {
    PrintUsage(kArguments);
    return kToolExitSuccess;
  }

  std::string in_path, out_path, outform;
  GetLastString(&in_path, "-in", "", parsed_args);
  GetLastString(&out_path, "-out", "", parsed_args);
  GetLastString(&outform, "-outform", "", parsed_args);

  if (CountArgument(parsed_args, "-encrypt") != 1 ||
      CountArgument(parsed_args, "-binary") != 1 ||
      CountArgument(parsed_args, "-aes256") != 1 ||
      CountArgument(parsed_args, "-in") != 1 ||
      CountArgument(parsed_args, "-out") != 1 ||
      CountArgument(parsed_args, "-outform") != 1 || in_path.empty() ||
      out_path.empty() || OPENSSL_strcasecmp(outform.c_str(), "DER") != 0 ||
      extra_args.size() != 1) {
    fprintf(stderr,
            "Only smime -encrypt -binary -aes256 -outform DER with one "
            "recipient certificate is supported\n");
    return kToolExitFailure;
  }

  bssl::UniquePtr<BIO> cert_bio(BIO_new_file(extra_args[0].c_str(), "r"));
  bssl::UniquePtr<X509> cert(
      cert_bio == nullptr
          ? nullptr
          : PEM_read_bio_X509(cert_bio.get(), nullptr, nullptr, nullptr));
  bssl::UniquePtr<STACK_OF(X509)> certs(sk_X509_new_null());
  if (cert == nullptr || certs == nullptr ||
      !sk_X509_push(certs.get(), cert.get())) {
    fprintf(stderr, "Failed to load recipient certificate\n");
    return kToolExitFailure;
  }
  cert.release();

  bssl::UniquePtr<BIO> in(in_path.empty()
                              ? BIO_new_fp(stdin, BIO_NOCLOSE)
                              : BIO_new_file(in_path.c_str(), "rb"));
  if (in == nullptr) {
    fprintf(stderr, "Failed to open input\n");
    return kToolExitFailure;
  }

  OPENSSL_BEGIN_ALLOW_DEPRECATED
  bssl::UniquePtr<PKCS7> p7(
      PKCS7_encrypt(certs.get(), in.get(), EVP_aes_256_cbc(), PKCS7_BINARY));
  OPENSSL_END_ALLOW_DEPRECATED
  if (p7 == nullptr) {
    fprintf(stderr, "Failed to encrypt input\n");
    return kToolExitFailure;
  }

  bssl::UniquePtr<BIO> serialized(BIO_new(BIO_s_mem()));
  const uint8_t *data;
  size_t len;
  if (serialized == nullptr || !i2d_PKCS7_bio(serialized.get(), p7.get()) ||
      !BIO_mem_contents(serialized.get(), &data, &len) ||
      !WriteToFile(out_path, data, len)) {
    fprintf(stderr, "Failed to write output\n");
    return kToolExitFailure;
  }

  return kToolExitSuccess;
}
