// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <cstdio>
#include <string>
#include <vector>

#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/pkcs7.h>
#include <openssl/x509.h>

#include "internal.h"
#include "smime_util.h"

static const argument_t kArguments[] = {
    {"-help", kBooleanArgument, "Display option summary"},
    {"-encrypt", kBooleanArgument, "Encrypt input"},
    {"-verify", kBooleanArgument, "Verify signed input"},
    {"-sign", kBooleanArgument, "Sign input"},
    {"-binary", kBooleanArgument, "Treat input as binary"},
    {"-aes256", kBooleanArgument, "Encrypt with AES-256-CBC"},
    {"-certfile", kOptionalArgument, "Verification certificates"},
    {"-signer", kOptionalArgument, "Signer certificate"},
    {"-inkey", kOptionalArgument, "Signing private key"},
    {"-nointern", kBooleanArgument, "Ignore embedded signer certificates"},
    {"-noverify", kBooleanArgument, "Skip certificate chain verification"},
    {"-in", kOptionalArgument, "Input file"},
    {"-out", kOptionalArgument, "Output file"},
    {"-outform", kOptionalArgument, "Output format"},
    {"", kOptionalArgument, "Recipient certificate"},
};

static int EncryptSmime(
    const ordered_args::ordered_args_map_t &parsed_args,
    const args_list_t &extra_args) {
  using namespace ordered_args;
  std::string in_path, out_path, outform;
  GetLastString(&in_path, "-in", "", parsed_args);
  GetLastString(&out_path, "-out", "", parsed_args);
  GetLastString(&outform, "-outform", "", parsed_args);

  if (CountArgument(parsed_args, "-encrypt") != 1 ||
      CountArgument(parsed_args, "-verify") != 0 ||
      CountArgument(parsed_args, "-sign") != 0 ||
      CountArgument(parsed_args, "-binary") != 1 ||
      CountArgument(parsed_args, "-aes256") != 1 ||
      CountArgument(parsed_args, "-certfile") != 0 ||
      CountArgument(parsed_args, "-signer") != 0 ||
      CountArgument(parsed_args, "-inkey") != 0 ||
      CountArgument(parsed_args, "-nointern") != 0 ||
      CountArgument(parsed_args, "-noverify") != 0 ||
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

  bssl::UniquePtr<BIO> in(BIO_new_file(in_path.c_str(), "rb"));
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

static bssl::UniquePtr<STACK_OF(X509)> LoadCertificates(
    const std::string &path) {
  bssl::UniquePtr<BIO> input(BIO_new_file(path.c_str(), "r"));
  bssl::UniquePtr<STACK_OF(X509_INFO)> infos(
      input == nullptr
          ? nullptr
          : PEM_X509_INFO_read_bio(input.get(), nullptr, nullptr, nullptr));
  bssl::UniquePtr<STACK_OF(X509)> certs(sk_X509_new_null());
  if (infos == nullptr || certs == nullptr) {
    return nullptr;
  }
  for (size_t i = 0; i < sk_X509_INFO_num(infos.get()); i++) {
    X509 *cert = sk_X509_INFO_value(infos.get(), i)->x509;
    if (cert != nullptr) {
      if (!X509_up_ref(cert)) {
        return nullptr;
      }
      if (!sk_X509_push(certs.get(), cert)) {
        X509_free(cert);
        return nullptr;
      }
    }
  }
  if (sk_X509_num(certs.get()) == 0) {
    return nullptr;
  }
  return certs;
}

static int NoPassword(char *, int, int, void *) { return 0; }

static int SignSmime(
    const ordered_args::ordered_args_map_t &parsed_args,
    const args_list_t &extra_args) {
  using namespace ordered_args;
  std::string signer_path, key_path;
  GetLastString(&signer_path, "-signer", "", parsed_args);
  GetLastString(&key_path, "-inkey", "", parsed_args);
  if (CountArgument(parsed_args, "-sign") != 1 ||
      CountArgument(parsed_args, "-encrypt") != 0 ||
      CountArgument(parsed_args, "-verify") != 0 ||
      CountArgument(parsed_args, "-signer") != 1 || signer_path.empty() ||
      CountArgument(parsed_args, "-inkey") != 1 || key_path.empty() ||
      CountArgument(parsed_args, "-certfile") != 0 ||
      CountArgument(parsed_args, "-nointern") != 0 ||
      CountArgument(parsed_args, "-noverify") != 0 ||
      CountArgument(parsed_args, "-binary") != 0 ||
      CountArgument(parsed_args, "-aes256") != 0 ||
      CountArgument(parsed_args, "-in") != 0 ||
      CountArgument(parsed_args, "-out") != 0 ||
      CountArgument(parsed_args, "-outform") != 0 || !extra_args.empty()) {
    fprintf(stderr,
            "Only smime -sign -signer CERT -inkey KEY with input on stdin "
            "is supported\n");
    return kToolExitFailure;
  }

  std::vector<uint8_t> input, canonical, signature_der, output;
  if (!ReadSmimeInput(stdin, &input) ||
      !CanonicalizeSmimeText(input, &canonical)) {
    fprintf(stderr, "Failed to read S/MIME signing input\n");
    return kToolExitFailure;
  }
  bssl::UniquePtr<BIO> cert_bio(BIO_new_file(signer_path.c_str(), "r"));
  bssl::UniquePtr<X509> cert(
      cert_bio == nullptr
          ? nullptr
          : PEM_read_bio_X509(cert_bio.get(), nullptr, nullptr, nullptr));
  bssl::UniquePtr<BIO> key_bio(BIO_new_file(key_path.c_str(), "r"));
  bssl::UniquePtr<EVP_PKEY> key(
      key_bio == nullptr ? nullptr
                         : PEM_read_bio_PrivateKey(
                               key_bio.get(), nullptr, NoPassword, nullptr));
  if (cert == nullptr || key == nullptr) {
    fprintf(stderr, "Failed to load signer certificate or private key\n");
    return kToolExitFailure;
  }
  if (!X509_check_private_key(cert.get(), key.get())) {
    fprintf(stderr, "private key does not match certificate\n");
    return kToolExitFailure;
  }
  if (!BuildSmimeSignedData(canonical, cert.get(), key.get(),
                            &signature_der) ||
      !WriteSmimeSignedMessage(canonical, signature_der, &output)) {
    fprintf(stderr, "Failed to sign S/MIME input\n");
    return kToolExitFailure;
  }
  if ((!output.empty() &&
       fwrite(output.data(), 1, output.size(), stdout) != output.size()) ||
      fflush(stdout) != 0) {
    fprintf(stderr, "Failed to write signed S/MIME output\n");
    return kToolExitFailure;
  }
  return kToolExitSuccess;
}

static int VerifySmime(
    const ordered_args::ordered_args_map_t &parsed_args,
    const args_list_t &extra_args) {
  using namespace ordered_args;
  std::string certfile;
  GetLastString(&certfile, "-certfile", "", parsed_args);
  if (CountArgument(parsed_args, "-verify") != 1 ||
      CountArgument(parsed_args, "-encrypt") != 0 ||
      CountArgument(parsed_args, "-sign") != 0 ||
      CountArgument(parsed_args, "-certfile") != 1 || certfile.empty() ||
      CountArgument(parsed_args, "-signer") != 0 ||
      CountArgument(parsed_args, "-inkey") != 0 ||
      CountArgument(parsed_args, "-nointern") != 1 ||
      CountArgument(parsed_args, "-noverify") != 1 ||
      CountArgument(parsed_args, "-binary") != 0 ||
      CountArgument(parsed_args, "-aes256") != 0 ||
      CountArgument(parsed_args, "-in") != 0 ||
      CountArgument(parsed_args, "-out") != 0 ||
      CountArgument(parsed_args, "-outform") != 0 || !extra_args.empty()) {
    fprintf(stderr,
            "Only smime -verify -certfile CERT -nointern -noverify with "
            "S/MIME input on stdin is supported\n");
    return kToolExitFailure;
  }

  std::vector<uint8_t> input;
  ParsedSmimeSignedMessage message;
  if (!ReadSmimeInput(stdin, &input) ||
      !ParseSmimeSignedMessage(input, &message)) {
    fprintf(stderr, "Failed to parse S/MIME input\n");
    return kToolExitFailure;
  }

  bssl::UniquePtr<STACK_OF(X509)> certs = LoadCertificates(certfile);
  std::vector<uint8_t> verified;
  ERR_clear_error();
  if (certs == nullptr ||
      !VerifySmimeSignedMessage(message, certs.get(), &verified)) {
    const uint32_t error = ERR_peek_last_error();
    if (ERR_GET_LIB(error) == ERR_LIB_PKCS7 &&
        ERR_GET_REASON(error) == PKCS7_R_SIGNER_CERTIFICATE_NOT_FOUND) {
      fprintf(stderr, "signer certificate not found\n");
    }
    fprintf(stderr, "Verification failure\n");
    return kToolExitFailure;
  }
  if ((!verified.empty() &&
       fwrite(verified.data(), 1, verified.size(), stdout) != verified.size()) ||
      fflush(stdout) != 0) {
    fprintf(stderr, "Failed to write verified content\n");
    return kToolExitFailure;
  }
  fprintf(stderr, "Verification successful\n");
  return kToolExitSuccess;
}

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
  if (HasArgument(parsed_args, "-sign")) {
    return SignSmime(parsed_args, extra_args);
  }
  if (HasArgument(parsed_args, "-verify")) {
    return VerifySmime(parsed_args, extra_args);
  }
  return EncryptSmime(parsed_args, extra_args);
}
