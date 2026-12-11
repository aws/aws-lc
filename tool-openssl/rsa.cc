// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/asn1.h>
#include <openssl/pem.h>
#include <openssl/rsa.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <cstdio>
#include <string>
#include <vector>
#include "internal.h"
#include "openssl/base.h"
#include "openssl/bio.h"
#include "openssl/x509.h"

static const argument_t kArguments[] = {
  { "-help", kBooleanArgument, "Display option summary" },
  { "-in", kOptionalArgument, "RSA key input file" },
  { "-inform", kOptionalArgument, "Input format (PEM or DER), default PEM" },
  { "-out", kOptionalArgument, "Output file to write to" },
  { "-outform", kOptionalArgument, "Output format (PEM or DER), default PEM" },
  { "-pubin", kBooleanArgument, "Read only public components from input" },
  { "-pubout", kBooleanArgument, "Output only public components" },
  { "-noout", kBooleanArgument, "Prevents output of the encoded version of the RSA key" },
  { "-modulus", kBooleanArgument, "Prints out the value of the modulus of the RSA key" },
  { "-passin", kOptionalArgument, "Input file pass phrase source" },
  { "-passout", kOptionalArgument, "Output file pass phrase source" },
  { "-des3", kBooleanArgument, "Encrypt PEM private key output with DES-EDE3-CBC" },
  { "-aes128", kBooleanArgument, "Encrypt PEM private key output with AES-128-CBC" },
  { "-aes192", kBooleanArgument, "Encrypt PEM private key output with AES-192-CBC" },
  { "-aes256", kBooleanArgument, "Encrypt PEM private key output with AES-256-CBC" },
  { "-RSAPublicKey_in", kOptionalArgument,
    "Pass in the RSAPublicKey format. (no-op, we fallback to this"
    " format if the initial parse is unsuccessful)" },
  { "", kOptionalArgument, "" }
};

static bool handleModulus(RSA *rsa, BIO* out_file) {
  bool ret_val = false;
  const BIGNUM *n = RSA_get0_n(rsa);
  if (!n) {
    fprintf(stderr, "Error: unable to load modulus\n");
    return false;
  }
  char *hex_modulus = BN_bn2hex(n);
  if (!hex_modulus) {
    fprintf(stderr, "Error: unable to convert modulus to hex\n");
    return false;
  }
  for (char *p = hex_modulus; *p; ++p) {
    *p = toupper(*p);
  }
  if(BIO_puts(out_file, "Modulus=") > 0 &&
    BIO_puts(out_file, hex_modulus) > 0 &&
    BIO_puts(out_file, "\n") > 0) {
    ret_val = true;
  }
  OPENSSL_free(hex_modulus);
  return ret_val;
}

static const EVP_CIPHER *CipherForOption(const std::string &option) {
  if (option == "-des3") {
    return EVP_des_ede3_cbc();
  }
  if (option == "-aes128") {
    return EVP_aes_128_cbc();
  }
  if (option == "-aes192") {
    return EVP_aes_192_cbc();
  }
  if (option == "-aes256") {
    return EVP_aes_256_cbc();
  }
  return nullptr;
}

// OpenSSL 1.1.1 prompts even for -passin pass:. If stdin ends at the
// prompt, the explicitly supplied empty password is still a valid input.
static int PromptForEmptyPassin(char *buf, int size, int rwflag, void *) {
  int len = PEM_def_callback(buf, size, rwflag, nullptr);
  if (len < 0 && feof(stdin) && !ferror(stdin)) {
    ERR_clear_error();
    return 0;
  }
  return len;
}

// Map arguments using tool/args.cc
int rsaTool(const args_list_t &args) {
  using namespace ordered_args;
  ordered_args_map_t parsed_args;
  args_list_t extra_args;
  if (!ParseOrderedKeyValueArguments(parsed_args, extra_args, args, kArguments) ||
      extra_args.size() > 0) {
    PrintUsage(kArguments);
    return kToolExitFailure;
  }

  std::string in_path, out_path;
  Password passin, passout;
  bool noout = false, help = false, pubin = false, pubout = false;
  int input_format = FORMAT_UNKNOWN;
  int output_format = FORMAT_PEM;

  GetBoolArgument(&help, "-help", parsed_args);
  GetLastString(&in_path, "-in", "", parsed_args);
  GetLastString(&out_path, "-out", "", parsed_args);
  GetLastString(&passin.get(), "-passin", "", parsed_args);
  GetLastString(&passout.get(), "-passout", "", parsed_args);
  // Like OpenSSL 1.1.1, the last cipher option wins.
  const std::string cipher_option = GetLastOption(
      {"-des3", "-aes128", "-aes192", "-aes256"}, "", parsed_args);
  const EVP_CIPHER *cipher = CipherForOption(cipher_option);
  GetBoolArgument(&pubin, "-pubin", parsed_args);
  GetBoolArgument(&pubout, "-pubout", parsed_args);
  GetBoolArgument(&noout, "-noout", parsed_args);

  // Display rsa tool option summary
  if (help) {
    PrintUsage(kArguments);
    return kToolExitSuccess;
  }

  // Validate each format in order, even if a later flag overrides it.
  for (const auto &arg : parsed_args) {
    if (arg.first != "-inform" && arg.first != "-outform") {
      continue;
    }
    int &format = arg.first == "-inform" ? input_format : output_format;
    if (isStringUpperCaseEqual(arg.second, "DER")) {
      format = FORMAT_DER;
    } else if (isStringUpperCaseEqual(arg.second, "PEM")) {
      format = FORMAT_PEM;
    } else {
      fprintf(stderr,
              "Error: '%s' option must specify a valid encoding DER|PEM\n",
              arg.first.c_str());
      return kToolExitFailure;
    }
  }

  if (pubin) {
    // If reading a public key, then we can only output a public key.
    pubout = true;
  }

  // -noout leaves at most the public modulus, which is not secret.
  const bool private_output = !pubout && !noout;
  // Like OpenSSL 1.1.1, a cipher applies only to PEM private key output.
  const bool encrypt_output =
      cipher != nullptr && private_output && output_format == FORMAT_PEM;

  const bool has_passin = HasArgument(parsed_args, "-passin");
  const bool has_passout = HasArgument(parsed_args, "-passout");
  // ExtractPasswords skips an empty source, but an option that is present must
  // name a valid one. When both options name the same file or stdin, it reads
  // the input pass phrase from the first line and the output one from the
  // second.
  if ((has_passin && passin.empty()) || (has_passout && passout.empty()) ||
      !pass_util::ExtractPasswords(passin, passout)) {
    fprintf(stderr, "Error: Failed to extract password\n");
    return kToolExitFailure;
  }

  if (encrypt_output && has_passout && passout.empty()) {
    // OpenSSL 1.1.1 fails here too. The PEM writer would otherwise encrypt
    // the key under an empty pass phrase.
    fprintf(stderr,
            "Error: -passout must supply a non-empty pass phrase to "
            "encrypt the key\n");
    return kToolExitFailure;
  }
  if (cipher != nullptr && private_output && output_format == FORMAT_DER) {
    // OpenSSL 1.1.1 does this silently.
    fprintf(stderr,
            "Warning: %s is ignored with -outform DER; the private key is "
            "written unencrypted\n",
            cipher_option.c_str());
  }

  pem_password_cb *password_cb = nullptr;
  const char *password = nullptr;
  if (has_passin) {
    if (passin.empty()) {
      password_cb = PromptForEmptyPassin;
    } else {
      password = passin.get().c_str();
    }
  }

  // A read-only memory BIO borrows its input, so keep the buffer alive longer.
  std::vector<uint8_t> buffered_input;
  bssl::UniquePtr<BIO> in_file;
  if (in_path.empty()) {
    in_file.reset(BIO_new_fp(stdin, BIO_NOCLOSE));
  } else {
    in_file.reset(BIO_new_file(in_path.c_str(), "rb"));
  }
  if (!in_file) {
    fprintf(stderr, "Error: unable to open RSA key input '%s'\n",
            in_path.c_str());
    return kToolExitFailure;
  }

  if (input_format == FORMAT_UNKNOWN) {
    // All supported DER keys start with an ASN.1 SEQUENCE. Don't try a DER
    // decoder on PEM: it consumes the header, and a pipe cannot rewind.
    FILE *fp = nullptr;
    if (!BIO_get_fp(in_file.get(), &fp)) {
      return kToolExitFailure;
    }
    int first = fgetc(fp);
    if (first == EOF || ungetc(first, fp) == EOF) {
      fprintf(stderr, "Error: unable to read RSA key input\n");
      return kToolExitFailure;
    }
    if (first != (V_ASN1_CONSTRUCTED | V_ASN1_SEQUENCE)) {
      input_format = FORMAT_PEM;
    } else if (BIO_tell(in_file.get()) < 0) {
      // The DER tag can also be the '0' in a PEM preamble. Only ambiguous,
      // non-seekable input needs buffering (ReadAll is bounded at 1 MiB).
      if (!ReadAll(&buffered_input, fp) || buffered_input.empty()) {
        return kToolExitFailure;
      }
      in_file.reset(
          BIO_new_mem_buf(buffered_input.data(), buffered_input.size()));
      if (!in_file) {
        return kToolExitFailure;
      }
    }
  }

  bssl::UniquePtr<RSA> rsa;
  // Load the key
  if (pubin) {
    if (input_format == FORMAT_DER || input_format == FORMAT_UNKNOWN) {
      // OpenSSL prioritizes PKCS#8 SubjectPublicKeyInfo format first.
      bssl::UniquePtr<EVP_PKEY> pkey(d2i_PUBKEY_bio(in_file.get(), nullptr));
      if (pkey) {
        rsa.reset(EVP_PKEY_get1_RSA(pkey.get()));
      }
      if (!rsa && BIO_seek(in_file.get(), 0) == 0) {
        // Try raw RSAPublicKey format.
        // This is the "RSAPublicKey_in" flag in OpenSSL, but we support
        // this behind a no-op flag and an automatic fallback.
        rsa.reset(d2i_RSAPublicKey_bio(in_file.get(), nullptr));
      }
    }
    if (input_format == FORMAT_PEM || (!rsa && input_format == FORMAT_UNKNOWN &&
                                       BIO_seek(in_file.get(), 0) == 0)) {
      bssl::UniquePtr<EVP_PKEY> pkey(
          PEM_read_bio_PUBKEY(in_file.get(), nullptr, nullptr, nullptr));
      if (pkey) {
        rsa.reset(EVP_PKEY_get1_RSA(pkey.get()));
      }
      if (!rsa && BIO_seek(in_file.get(), 0) == 0) {
        rsa.reset(PEM_read_bio_RSA_PUBKEY(in_file.get(), nullptr, nullptr, nullptr));
      }
    }
  } else {
    if (input_format == FORMAT_DER || input_format == FORMAT_UNKNOWN) {
      // |d2i_PrivateKey_bio| tries PKCS#8, then falls back to PKCS#1, from one
      // ASN.1 object. No rewind is needed, so this also works on a pipe.
      bssl::UniquePtr<EVP_PKEY> pkey(d2i_PrivateKey_bio(in_file.get(), nullptr));
      if (pkey) {
        rsa.reset(EVP_PKEY_get1_RSA(pkey.get()));
      }
    }
    if (input_format == FORMAT_PEM || (!rsa && input_format == FORMAT_UNKNOWN &&
                                       BIO_seek(in_file.get(), 0) == 0)) {
      // This reader handles both traditional RSA and PKCS#8 PEM in one pass.
      rsa.reset(PEM_read_bio_RSAPrivateKey(in_file.get(), nullptr, password_cb,
                                           const_cast<char *>(password)));
    }
  }

  if (!rsa) {
    fprintf(stderr, "Error: unable to read RSA %s key from '%s'\n",
            pubin ? "public" : "private", in_path.c_str());
    ERR_print_errors_fp(stderr);
    return kToolExitFailure;
  }

  bssl::UniquePtr<BIO> out_file;
  if (!out_path.empty()) {
    if (private_output) {
      out_file = NewPrivateFileBIO(out_path);
    } else {
      out_file.reset(BIO_new_file(out_path.c_str(), "wb"));
    }
  } else {
    out_file.reset(BIO_new_fp(stdout, BIO_NOCLOSE));
  }
  if (!out_file) {
    fprintf(stderr, "Error: unable to open output file '%s'\n", out_path.c_str());
    return kToolExitFailure;
  }

  // The "rsa" command does not order output based on parameters:
  if (HasArgument(parsed_args, "-modulus")) {
    if (!handleModulus(rsa.get(), out_file.get())) {
      return kToolExitFailure;
    }
  }

  if (!noout) {
    fprintf(stderr, "writing RSA key\n");
    // OpenSSL 1.1.1 rsa writes private keys as PKCS#1, but -pubout and
    // -pubin use SubjectPublicKeyInfo, not a bare PKCS#1 RSAPublicKey.
    int ok = 0;
    if (pubout) {
      ok = output_format == FORMAT_DER
               ? i2d_RSA_PUBKEY_bio(out_file.get(), rsa.get())
               : PEM_write_bio_RSA_PUBKEY(out_file.get(), rsa.get());
    } else {
      // With a cipher and no -passout, the null pass phrase makes the PEM
      // writer prompt for one twice, as OpenSSL 1.1.1 does.
      const bool use_passout = encrypt_output && has_passout;
      ok = output_format == FORMAT_DER
               ? i2d_RSAPrivateKey_bio(out_file.get(), rsa.get())
               : PEM_write_bio_RSAPrivateKey(
                     out_file.get(), rsa.get(),
                     encrypt_output ? cipher : nullptr,
                     use_passout ? reinterpret_cast<const unsigned char *>(
                                       passout.get().data())
                                 : nullptr,
                     use_passout ? static_cast<int>(passout.size()) : 0,
                     nullptr, nullptr);
    }
    if (ok != 1) {
      fprintf(stderr, "Error: unable to write RSA %s key\n",
              pubout ? "public" : "private");
      ERR_print_errors_fp(stderr);
      return kToolExitFailure;
    }
  }

  return kToolExitSuccess;
}
