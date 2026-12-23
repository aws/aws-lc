// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <fcntl.h>
#include <string.h>
#include <iostream>

#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/mem.h>
#include <openssl/pem.h>

#include "internal.h"

// MD5 command currently only supports stdin
static const argument_t kArguments[] = {
    {"-help", kBooleanArgument, "Display option summary"},
    {"-binary", kBooleanArgument, "Output in binary form"},
    {"-hex", kBooleanArgument, "Output as hex dump"},
    {"-r", kBooleanArgument,
     "Output digest in coreutils format: <hash> *<file>"},
    {"-md5", kBooleanArgument, "Supported digest function"},
    {"-ripemd160", kBooleanArgument, "Supported digest function"},
    {"-sha1", kBooleanArgument, "Supported digest function"},
    {"-sha256", kBooleanArgument, "Supported digest function (default)"},
    {"-sha224", kBooleanArgument, "Supported digest function"},
    {"-sha384", kBooleanArgument, "Supported digest function"},
    {"-sha512", kBooleanArgument, "Supported digest function"},
    {"-hmac", kOptionalArgument,
     "Create a hashed MAC with the corresponding key"},
    {"-mac", kOptionalArgument,
     "Create a MAC with the key from -macopt (only HMAC is supported)"},
    {"-macopt", kDuplicateArgument,
     "MAC key as key:<string> or hexkey:<hex>; the last one is used"},
    {"-sigopt", kDuplicateArgument, "Signature parameter in n:v form"},
    {"-passin", kOptionalArgument, "Input file pass phrase source"},
    {"-sign", kOptionalArgument, "Sign digest using private key"},
    {"-out", kOptionalArgument, "Output to filename rather than stdout"},
    {"-verify", kOptionalArgument, "Verify a signature using public key"},
    {"-signature", kOptionalArgument, "File with signature to verify"},
    {"-keyform", kOptionalArgument, "key file format (only PEM is supported)"},
    {"", kOptionalArgument, ""}};

static bool LoadPrivateKey(const std::string &key_file_path,
                           Password &passin,
                           bssl::UniquePtr<EVP_PKEY> &pkey) {
  ScopedFILE key_file(fopen(key_file_path.c_str(), "rb"));

  if (!key_file) {
    fprintf(stderr, "Failed to open %s", key_file_path.c_str());
    return false;
  }

  if (!passin.empty() && !pass_util::ExtractPassword(passin)) {
    fprintf(stderr, "Error: Failed to extract password\n");
    return false;
  }

  pkey.reset(PEM_read_PrivateKey(key_file.get(), nullptr, nullptr,
                                 const_cast<char *>(passin.get().c_str())));

  if (!pkey) {
    fprintf(stderr, "Failed to read private key from %s",
            key_file_path.c_str());
    return false;
  }

  return true;
}

static bool LoadPublicKey(const std::string &key_file_path,
                          bssl::UniquePtr<EVP_PKEY> &pkey) {
  ScopedFILE key_file(fopen(key_file_path.c_str(), "rb"));

  if (!key_file) {
    fprintf(stderr, "Failed to open %s", key_file_path.c_str());
    return false;
  }

  pkey.reset(PEM_read_PUBKEY(key_file.get(), nullptr, nullptr, nullptr));

  if (!pkey) {
    fprintf(stderr, "Failed to read public key from %s", key_file_path.c_str());
    return false;
  }

  return true;
}

static std::string GetSigName(int nid) {
  switch (nid) {
    case EVP_PKEY_RSA:
      return "RSA";

    case EVP_PKEY_RSA_PSS:
      return "RSA-PSS";

    case EVP_PKEY_EC:
      return "ECDSA";

    default: {
      /* Try to output provider-registered sig alg name */
      const char *name = OBJ_nid2sn(nid);
      return name ? std::string(name) : "UNKNOWN";
    }
  }
}

static bool GenerateHash(FILE *in_file, const std::string &in_path,
                         const EVP_MD *digest, std::vector<uint8_t> &hash) {
  bssl::ScopedEVP_MD_CTX ctx;

  if (!EVP_DigestInit_ex(ctx.get(), digest, nullptr)) {
    fprintf(stderr, "Failed to initialize digest context.\n");
    return false;
  }

  uint8_t buf[4096];
  for (;;) {
    if (feof(in_file)) {
      break;
    }

    size_t n = fread(buf, 1, sizeof(buf), in_file);

    if (ferror(in_file)) {
      fprintf(stderr, "Error reading from '%s'.\n", in_path.c_str());
      return false;
    }

    if (!EVP_DigestUpdate(ctx.get(), buf, n)) {
      fprintf(stderr, "Failed to update signature.\n");
      return false;
    }
  }

  unsigned hash_len = hash.size();

  if (!EVP_DigestFinal_ex(ctx.get(), hash.data(), &hash_len)) {
    fprintf(stderr, "Failed to finish signature.\n");
    return false;
  }

  hash.resize(hash_len);

  return true;
}

// Decode directly into the key buffer: OPENSSL_hexstr2buf only scans the
// first INT16_MAX characters.
static bool DecodeHexKey(const char *hex, size_t len, std::string &out) {
  if (len == 0 || len % 2 != 0) {
    return false;
  }
  out.resize(len / 2);
  for (size_t i = 0; i < out.size(); i++) {
    uint8_t hi = 0, lo = 0;
    if (!OPENSSL_fromxdigit(&hi, hex[2 * i]) ||
        !OPENSSL_fromxdigit(&lo, hex[2 * i + 1])) {
      return false;
    }
    out[i] = static_cast<char>((hi << 4) | lo);
  }
  return true;
}

// ParseMacOpts sets |key| to the HMAC key specified by the -macopt options in
// |args|. As in OpenSSL, every option must be valid and the last one determines
// the key. The values are read in place, without copying them, and errors do
// not include a value, because it may contain key material.
static bool ParseMacOpts(const ordered_args::ordered_args_map_t &args,
                         Password &key) {
  for (const auto &arg : args) {
    if (arg.first != "-macopt") {
      continue;
    }
    const std::string &macopt = arg.second;
    const size_t colon = macopt.find(':');
    if (colon == std::string::npos) {
      fprintf(stderr,
              "Error: Invalid -macopt: missing ':' (expected key:<string> or "
              "hexkey:<hex>)\n");
      return false;
    }

    const std::string name = macopt.substr(0, colon);
    const char *value = macopt.data() + colon + 1;
    const size_t len = macopt.size() - colon - 1;
    key.clear();
    if (name == "key") {
      key.get().assign(value, len);
    } else if (name == "hexkey") {
      if (!DecodeHexKey(value, len, key.get())) {
        fprintf(stderr,
                "Error: Invalid -macopt hexkey: expected one or more pairs of "
                "hex digits\n");
        return false;
      }
    } else {
      fprintf(stderr,
              "Error: Unsupported -macopt parameter (expected key:<string> or "
              "hexkey:<hex>)\n");
      return false;
    }
  }

  return true;
}

static bool GenerateHMAC(FILE *in_file, const std::string &in_path,
                         const char *hmac_key, const size_t hmac_key_len,
                         const EVP_MD *digest, std::vector<uint8_t> &mac) {
  bssl::ScopedHMAC_CTX ctx;
  if (!HMAC_Init_ex(ctx.get(), hmac_key, hmac_key_len, digest, nullptr)) {
    fprintf(stderr, "Failed to initialize HMAC_Init_ex.\n");
    return false;
  }

  uint8_t buf[4096];
  for (;;) {
    if (feof(in_file)) {
      break;
    }

    size_t n = fread(buf, 1, sizeof(buf), in_file);

    if (ferror(in_file)) {
      fprintf(stderr, "Error reading from '%s'.\n", in_path.c_str());
      return false;
    }

    if (!HMAC_Update(ctx.get(), buf, n)) {
      fprintf(stderr, "Failed to update HMAC.\n");
      return false;
    }
  }

  unsigned mac_len = mac.size();
  if (!HMAC_Final(ctx.get(), mac.data(), &mac_len)) {
    fprintf(stderr, "Failed to finalize HMAC.\n");
    return false;
  }

  mac.resize(mac_len);

  return true;
}

static bool GenerateSignature(EVP_PKEY *pkey, FILE *in_file,
                              const std::string &in_path, const EVP_MD *digest,
                              const std::vector<std::string> &sigopts,
                              std::vector<uint8_t> &signature) {
  bssl::ScopedEVP_MD_CTX ctx;
  EVP_PKEY_CTX *pctx = nullptr;

  if (!EVP_DigestSignInit(ctx.get(), &pctx, digest, nullptr, pkey)) {
    fprintf(stderr, "Failed to initialize digest context.\n");
    return false;
  }

  if (sigopts.size() > 0) {
    for (const auto &sigopt : sigopts) {
      if (!ApplyPkeyCtrlString(pctx, sigopt.c_str())) {
        fprintf(stderr, "Signature parameter error \"%s\"\n", sigopt.c_str());
        return false;
      }
    }
  }

  uint8_t buf[4096];
  for (;;) {
    if (feof(in_file)) {
      break;
    }

    size_t n = fread(buf, 1, sizeof(buf), in_file);

    if (ferror(in_file)) {
      fprintf(stderr, "Error reading from '%s'.\n", in_path.c_str());
      return false;
    }

    if (!EVP_DigestSignUpdate(ctx.get(), buf, n)) {
      fprintf(stderr, "Failed to update signature.\n");
      return false;
    }
  }

  size_t signature_len = signature.size();

  if (!EVP_DigestSignFinal(ctx.get(), signature.data(), &signature_len)) {
    fprintf(stderr, "Failed to finish signature.\n");
    return false;
  }

  signature.resize(signature_len);

  return true;
}

static bool VerifySignature(EVP_PKEY *pkey, FILE *in_file,
                            const std::string &in_path, const EVP_MD *digest,
                            const std::vector<std::string> &sigopts,
                            const std::string &signature_file_path,
                            BIO *out_bio) {
  bssl::ScopedEVP_MD_CTX ctx;
  EVP_PKEY_CTX *pctx = nullptr;

  if (!EVP_DigestVerifyInit(ctx.get(), &pctx, digest, nullptr, pkey)) {
    fprintf(stderr, "Failed to initialize digest context.\n");
    return false;
  }

  if (sigopts.size() > 0) {
    for (const auto &sigopt : sigopts) {
      if (!ApplyPkeyCtrlString(pctx, sigopt.c_str())) {
        fprintf(stderr, "Signature parameter error \"%s\"\n", sigopt.c_str());
        return false;
      }
    }
  }

  uint8_t buf[4096];
  for (;;) {
    if (feof(in_file)) {
      break;
    }

    size_t n = fread(buf, 1, sizeof(buf), in_file);

    if (ferror(in_file)) {
      fprintf(stderr, "Error reading from '%s'.\n", in_path.c_str());
      return false;
    }

    if (!EVP_DigestVerifyUpdate(ctx.get(), buf, n)) {
      fprintf(stderr, "Failed to update signature.\n");
      return false;
    }
  }
  std::vector<uint8_t> signature;
  ScopedFILE signature_file(fopen(signature_file_path.c_str(), "rb"));
  if (!signature_file) {
    fprintf(stderr, "Error opening signature file %s.\n",
            signature_file_path.c_str());
    return false;
  }

  if (!ReadAll(&signature, signature_file.get())) {
    fprintf(stderr, "Error reading from signature file %s.\n",
            signature_file_path.c_str());
    return false;
  }

  if (EVP_DigestVerifyFinal(ctx.get(), signature.data(), signature.size()) ==
      1) {
    if (BIO_printf(out_bio, "Verified OK\n") <= 0) {
      goto end;
    }
    return true;
  }
  if (BIO_printf(out_bio, "Verification failure\n") <= 0) {
    goto end;
  }
  return false;

end:
  fprintf(stderr, "Error writing output to %s.\n", in_path.c_str());
  return false;
}

static bool WriteOutput(BIO *out_bio, const std::vector<uint8_t> &data,
                        const std::string &sig_name,
                        const std::string &digest_name,
                        const std::string &in_path, bool from_stdin,
                        bool out_bin, bool reverse) {
  if (out_bin) {
    if (BIO_write(out_bio, data.data(), data.size()) <= 0) {
      goto end;
    }
  } else if (reverse) {
    // coreutils-style output matching `openssl dgst -r`: "<hash> *<file>".
    // A newline in the filename is escaped as "\n" and the record is prefixed
    // with a backslash so it stays on one line, matching OpenSSL. Backslashes
    // are not escaped, consistent with OpenSSL.
    bool escaped_newline = false;
    std::string name;
    name.reserve(in_path.size());
    for (char c : in_path) {
      if (c == '\n') {
        escaped_newline = true;
        name.append("\\n");
      } else {
        name.push_back(c);
      }
    }
    if (escaped_newline && BIO_puts(out_bio, "\\") <= 0) {
      goto end;
    }
    for (size_t i = 0; i < data.size(); i++) {
      if (BIO_printf(out_bio, "%02x", data[i]) <= 0) {
        goto end;
      }
    }
    if (BIO_printf(out_bio, " *%s\n", name.c_str()) <= 0) {
      goto end;
    }
  } else {
    if (from_stdin) {
      // OpenSSL 1.1.1 omits the algorithm label for stdin, but not for a
      // file named "stdin".
      if (BIO_puts(out_bio, "(stdin)= ") <= 0) {
        goto end;
      }
    } else {
      if (!sig_name.empty() &&
          BIO_printf(out_bio, "%s-", sig_name.c_str()) <= 0) {
        goto end;
      }
      if (BIO_printf(out_bio, "%s(%s)= ", digest_name.c_str(),
                     in_path.c_str()) <= 0) {
        goto end;
      }
    }

    for (size_t i = 0; i < data.size(); i++) {
      if (BIO_printf(out_bio, "%02x", data[i]) <= 0) {
        goto end;
      }
    }

    if (BIO_printf(out_bio, "\n") <= 0) {
      goto end;
    }
  }

  return true;

end:
  fprintf(stderr, "Error writing output to %s.\n", in_path.c_str());
  return false;
}

static bool dgstToolInternal(const args_list_t &args, const EVP_MD *digest) {
  std::vector<std::string> in_files;

  using namespace ordered_args;
  ordered_args_map_t parsed_args;

  if (!ParseOrderedKeyValueArguments(parsed_args, in_files, args, kArguments)) {
    PrintUsage(kArguments);
    return false;
  }

  std::string mac_name, sign_key_file, out_path, verify_key_file,
      signature_file, keyform;
  std::vector<std::string> sigopts;
  Password passin, hmac_key;
  bool reverse = false;

  if (HasArgument(parsed_args, "-help")) {
    PrintUsage(kArguments);
    return true;
  }

  GetBoolArgument(&reverse, "-r", parsed_args);
  GetLastString(&hmac_key.get(), "-hmac", "", parsed_args);
  GetLastString(&mac_name, "-mac", "", parsed_args);
  GetString(&passin.get(), "-passin", "", parsed_args);
  GetString(&sign_key_file, "-sign", "", parsed_args);
  GetString(&out_path, "-out", "", parsed_args);
  GetString(&verify_key_file, "-verify", "", parsed_args);
  GetString(&signature_file, "-signature", "", parsed_args);
  GetString(&keyform, "-keyform", "PEM", parsed_args);
  FindAll(sigopts, "-sigopt", parsed_args);

  // Validate arguments
  const bool has_mac = HasArgument(parsed_args, "-mac");
  const bool has_macopt = HasArgument(parsed_args, "-macopt");
  // An empty key is valid, so do not infer this from |hmac_key|.
  const bool use_hmac = has_mac || HasArgument(parsed_args, "-hmac");
  // Likewise, an empty key path must fail to load, as in OpenSSL, rather than
  // select an unkeyed digest.
  const bool do_sign = HasArgument(parsed_args, "-sign");
  const bool do_verify = HasArgument(parsed_args, "-verify");

  if (do_verify + do_sign + HasArgument(parsed_args, "-hmac") + has_mac > 1) {
    fprintf(stderr,
            "Error: -verify, -sign, -hmac, and -mac cannot be used together\n");
    return false;
  }

  // OpenSSL applies -sigopt to the HMAC key: an unknown option fails, and in
  // OpenSSL 3.x a key: or hexkey: replaces the key. Reject it rather than
  // ignore it.
  if (use_hmac && !sigopts.empty()) {
    fprintf(stderr, "Error: -sigopt cannot be used with %s\n",
            has_mac ? "-mac; use -macopt" : "-hmac");
    return false;
  }

  // Only -verify reads -signature. OpenSSL fails here too, so reject it rather
  // than print a new MAC or signature and exit successfully.
  if ((use_hmac || do_sign) && HasArgument(parsed_args, "-signature")) {
    const char *const mode = do_sign ? "-sign" : (has_mac ? "-mac" : "-hmac");
    fprintf(stderr, "Error: -signature cannot be used with %s\n", mode);
    return false;
  }

  if (has_mac) {
    if (OPENSSL_strcasecmp(mac_name.c_str(), "HMAC") != 0) {
      fprintf(stderr,
              "Error: Unsupported -mac algorithm '%s' (only HMAC is "
              "supported)\n",
              mac_name.c_str());
      return false;
    }
    if (!has_macopt) {
      fprintf(stderr,
              "Error: -mac HMAC requires a key: use -macopt key:<string> or "
              "-macopt hexkey:<hex>\n");
      return false;
    }
    if (!ParseMacOpts(parsed_args, hmac_key)) {
      return false;
    }
  } else if (has_macopt) {
    fprintf(stderr, "Error: -macopt requires -mac\n");
    return false;
  }

  if (do_verify && signature_file.empty()) {
    fprintf(stderr,
            "Error: No signature to verify: use the -signature option\n");
    return false;
  }

  if (keyform != "PEM") {
    fprintf(stdout, "keyform=%s\n", keyform.c_str());
    fprintf(stderr, "Error: -keyform only accepts type PEM\n");
    return false;
  }

  // The parser has checked the option names and preserved their order, so
  // each explicit digest flag overrides the previous selection.
  for (const auto &arg : parsed_args) {
    if (const EVP_MD *md = EVP_get_digestbyname(arg.first.c_str() + 1)) {
      digest = md;
    }
  }
  if (digest == nullptr) {
    digest = EVP_sha256();
  }

  // As in OpenSSL, the last of -hex and -binary wins. With neither, only
  // -sign and -verify default to binary.
  const bool default_bin = do_sign || do_verify;
  const bool out_bin =
      GetLastOption({"-hex", "-binary"}, default_bin ? "-binary" : "-hex",
                    parsed_args) == "-binary";

  bssl::UniquePtr<BIO> out_bio;
  if (out_path.empty()) {
    out_bio.reset(
        BIO_new_fp(stdout, BIO_NOCLOSE | (out_bin ? 0 : BIO_FP_TEXT)));
  } else {
    out_bio.reset(BIO_new_file(out_path.c_str(), (out_bin ? "wb" : "w")));

    if (!out_bio) {
      fprintf(stderr, "Error: Failed to open output file: %s\n",
              out_path.c_str());
      return false;
    }
  }

  bssl::UniquePtr<EVP_PKEY> pkey;
  const bool from_stdin = in_files.empty();
  size_t i = 0;
  do {
    ScopedFILE in_file;
    std::string in_path;
    if (from_stdin) {
      in_path = "stdin";
      in_file.reset(stdin);
    } else {
      in_path = in_files[i++];
      in_file.reset(fopen(in_path.c_str(), "rb"));
      if (!in_file) {
        fprintf(stderr, "Error: unable to open input file '%s'\n",
                in_path.c_str());
        return false;
      }
    }

    if (use_hmac) {
      std::vector<uint8_t> mac(EVP_MD_size(digest));

      if (!GenerateHMAC(in_file.get(), in_path, hmac_key.get().data(),
                        hmac_key.size(), digest, mac)) {
        return false;
      }

      WriteOutput(out_bio.get(), mac, "HMAC", EVP_MD_get0_name(digest), in_path,
                  from_stdin, out_bin, reverse);
    } else if (do_verify) {
      if (!LoadPublicKey(verify_key_file, pkey)) {
        return false;
      }

      if (!VerifySignature(pkey.get(), in_file.get(), in_path, digest, sigopts,
                           signature_file, out_bio.get())) {
        return false;
      }
    } else if (do_sign) {
      if (!LoadPrivateKey(sign_key_file, passin, pkey)) {
        return false;
      }

      std::vector<uint8_t> signature(EVP_PKEY_size(pkey.get()));
      if (!GenerateSignature(pkey.get(), in_file.get(), in_path, digest,
                             sigopts, signature)) {
        return false;
      }

      WriteOutput(out_bio.get(), signature, GetSigName(EVP_PKEY_id(pkey.get())),
                  EVP_MD_get0_name(digest), in_path, from_stdin, out_bin,
                  reverse);
    } else {
      std::vector<uint8_t> hash(EVP_MAX_MD_SIZE);

      if (!GenerateHash(in_file.get(), in_path, digest, hash)) {
        return false;
      }

      WriteOutput(out_bio.get(), hash, "", EVP_MD_get0_name(digest), in_path,
                  from_stdin, out_bin, reverse);
    }
  } while (i < in_files.size());

  return true;
}

int dgstTool(const args_list_t &args) {
  return dgstToolInternal(args, nullptr) ? kToolExitSuccess : kToolExitFailure;
}
int md5Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_md5()) ? kToolExitSuccess
                                           : kToolExitFailure;
}
int sha1Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_sha1()) ? kToolExitSuccess
                                            : kToolExitFailure;
}
int sha224Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_sha224()) ? kToolExitSuccess
                                              : kToolExitFailure;
}
int sha256Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_sha256()) ? kToolExitSuccess
                                              : kToolExitFailure;
}
int sha384Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_sha384()) ? kToolExitSuccess
                                              : kToolExitFailure;
}
int sha512Tool(const args_list_t &args) {
  return dgstToolInternal(args, EVP_sha512()) ? kToolExitSuccess
                                              : kToolExitFailure;
}
