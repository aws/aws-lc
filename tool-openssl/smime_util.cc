// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "smime_util.h"

#include <algorithm>
#include <climits>
#include <cstring>
#include <map>
#include <string>
#include <vector>

#include <openssl/base64.h>
#include <openssl/bio.h>
#include <openssl/bytestring.h>
#include <openssl/evp.h>
#include <openssl/mem.h>
#include <openssl/obj.h>
#include <openssl/pkcs7.h>
#include <openssl/rand.h>
#include <openssl/x509.h>

namespace {

constexpr size_t kMaxSmimeInput = 20 * 1024 * 1024;
constexpr size_t kMaxSmimeContent = 16 * 1024 * 1024;
constexpr size_t kMaxSignatureDer = 1024 * 1024;
constexpr size_t kMaxHeaderLine = 4096;
constexpr size_t kMaxHeaderLines = 128;
constexpr size_t kMaxHeaderValue = 16 * 1024;
constexpr size_t kMaxHeaders = 32;
constexpr size_t kMaxBoundary = 200;

struct Line {
  size_t start;
  size_t end;
  size_t next;
  size_t eol_len;
  std::string text;
};

using Headers = std::map<std::string, std::string>;
using Parameters = std::map<std::string, std::string>;

bool IsAsciiAlnum(unsigned char c) {
  return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
         (c >= '0' && c <= '9');
}

std::string Lower(std::string value) {
  for (char &c : value) {
    if (c >= 'A' && c <= 'Z') {
      c = static_cast<char>(c - 'A' + 'a');
    }
  }
  return value;
}

std::string Trim(const std::string &value) {
  size_t start = 0;
  while (start < value.size() &&
         (value[start] == ' ' || value[start] == '\t')) {
    start++;
  }
  size_t end = value.size();
  while (end > start &&
         (value[end - 1] == ' ' || value[end - 1] == '\t')) {
    end--;
  }
  return value.substr(start, end - start);
}

bool NextLine(const std::string &input, size_t *offset, Line *out) {
  if (*offset >= input.size()) {
    return false;
  }
  out->start = *offset;
  const size_t lf = input.find('\n', *offset);
  if (lf == std::string::npos) {
    out->end = input.size();
    out->next = input.size();
    out->eol_len = 0;
  } else {
    out->end = lf;
    out->next = lf + 1;
    out->eol_len = 1;
    if (out->end > out->start && input[out->end - 1] == '\r') {
      out->end--;
      out->eol_len = 2;
    }
  }
  out->text = input.substr(out->start, out->end - out->start);
  *offset = out->next;
  return true;
}

bool ValidHeaderName(const std::string &name) {
  if (name.empty()) {
    return false;
  }
  for (unsigned char c : name) {
    if (!IsAsciiAlnum(c) && c != '-') {
      return false;
    }
  }
  return true;
}

bool ValidHeaderValue(const std::string &value) {
  for (unsigned char c : value) {
    if ((c < 0x20 && c != '\t') || c == 0x7f) {
      return false;
    }
  }
  return true;
}

bool ParseHeaders(const std::string &input, size_t *offset, Headers *out) {
  out->clear();
  std::string current_name;
  std::string current_value;
  auto flush = [&]() {
    if (current_name.empty()) {
      return true;
    }
    if (out->size() >= kMaxHeaders || out->count(current_name) != 0) {
      return false;
    }
    (*out)[current_name] = current_value;
    current_name.clear();
    current_value.clear();
    return true;
  };

  Line line;
  size_t line_count = 0;
  while (NextLine(input, offset, &line)) {
    line_count++;
    if (line_count > kMaxHeaderLines || line.text.size() > kMaxHeaderLine ||
        !ValidHeaderValue(line.text)) {
      return false;
    }
    if (line.text.empty()) {
      return flush();
    }
    if (line.text[0] == ' ' || line.text[0] == '\t') {
      if (current_name.empty()) {
        return false;
      }
      current_value += " " + Trim(line.text);
      if (current_value.size() > kMaxHeaderValue) {
        return false;
      }
      continue;
    }
    if (!flush()) {
      return false;
    }
    const size_t colon = line.text.find(':');
    if (colon == std::string::npos) {
      return false;
    }
    current_name = Lower(Trim(line.text.substr(0, colon)));
    current_value = Trim(line.text.substr(colon + 1));
    if (!ValidHeaderName(current_name) ||
        current_value.size() > kMaxHeaderValue) {
      return false;
    }
  }
  return false;
}

bool SplitParameters(const std::string &value, std::vector<std::string> *parts) {
  parts->clear();
  bool quoted = false;
  bool escaped = false;
  size_t start = 0;
  for (size_t i = 0; i < value.size(); i++) {
    const char c = value[i];
    if (escaped) {
      escaped = false;
    } else if (quoted && c == '\\') {
      escaped = true;
    } else if (c == '"') {
      quoted = !quoted;
    } else if (!quoted && c == ';') {
      parts->push_back(Trim(value.substr(start, i - start)));
      start = i + 1;
    }
  }
  if (quoted || escaped) {
    return false;
  }
  parts->push_back(Trim(value.substr(start)));
  return true;
}

bool ParseParameterValue(const std::string &input, std::string *out) {
  const std::string value = Trim(input);
  if (value.empty()) {
    return false;
  }
  if (value[0] != '"') {
    if (value.find('"') != std::string::npos) {
      return false;
    }
    *out = value;
    return true;
  }
  if (value.size() < 2 || value[value.size() - 1] != '"') {
    return false;
  }
  out->clear();
  for (size_t i = 1; i + 1 < value.size(); i++) {
    if (value[i] == '\\') {
      if (i + 2 >= value.size()) {
        return false;
      }
      i++;
    } else if (value[i] == '"') {
      return false;
    }
    out->push_back(value[i]);
  }
  return true;
}

bool ParseContentType(const std::string &value, std::string *media_type,
                      Parameters *parameters) {
  std::vector<std::string> parts;
  if (!SplitParameters(value, &parts) || parts.empty()) {
    return false;
  }
  *media_type = Lower(Trim(parts[0]));
  parameters->clear();
  for (size_t i = 1; i < parts.size(); i++) {
    const size_t equals = parts[i].find('=');
    if (equals == std::string::npos) {
      return false;
    }
    const std::string name = Lower(Trim(parts[i].substr(0, equals)));
    std::string parameter_value;
    if (!ValidHeaderName(name) || parameters->count(name) != 0 ||
        !ParseParameterValue(parts[i].substr(equals + 1), &parameter_value)) {
      return false;
    }
    (*parameters)[name] = parameter_value;
  }
  return true;
}

bool FindBoundaryLine(const std::string &input, size_t *offset,
                      const std::string &delimiter,
                      const std::string &unexpected_delimiter, Line *out) {
  while (NextLine(input, offset, out)) {
    if (out->text == unexpected_delimiter) {
      return false;
    }
    if (out->text == delimiter) {
      return true;
    }
  }
  return false;
}

bool StripStructuralEol(const std::string &input, size_t body_start,
                        size_t boundary_start, size_t eol_len,
                        size_t *body_end) {
  if (eol_len == 0 || boundary_start < body_start + eol_len) {
    return false;
  }
  if (eol_len == 1) {
    if (input[boundary_start - 1] != '\n') {
      return false;
    }
  } else if (eol_len == 2) {
    if (input[boundary_start - 2] != '\r' ||
        input[boundary_start - 1] != '\n') {
      return false;
    }
  } else {
    return false;
  }
  *body_end = boundary_start - eol_len;
  return true;
}

bool DecodeBase64(const std::string &body, std::vector<uint8_t> *out) {
  std::string encoded;
  encoded.reserve(body.size());
  for (unsigned char c : body) {
    if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
      continue;
    }
    if (!IsAsciiAlnum(c) && c != '+' && c != '/' && c != '=') {
      return false;
    }
    encoded.push_back(static_cast<char>(c));
  }
  if (encoded.empty() || encoded.size() % 4 != 0) {
    return false;
  }
  size_t max_decoded;
  if (!EVP_DecodedLength(&max_decoded, encoded.size()) ||
      max_decoded > kMaxSignatureDer) {
    return false;
  }
  out->resize(max_decoded);
  size_t decoded_len;
  if (!EVP_DecodeBase64(out->data(), &decoded_len, out->size(),
                        reinterpret_cast<const uint8_t *>(encoded.data()),
                        encoded.size())) {
    out->clear();
    return false;
  }
  out->resize(decoded_len);
  return true;
}

bool IsWhitespaceOnly(const std::string &input, size_t offset) {
  for (; offset < input.size(); offset++) {
    const char c = input[offset];
    if (c != ' ' && c != '\t' && c != '\r' && c != '\n') {
      return false;
    }
  }
  return true;
}

bool AddContentType(PKCS7_SIGNER_INFO *signer) {
  ASN1_OBJECT *value = OBJ_dup(OBJ_nid2obj(NID_pkcs7_data));
  X509_ATTRIBUTE *attr =
      value == nullptr
          ? nullptr
          : X509_ATTRIBUTE_create(NID_pkcs9_contentType, V_ASN1_OBJECT, value);
  if (attr == nullptr) {
    ASN1_OBJECT_free(value);
    return false;
  }
  if (!sk_X509_ATTRIBUTE_push(signer->auth_attr, attr)) {
    X509_ATTRIBUTE_free(attr);
    return false;
  }
  return true;
}

bool AddSmimeCapabilities(PKCS7_SIGNER_INFO *signer) {
  CBB cbb, sequence;
  if (!CBB_init(&cbb, 64) ||
      !CBB_add_asn1(&cbb, &sequence, CBS_ASN1_SEQUENCE)) {
    CBB_cleanup(&cbb);
    return false;
  }
  const int capabilities[] = {NID_aes_256_cbc, NID_aes_192_cbc,
                              NID_aes_128_cbc};
  for (int nid : capabilities) {
    CBB algorithm;
    if (!CBB_add_asn1(&sequence, &algorithm, CBS_ASN1_SEQUENCE) ||
        !OBJ_nid2cbb(&algorithm, nid)) {
      CBB_cleanup(&cbb);
      return false;
    }
  }

  uint8_t *der = nullptr;
  size_t der_len;
  if (!CBB_finish(&cbb, &der, &der_len) || der_len > INT_MAX) {
    CBB_cleanup(&cbb);
    OPENSSL_free(der);
    return false;
  }
  ASN1_STRING *value = ASN1_STRING_new();
  if (value == nullptr) {
    OPENSSL_free(der);
    return false;
  }
  ASN1_STRING_set0(value, der, (int)der_len);
  X509_ATTRIBUTE *attr = X509_ATTRIBUTE_create(
      NID_SMIMECapabilities, V_ASN1_SEQUENCE, value);
  if (attr == nullptr) {
    ASN1_STRING_free(value);
    return false;
  }
  if (!sk_X509_ATTRIBUTE_push(signer->auth_attr, attr)) {
    X509_ATTRIBUTE_free(attr);
    return false;
  }
  return true;
}

bool ContainsBoundaryLine(const std::vector<uint8_t> &content,
                          const std::string &boundary) {
  const std::string delimiter = "--" + boundary;
  size_t start = 0;
  while (start <= content.size()) {
    size_t end = start;
    while (end < content.size() && content[end] != '\n') {
      end++;
    }
    size_t line_end = end;
    if (line_end > start && content[line_end - 1] == '\r') {
      line_end--;
    }
    const size_t line_len = line_end - start;
    const bool opening =
        line_len == delimiter.size() &&
        memcmp(content.data() + start, delimiter.data(), delimiter.size()) == 0;
    const bool closing =
        line_len == delimiter.size() + 2 &&
        memcmp(content.data() + start, delimiter.data(), delimiter.size()) == 0 &&
        content[line_end - 2] == '-' && content[line_end - 1] == '-';
    if (opening || closing) {
      return true;
    }
    if (end == content.size()) {
      break;
    }
    start = end + 1;
  }
  return false;
}

bool GenerateBoundary(const std::vector<uint8_t> &content,
                      std::string *boundary) {
  static const char kHex[] = "0123456789ABCDEF";
  uint8_t random[16];
  for (size_t attempt = 0; attempt < 16; attempt++) {
    if (!RAND_bytes(random, sizeof(random))) {
      return false;
    }
    *boundary = "----";
    for (uint8_t byte : random) {
      boundary->push_back(kHex[byte >> 4]);
      boundary->push_back(kHex[byte & 0xf]);
    }
    if (!ContainsBoundaryLine(content, *boundary)) {
      return true;
    }
  }
  return false;
}

bool EncodeBase64Lines(const std::vector<uint8_t> &der,
                       std::string *encoded) {
  if (der.empty()) {
    return false;
  }
  size_t max_len;
  if (!EVP_EncodedLength(&max_len, der.size())) {
    return false;
  }
  std::vector<uint8_t> unwrapped(max_len);
  const int len = EVP_EncodeBlock(unwrapped.data(), der.data(), der.size());
  if (len <= 0) {
    return false;
  }
  encoded->clear();
  encoded->reserve(len + len / 64 + 1);
  for (int offset = 0; offset < len; offset += 64) {
    const int chunk = std::min(64, len - offset);
    encoded->append(reinterpret_cast<const char *>(unwrapped.data() + offset),
                    chunk);
    encoded->push_back('\n');
  }
  return true;
}

}  // namespace

bool ReadSmimeInput(FILE *in, std::vector<uint8_t> *out) {
  out->clear();
  uint8_t buffer[16 * 1024];
  for (;;) {
    const size_t len = fread(buffer, 1, sizeof(buffer), in);
    if (len > kMaxSmimeInput - out->size()) {
      fprintf(stderr, "S/MIME input is too large\n");
      return false;
    }
    out->insert(out->end(), buffer, buffer + len);
    if (len < sizeof(buffer)) {
      if (ferror(in)) {
        fprintf(stderr, "Failed to read S/MIME input\n");
        return false;
      }
      return true;
    }
  }
}

bool ParseSmimeSignedMessage(const std::vector<uint8_t> &input,
                             ParsedSmimeSignedMessage *out) {
  out->content.clear();
  out->signature_der.clear();
  if (input.empty() || input.size() > kMaxSmimeInput) {
    return false;
  }
  const std::string message(reinterpret_cast<const char *>(input.data()),
                            input.size());

  size_t offset = 0;
  Headers outer_headers;
  if (!ParseHeaders(message, &offset, &outer_headers)) {
    return false;
  }
  const auto content_type_it = outer_headers.find("content-type");
  if (content_type_it == outer_headers.end()) {
    return false;
  }
  std::string media_type;
  Parameters parameters;
  if (!ParseContentType(content_type_it->second, &media_type, &parameters) ||
      media_type != "multipart/signed") {
    return false;
  }
  const auto boundary_it = parameters.find("boundary");
  const auto protocol_it = parameters.find("protocol");
  const auto micalg_it = parameters.find("micalg");
  if (boundary_it == parameters.end() || protocol_it == parameters.end() ||
      micalg_it == parameters.end() || Lower(micalg_it->second) != "sha-256" ||
      boundary_it->second.empty() || boundary_it->second.size() > kMaxBoundary) {
    return false;
  }
  const std::string protocol = Lower(protocol_it->second);
  if (protocol != "application/x-pkcs7-signature" &&
      protocol != "application/pkcs7-signature") {
    return false;
  }

  const std::string delimiter = "--" + boundary_it->second;
  const std::string closing_delimiter = delimiter + "--";
  Line first_boundary;
  if (!FindBoundaryLine(message, &offset, delimiter, closing_delimiter,
                        &first_boundary) ||
      first_boundary.eol_len == 0) {
    return false;
  }

  const size_t content_start = offset;
  Line second_boundary;
  if (!FindBoundaryLine(message, &offset, delimiter, closing_delimiter,
                        &second_boundary)) {
    return false;
  }
  size_t content_end;
  if (!StripStructuralEol(message, content_start, second_boundary.start,
                          first_boundary.eol_len, &content_end) ||
      content_end - content_start > kMaxSmimeContent) {
    return false;
  }

  Headers signature_headers;
  if (second_boundary.eol_len == 0 ||
      !ParseHeaders(message, &offset, &signature_headers)) {
    return false;
  }
  const auto signature_type_it = signature_headers.find("content-type");
  const auto encoding_it =
      signature_headers.find("content-transfer-encoding");
  if (signature_type_it == signature_headers.end() ||
      encoding_it == signature_headers.end() ||
      Lower(Trim(encoding_it->second)) != "base64") {
    return false;
  }
  std::string signature_type;
  Parameters signature_parameters;
  if (!ParseContentType(signature_type_it->second, &signature_type,
                        &signature_parameters) ||
      (signature_type != "application/x-pkcs7-signature" &&
       signature_type != "application/pkcs7-signature")) {
    return false;
  }

  const size_t signature_start = offset;
  Line closing_boundary;
  if (!FindBoundaryLine(message, &offset, closing_delimiter, delimiter,
                        &closing_boundary)) {
    return false;
  }
  size_t signature_end;
  if (!StripStructuralEol(message, signature_start, closing_boundary.start,
                          second_boundary.eol_len, &signature_end) ||
      !IsWhitespaceOnly(message, offset)) {
    return false;
  }

  const std::string encoded_signature =
      message.substr(signature_start, signature_end - signature_start);
  if (!DecodeBase64(encoded_signature, &out->signature_der)) {
    return false;
  }
  out->content.assign(input.begin() + content_start,
                      input.begin() + content_end);
  return true;
}

bool CanonicalizeSmimeText(const std::vector<uint8_t> &input,
                           std::vector<uint8_t> *out) {
  out->clear();
  size_t start = 0;
  while (start < input.size()) {
    size_t lf = start;
    while (lf < input.size() && input[lf] != '\n') {
      lf++;
    }
    size_t end = lf;
    while (end > start && input[end - 1] == '\r') {
      end--;
    }
    const size_t line_len = end - start;
    const size_t eol_len = lf < input.size() ? 2 : 0;
    if (line_len + eol_len > kMaxSmimeContent - out->size()) {
      out->clear();
      return false;
    }
    out->insert(out->end(), input.begin() + start, input.begin() + end);
    if (eol_len != 0) {
      out->push_back('\r');
      out->push_back('\n');
      start = lf + 1;
    } else {
      break;
    }
  }
  return true;
}

OPENSSL_BEGIN_ALLOW_DEPRECATED
bool BuildSmimeSignedData(const std::vector<uint8_t> &content, X509 *cert,
                          EVP_PKEY *key,
                          std::vector<uint8_t> *signature_der) {
  signature_der->clear();
  if (cert == nullptr || key == nullptr ||
      !X509_check_private_key(cert, key)) {
    return false;
  }

  bssl::UniquePtr<PKCS7> p7(PKCS7_new());
  if (!p7 || !PKCS7_set_type(p7.get(), NID_pkcs7_signed) ||
      !PKCS7_content_new(p7.get(), NID_pkcs7_data) ||
      !PKCS7_set_detached(p7.get(), 1)) {
    return false;
  }
  bssl::UniquePtr<PKCS7_SIGNER_INFO> signer(PKCS7_SIGNER_INFO_new());
  if (!signer ||
      !PKCS7_SIGNER_INFO_set(signer.get(), cert, key, EVP_sha256())) {
    return false;
  }
  signer->auth_attr = sk_X509_ATTRIBUTE_new_null();
  if (signer->auth_attr == nullptr || !AddContentType(signer.get()) ||
      !AddSmimeCapabilities(signer.get()) ||
      !PKCS7_add_signer(p7.get(), signer.get())) {
    return false;
  }
  signer.release();
  if (!PKCS7_add_certificate(p7.get(), cert)) {
    return false;
  }

  BIO *p7_bio = PKCS7_dataInit(p7.get(), nullptr);
  const uint8_t *content_data =
      content.empty() ? reinterpret_cast<const uint8_t *>("") : content.data();
  if (p7_bio == nullptr ||
      !BIO_write_all(p7_bio, content_data, content.size())) {
    BIO_free_all(p7_bio);
    return false;
  }
  const bool finalized = PKCS7_dataFinal(p7.get(), p7_bio);
  BIO_free_all(p7_bio);
  if (!finalized) {
    return false;
  }

  bssl::UniquePtr<BIO> der_bio(BIO_new(BIO_s_mem()));
  const uint8_t *der;
  size_t der_len;
  if (!der_bio || !i2d_PKCS7_bio(der_bio.get(), p7.get()) ||
      !BIO_mem_contents(der_bio.get(), &der, &der_len) ||
      der_len > kMaxSignatureDer) {
    return false;
  }
  signature_der->assign(der, der + der_len);
  return true;
}
OPENSSL_END_ALLOW_DEPRECATED

bool WriteSmimeSignedMessage(const std::vector<uint8_t> &content,
                             const std::vector<uint8_t> &signature_der,
                             std::vector<uint8_t> *out) {
  out->clear();
  if (content.size() > kMaxSmimeContent ||
      signature_der.size() > kMaxSignatureDer) {
    return false;
  }
  std::string boundary;
  std::string signature_base64;
  if (!GenerateBoundary(content, &boundary) ||
      !EncodeBase64Lines(signature_der, &signature_base64)) {
    return false;
  }

  std::string message;
  message.reserve(content.size() + signature_base64.size() + 512);
  message += "MIME-Version: 1.0\n";
  message += "Content-Type: multipart/signed; ";
  message += "protocol=\"application/x-pkcs7-signature\"; ";
  message += "micalg=\"sha-256\"; boundary=\"" + boundary + "\"\n\n";
  message += "This is an S/MIME signed message\n\n";
  message += "--" + boundary + "\n";
  if (!content.empty()) {
    message.append(reinterpret_cast<const char *>(content.data()),
                   content.size());
  }
  message += "\n--" + boundary + "\n";
  message += "Content-Type: application/x-pkcs7-signature; ";
  message += "name=\"smime.p7s\"\n";
  message += "Content-Transfer-Encoding: base64\n";
  message += "Content-Disposition: attachment; filename=\"smime.p7s\"\n\n";
  message += signature_base64;
  message += "\n--" + boundary + "--\n\n";
  if (message.size() > kMaxSmimeInput) {
    return false;
  }
  out->assign(message.begin(), message.end());
  return true;
}

bool VerifySmimeSignedMessage(const ParsedSmimeSignedMessage &message,
                              STACK_OF(X509) *certs,
                              std::vector<uint8_t> *verified_content) {
  verified_content->clear();
  if (certs == nullptr || sk_X509_num(certs) == 0 ||
      message.signature_der.empty()) {
    return false;
  }

  const uint8_t *der = message.signature_der.data();
  bssl::UniquePtr<PKCS7> p7(
      d2i_PKCS7(nullptr, &der, message.signature_der.size()));
  OPENSSL_BEGIN_ALLOW_DEPRECATED
  const bool detached = p7 != nullptr && PKCS7_is_detached(p7.get());
  STACK_OF(PKCS7_SIGNER_INFO) *signers =
      p7 == nullptr ? nullptr : PKCS7_get_signer_info(p7.get());
  OPENSSL_END_ALLOW_DEPRECATED
  if (p7 == nullptr || der != message.signature_der.data() +
                                  message.signature_der.size() ||
      !PKCS7_type_is_signed(p7.get()) || !detached || signers == nullptr ||
      sk_PKCS7_SIGNER_INFO_num(signers) != 1) {
    return false;
  }
  PKCS7_SIGNER_INFO *signer = sk_PKCS7_SIGNER_INFO_value(signers, 0);
  if (signer == nullptr || signer->digest_alg == nullptr ||
      OBJ_obj2nid(signer->digest_alg->algorithm) != NID_sha256) {
    return false;
  }

  bssl::UniquePtr<X509_STORE> store(X509_STORE_new());
  const uint8_t *content_data =
      message.content.empty()
          ? reinterpret_cast<const uint8_t *>("")
          : message.content.data();
  bssl::UniquePtr<BIO> content(
      BIO_new_mem_buf(content_data, message.content.size()));
  bssl::UniquePtr<BIO> verified(BIO_new(BIO_s_mem()));
  if (store == nullptr || content == nullptr || verified == nullptr) {
    return false;
  }

  OPENSSL_BEGIN_ALLOW_DEPRECATED
  const int verified_ok =
      PKCS7_verify(p7.get(), certs, store.get(), content.get(), verified.get(),
                   PKCS7_NOINTERN | PKCS7_NOVERIFY);
  OPENSSL_END_ALLOW_DEPRECATED
  const uint8_t *verified_data;
  size_t verified_len;
  if (!verified_ok ||
      !BIO_mem_contents(verified.get(), &verified_data, &verified_len)) {
    return false;
  }
  if (verified_len != 0) {
    verified_content->assign(verified_data, verified_data + verified_len);
  }
  return true;
}
