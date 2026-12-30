// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "smime_util.h"

#include <cctype>
#include <map>
#include <string>
#include <vector>

#include <openssl/base64.h>
#include <openssl/bio.h>
#include <openssl/obj.h>
#include <openssl/pkcs7.h>
#include <openssl/x509.h>

namespace {

constexpr size_t kMaxSmimeInput = 20 * 1024 * 1024;
constexpr size_t kMaxSmimeContent = 16 * 1024 * 1024;
constexpr size_t kMaxSignatureDer = 1024 * 1024;
constexpr size_t kMaxHeaderLine = 4096;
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
  while (NextLine(input, offset, &line)) {
    if (line.text.size() > kMaxHeaderLine ||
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
    if (!ValidHeaderName(current_name)) {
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
                      const std::string &delimiter, Line *out) {
  while (NextLine(input, offset, out)) {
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
  if (boundary_it == parameters.end() || protocol_it == parameters.end() ||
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
  if (!FindBoundaryLine(message, &offset, delimiter, &first_boundary) ||
      first_boundary.eol_len == 0) {
    return false;
  }

  const size_t content_start = offset;
  Line second_boundary;
  if (!FindBoundaryLine(message, &offset, delimiter, &second_boundary)) {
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
  if (!FindBoundaryLine(message, &offset, closing_delimiter,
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
