// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <openssl/core.h>
#include <openssl/core_dispatch.h>

#include "boundary/names.h"
#include "frontend/operations/ciphers/ciphers.h"
#include "frontend/operations/digests/digests.h"
#include "frontend/operations/mlkem.h"
#include "frontend/operations/rsa.h"
#include "frontend/provider.h"

// A macro for defining algorithm rows for the OpenSSL provider dispatch table.
//
// |names| is the row's AWSLC_PROV_NAMES_* string from boundary/names.h.
//
// |property_definition| is the row's property string.
//
// |algorithm| is the symbol-name stem for each specific algorithm's macro
// defined symbols and should be given in lower_snake_case.
//
// |description| is a simple string description for the algorithm.
#define AWSLC_PROV_ALG(names, property_definition, algorithm, description) \
  {names, property_definition, awslc_prov_##algorithm##_functions, description},

// |fips_property_definition| is given to every algorithm AWS-LC can approve;
// a row AWS-LC can never approve uses AWSLC_PROV_PROPERTIES directly.
#define AWSLC_PROV_DIGESTS(fips_property_definition)                           \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_224, fips_property_definition,          \
                 sha224, "AWS-LC SHA2-224 implementation")                     \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_256, fips_property_definition,          \
                 sha256, "AWS-LC SHA2-256 implementation")                     \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_384, fips_property_definition,          \
                 sha384, "AWS-LC SHA2-384 implementation")                     \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_512, fips_property_definition,          \
                 sha512, "AWS-LC SHA2-512 implementation")                     \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_512_224, fips_property_definition,      \
                 sha512_224, "AWS-LC SHA2-512/224 implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_SHA2_512_256, fips_property_definition,      \
                 sha512_256, "AWS-LC SHA2-512/256 implementation")

static const OSSL_ALGORITHM awslc_prov_digests_fips[] = {
    AWSLC_PROV_DIGESTS(AWSLC_PROV_FIPS_PROPERTIES)
    {NULL, NULL, NULL, NULL}};
static const OSSL_ALGORITHM awslc_prov_digests[] = {
    AWSLC_PROV_DIGESTS(AWSLC_PROV_PROPERTIES)
    {NULL, NULL, NULL, NULL}};

#define AWSLC_PROV_CIPHERS(fips_property_definition)                           \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_256_ECB, fips_property_definition,       \
                 aes_256_ecb, "AWS-LC AES-256-ECB implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_192_ECB, fips_property_definition,       \
                 aes_192_ecb, "AWS-LC AES-192-ECB implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_128_ECB, fips_property_definition,       \
                 aes_128_ecb, "AWS-LC AES-128-ECB implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_256_CBC, fips_property_definition,       \
                 aes_256_cbc, "AWS-LC AES-256-CBC implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_192_CBC, fips_property_definition,       \
                 aes_192_cbc, "AWS-LC AES-192-CBC implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_128_CBC, fips_property_definition,       \
                 aes_128_cbc, "AWS-LC AES-128-CBC implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_256_CTR, fips_property_definition,       \
                 aes_256_ctr, "AWS-LC AES-256-CTR implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_192_CTR, fips_property_definition,       \
                 aes_192_ctr, "AWS-LC AES-192-CTR implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_AES_128_CTR, fips_property_definition,       \
                 aes_128_ctr, "AWS-LC AES-128-CTR implementation")

static const OSSL_ALGORITHM awslc_prov_ciphers_fips[] = {
    AWSLC_PROV_CIPHERS(AWSLC_PROV_FIPS_PROPERTIES)
    {NULL, NULL, NULL, NULL}};
static const OSSL_ALGORITHM awslc_prov_ciphers[] = {
    AWSLC_PROV_CIPHERS(AWSLC_PROV_PROPERTIES)
    {NULL, NULL, NULL, NULL}};

#define AWSLC_PROV_KEYMGMT(fips_property_definition)                           \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_RSA, fips_property_definition,               \
                 rsa_keymgmt, "AWS-LC RSA implementation")                     \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_RSA_PSS, fips_property_definition,           \
                 rsa_pss_keymgmt, "AWS-LC RSA-PSS implementation")             \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_512, fips_property_definition,        \
                 mlkem_512_keymgmt, "AWS-LC ML-KEM-512 implementation")        \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_768, fips_property_definition,        \
                 mlkem_768_keymgmt, "AWS-LC ML-KEM-768 implementation")        \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_1024, fips_property_definition,       \
                 mlkem_1024_keymgmt, "AWS-LC ML-KEM-1024 implementation")

static const OSSL_ALGORITHM awslc_prov_keymgmt_fips[] = {
    AWSLC_PROV_KEYMGMT(AWSLC_PROV_FIPS_PROPERTIES)
    {NULL, NULL, NULL, NULL}};
static const OSSL_ALGORITHM awslc_prov_keymgmt[] = {
    AWSLC_PROV_KEYMGMT(AWSLC_PROV_PROPERTIES)
    {NULL, NULL, NULL, NULL}};

// The signature rows, expanded the same way.
#define AWSLC_PROV_SIGNATURES(fips_property_definition)                        \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_RSA, fips_property_definition,               \
                 rsa_signature, "AWS-LC RSA implementation")

static const OSSL_ALGORITHM awslc_prov_signatures_fips[] = {
    AWSLC_PROV_SIGNATURES(AWSLC_PROV_FIPS_PROPERTIES)
    {NULL, NULL, NULL, NULL}};
static const OSSL_ALGORITHM awslc_prov_signatures[] = {
    AWSLC_PROV_SIGNATURES(AWSLC_PROV_PROPERTIES)
    {NULL, NULL, NULL, NULL}};

#define AWSLC_PROV_KEMS(fips_property_definition)                              \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_512, fips_property_definition,        \
                 mlkem_kem, "AWS-LC ML-KEM-512 implementation")                \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_768, fips_property_definition,        \
                 mlkem_kem, "AWS-LC ML-KEM-768 implementation")                \
  AWSLC_PROV_ALG(AWSLC_PROV_NAMES_ML_KEM_1024, fips_property_definition,       \
                 mlkem_kem, "AWS-LC ML-KEM-1024 implementation")

static const OSSL_ALGORITHM awslc_prov_kems_fips[] = {
    AWSLC_PROV_KEMS(AWSLC_PROV_FIPS_PROPERTIES)
    {NULL, NULL, NULL, NULL}};
static const OSSL_ALGORITHM awslc_prov_kems[] = {
    AWSLC_PROV_KEMS(AWSLC_PROV_PROPERTIES)
    {NULL, NULL, NULL, NULL}};

const OSSL_ALGORITHM *awslc_prov_query_operation(void *provctx,
                                                 int operation_id,
                                                 int *no_store) {
  // FIPS mode is fixed for the process, so the core may cache either table.
  if (no_store != NULL) {
    *no_store = 0;
  }

  switch (operation_id) {
    case OSSL_OP_DIGEST:
      return awslc_prov_ctx_is_fips(provctx) ? awslc_prov_digests_fips
                                             : awslc_prov_digests;
    case OSSL_OP_CIPHER:
      return awslc_prov_ctx_is_fips(provctx) ? awslc_prov_ciphers_fips
                                             : awslc_prov_ciphers;
    case OSSL_OP_KEYMGMT:
      return awslc_prov_ctx_is_fips(provctx) ? awslc_prov_keymgmt_fips
                                             : awslc_prov_keymgmt;
    case OSSL_OP_SIGNATURE:
      return awslc_prov_ctx_is_fips(provctx) ? awslc_prov_signatures_fips
                                             : awslc_prov_signatures;
    case OSSL_OP_KEM:
      return awslc_prov_ctx_is_fips(provctx) ? awslc_prov_kems_fips
                                             : awslc_prov_kems;
    default:
      // Returning NULL is what lets the fetch fall through to another provider
      // rather than fail, so every class we do not serve must land here.
      return NULL;
  }
}
