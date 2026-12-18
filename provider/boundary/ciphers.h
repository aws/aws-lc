// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_BOUNDARY_CIPHERS_H
#define AWSLC_PROVIDER_BOUNDARY_CIPHERS_H

// The cipher entry points the back side implements once, over any AWS-LC
// EVP_CIPHER without EVP_CIPH_FLAG_CUSTOM_CIPHER. A family supplies only the
// EVP_CIPHER, through a getter AWSLC_PROV_DECLARE_CIPHER_BACKEND declares.
//
// |cipher| is an AWS-LC const EVP_CIPHER *, and a context is the back side's
// own state around an AWS-LC EVP_CIPHER_CTX.
//
// The output functions take the caller's capacity and fail before running
// AWS-LC when it is short, with |*out_len| set to the bytes required. Any other
// failure leaves |*out_len| no larger than |out_size|, covering anything
// written.

#include <stddef.h>

#if defined(__cplusplus)
extern "C" {
#endif

#define AWSLC_PROV_DECLARE_CIPHER_BACKEND(algorithm) \
  const void *awslc_prov_be_##algorithm##_evp_cipher(void)

size_t awslc_prov_be_cipher_key_length(const void *cipher);
// Zero for a cipher that takes no IV.
size_t awslc_prov_be_cipher_iv_length(const void *cipher);
size_t awslc_prov_be_cipher_block_size(const void *cipher);

// A new context over |cipher|, with no key, encrypting, and padding on.
void *awslc_prov_be_cipher_new(const void *cipher);
void awslc_prov_be_cipher_free(void *ctx);
void *awslc_prov_be_cipher_dup(const void *ctx);

// Starts an operation in the direction |encrypt| gives. A NULL |key| keeps
// the previous key and a NULL |iv| the previous IV.
// A non-NULL one must be exactly the cipher's length; a cipher without an IV
// ignores |iv|.
int awslc_prov_be_cipher_init(void *ctx, const unsigned char *key,
                              size_t key_len, const unsigned char *iv,
                              size_t iv_len, int encrypt);

int awslc_prov_be_cipher_encrypting(const void *ctx);
int awslc_prov_be_cipher_set_padding(void *ctx, int padding);
int awslc_prov_be_cipher_padding(const void *ctx);

// The IV the last init set or, when |updated|, the cipher's current chaining
// value. awslc_prov_be_cipher_iv_length bytes that live as long as |ctx|.
const unsigned char *awslc_prov_be_cipher_iv(const void *ctx, int updated);

// How far into the current keystream block a stream mode has advanced.
unsigned awslc_prov_be_cipher_num(const void *ctx);

// Streaming, with AWS-LC's buffering and padding. Update requires room for
// exactly what it writes: every whole block buffered and given, less the final
// block unpadding decryption withholds until the next update or final.
int awslc_prov_be_cipher_update(void *ctx, unsigned char *out, size_t *out_len,
                                size_t out_size, const unsigned char *in,
                                size_t in_len);
// Final requires room for the most it can write: a block encrypting with
// padding, one byte less decrypting with padding, and without padding only the
// block a decryption withheld before padding was turned off.
int awslc_prov_be_cipher_final(void *ctx, unsigned char *out, size_t *out_len,
                               size_t out_size);

// One raw pass over |in| with neither buffering nor padding: EVP_Cipher. A
// block cipher requires whole blocks. Needs room for |in_len|.
int awslc_prov_be_cipher_cipher(void *ctx, unsigned char *out, size_t *out_len,
                                size_t out_size, const unsigned char *in,
                                size_t in_len);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_BOUNDARY_CIPHERS_H
