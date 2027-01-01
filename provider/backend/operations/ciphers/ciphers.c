// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// Back side: every non-custom AWS-LC EVP_CIPHER through one EVP_CIPHER_CTX.

#include <openssl/cipher.h>
#include <openssl/mem.h>

#include <stdint.h>
#include <string.h>

#include "boundary/ciphers.h"

// The most passed to one EVP_CipherUpdate, whose lengths are int. Every block
// size divides it.
#define AWSLC_PROV_CIPHER_MAX_UPDATE ((size_t)1 << 30)

typedef struct {
  EVP_CIPHER_CTX evp;
  // AWS-LC keeps no original IV for CTR or OFB, which OpenSSL reports.
  uint8_t oiv[EVP_MAX_IV_LENGTH];
} AWSLC_PROV_CIPHER_STATE;

size_t awslc_prov_be_cipher_key_length(const void *cipher) {
  return cipher == NULL ? 0 : EVP_CIPHER_key_length((const EVP_CIPHER *)cipher);
}

size_t awslc_prov_be_cipher_iv_length(const void *cipher) {
  return cipher == NULL ? 0 : EVP_CIPHER_iv_length((const EVP_CIPHER *)cipher);
}

size_t awslc_prov_be_cipher_block_size(const void *cipher) {
  return cipher == NULL ? 0 : EVP_CIPHER_block_size((const EVP_CIPHER *)cipher);
}

void *awslc_prov_be_cipher_new(const void *cipher) {
  AWSLC_PROV_CIPHER_STATE *state = NULL;

  if (cipher == NULL || (EVP_CIPHER_flags((const EVP_CIPHER *)cipher) &
                         EVP_CIPH_FLAG_CUSTOM_CIPHER) != 0) {
    return NULL;
  }
  state = OPENSSL_zalloc(sizeof(*state));
  if (state == NULL) {
    return NULL;
  }
  EVP_CIPHER_CTX_init(&state->evp);
  if (!EVP_CipherInit_ex(&state->evp, (const EVP_CIPHER *)cipher, NULL, NULL,
                         NULL, 1)) {
    awslc_prov_be_cipher_free(state);
    return NULL;
  }
  return state;
}

void awslc_prov_be_cipher_free(void *ctx) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;

  if (state == NULL) {
    return;
  }
  EVP_CIPHER_CTX_cleanup(&state->evp);
  OPENSSL_free(state);
}

void *awslc_prov_be_cipher_dup(const void *ctx) {
  const AWSLC_PROV_CIPHER_STATE *state = (const AWSLC_PROV_CIPHER_STATE *)ctx;
  AWSLC_PROV_CIPHER_STATE *copy = NULL;

  if (state == NULL) {
    return NULL;
  }
  copy = OPENSSL_zalloc(sizeof(*copy));
  if (copy == NULL) {
    return NULL;
  }
  EVP_CIPHER_CTX_init(&copy->evp);
  if (!EVP_CIPHER_CTX_copy(&copy->evp, &state->evp)) {
    awslc_prov_be_cipher_free(copy);
    return NULL;
  }
  memcpy(copy->oiv, state->oiv, sizeof(copy->oiv));
  return copy;
}

int awslc_prov_be_cipher_init(void *ctx, const unsigned char *key,
                              size_t key_len, const unsigned char *iv,
                              size_t iv_len, int encrypt) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;
  size_t cipher_iv_len = 0;

  if (state == NULL) {
    return 0;
  }
  cipher_iv_len = EVP_CIPHER_CTX_iv_length(&state->evp);
  if (key != NULL && key_len != EVP_CIPHER_CTX_key_length(&state->evp)) {
    return 0;
  }
  if (cipher_iv_len == 0) {
    iv = NULL;
  } else if (iv != NULL && iv_len != cipher_iv_len) {
    return 0;
  }
  if (!EVP_CipherInit_ex(&state->evp, NULL, NULL, key, iv, encrypt)) {
    return 0;
  }
  if (iv != NULL) {
    memcpy(state->oiv, iv, cipher_iv_len);
  }
  return 1;
}

int awslc_prov_be_cipher_set_padding(void *ctx, int padding) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;

  return state != NULL && EVP_CIPHER_CTX_set_padding(&state->evp, padding);
}

int awslc_prov_be_cipher_encrypting(const void *ctx) {
  const AWSLC_PROV_CIPHER_STATE *state = (const AWSLC_PROV_CIPHER_STATE *)ctx;

  return state != NULL && EVP_CIPHER_CTX_encrypting(&state->evp);
}

int awslc_prov_be_cipher_padding(const void *ctx) {
  const AWSLC_PROV_CIPHER_STATE *state = (const AWSLC_PROV_CIPHER_STATE *)ctx;

  return state != NULL && (state->evp.flags & EVP_CIPH_NO_PADDING) == 0;
}

// |updated| is the chaining value for the next block. A padded decryption
// that ends on a block boundary has already decrypted its last block into
// |final|, so until final this is one block ahead of OpenSSL's default,
// which holds that block back as ciphertext.
const unsigned char *awslc_prov_be_cipher_iv(const void *ctx, int updated) {
  const AWSLC_PROV_CIPHER_STATE *state = (const AWSLC_PROV_CIPHER_STATE *)ctx;

  if (state == NULL) {
    return NULL;
  }
  return updated ? state->evp.iv : state->oiv;
}

unsigned awslc_prov_be_cipher_num(const void *ctx) {
  const AWSLC_PROV_CIPHER_STATE *state = (const AWSLC_PROV_CIPHER_STATE *)ctx;

  return state == NULL ? 0 : state->evp.num;
}

// What an update writes for |in_len| more input: every whole block buffered
// and given, plus the block a decryption withheld last time. Unpadding
// decryption withholds a new one when the input ends on a block boundary.
static int awslc_prov_cipher_update_size(const AWSLC_PROV_CIPHER_STATE *state,
                                         size_t in_len, size_t *out_len) {
  const EVP_CIPHER_CTX *evp = &state->evp;
  const size_t block = EVP_CIPHER_CTX_block_size(evp);
  const int unpadding = !EVP_CIPHER_CTX_encrypting(evp) &&
                        (evp->flags & EVP_CIPH_NO_PADDING) == 0;
  size_t held = 0;
  size_t total = 0;

  if (block == 0) {
    return 0;
  }
  // Block size 1 is a stream mode (CTR), which writes exactly what it is given.
  if (block == 1 || in_len == 0) {
    *out_len = in_len;
    return 1;
  }
  // Input AWS-LC still holds: a buffered partial block, plus the block
  // decryption withheld last update.
  held = (size_t)evp->buf_len;
  if (!EVP_CIPHER_CTX_encrypting(evp) && evp->final_used) {
    held += block;
  }
  if (in_len > SIZE_MAX - held) {
    return 0;
  }
  total = held + in_len;
  *out_len = total - total % block;
  // Ending on a block boundary, unpadding withholds the last block for final.
  if (unpadding && total % block == 0) {
    *out_len -= block;
  }
  return 1;
}

// libcrypto commits a padding switch before asking and replays it on every
// init, so turning padding off mid-decryption must succeed. AWS-LC then never
// emits the block a padded update left in |final|, so it is written here.
static size_t awslc_prov_cipher_release_held(AWSLC_PROV_CIPHER_STATE *state,
                                             unsigned char *out) {
  EVP_CIPHER_CTX *evp = &state->evp;
  const size_t block = EVP_CIPHER_CTX_block_size(evp);

  if (EVP_CIPHER_CTX_encrypting(evp) ||
      (evp->flags & EVP_CIPH_NO_PADDING) == 0 || !evp->final_used) {
    return 0;
  }
  memcpy(out, evp->final, block);
  evp->final_used = 0;
  return block;
}

int awslc_prov_be_cipher_update(void *ctx, unsigned char *out, size_t *out_len,
                                size_t out_size, const unsigned char *in,
                                size_t in_len) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;
  size_t required = 0;
  size_t written = 0;

  if (state == NULL || out_len == NULL || (in == NULL && in_len != 0) ||
      !awslc_prov_cipher_update_size(state, in_len, &required)) {
    return 0;
  }
  *out_len = required;
  if (out_size < required || (out == NULL && required != 0)) {
    return 0;
  }
  if (in_len > 0 && out != in) {
    written = awslc_prov_cipher_release_held(state, out);
  }
  while (in_len > 0) {
    const size_t chunk = in_len < AWSLC_PROV_CIPHER_MAX_UPDATE
                             ? in_len
                             : AWSLC_PROV_CIPHER_MAX_UPDATE;
    int len = 0;

    if (!EVP_CipherUpdate(&state->evp, out + written, &len, in, (int)chunk)) {
      return 0;
    }
    written += (size_t)len;
    in += chunk;
    in_len -= chunk;
  }
  *out_len = written;
  return 1;
}

int awslc_prov_be_cipher_final(void *ctx, unsigned char *out, size_t *out_len,
                               size_t out_size) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;
  size_t block = 0;
  size_t released = 0;
  int len = 0;

  if (state == NULL || out_len == NULL) {
    return 0;
  }
  block = EVP_CIPHER_CTX_block_size(&state->evp);
  // The most final writes: a padding block encrypting, at most one byte short
  // of a block unpadding, where only the padding says how much, and without
  // padding any block a padded decryption withheld.
  *out_len = 0;
  if (block > 1 && awslc_prov_be_cipher_padding(state)) {
    *out_len = EVP_CIPHER_CTX_encrypting(&state->evp) ? block : block - 1;
  } else if (!EVP_CIPHER_CTX_encrypting(&state->evp) && state->evp.final_used) {
    *out_len = block;
  }
  if (out_size < *out_len || (out == NULL && *out_len != 0)) {
    return 0;
  }
  released = awslc_prov_cipher_release_held(state, out);
  if (!EVP_CipherFinal_ex(&state->evp, out + released, &len)) {
    return 0;
  }
  *out_len = released + (size_t)len;
  return 1;
}

int awslc_prov_be_cipher_cipher(void *ctx, unsigned char *out, size_t *out_len,
                                size_t out_size, const unsigned char *in,
                                size_t in_len) {
  AWSLC_PROV_CIPHER_STATE *state = (AWSLC_PROV_CIPHER_STATE *)ctx;
  size_t block = 0;

  if (state == NULL || out_len == NULL || (in == NULL && in_len != 0)) {
    return 0;
  }
  block = EVP_CIPHER_CTX_block_size(&state->evp);
  if (block == 0) {
    return 0;
  }
  *out_len = 0;
  if (block > 1 && in_len % block != 0) {
    return 0;
  }
  *out_len = in_len;
  if (out_size < in_len || (out == NULL && in_len != 0)) {
    return 0;
  }
  return EVP_Cipher(&state->evp, out, in, in_len) != 0;
}
