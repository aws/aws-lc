// Copyright (c) The slhdsa-c project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Tweakable hash functions and PRFs for SLH-DSA using SHAKE (FIPS 205,
// Section 11.1, page 44). Every function is a single SHAKE256 invocation:
//
//   H_msg(R, PK.seed, PK.root, M) = SHAKE256(R || PK.seed || PK.root || M, 8m)
//   PRF(PK.seed, SK.seed, ADRS)   = SHAKE256(PK.seed || ADRS || SK.seed, 8n)
//   PRF_msg(SK.prf, opt_rand, M)  = SHAKE256(SK.prf || opt_rand || M, 8n)
//   F(PK.seed, ADRS, M1)          = SHAKE256(PK.seed || ADRS || M1, 8n)
//   H(PK.seed, ADRS, M2)          = SHAKE256(PK.seed || ADRS || M2, 8n)
//   T_l(PK.seed, ADRS, M_l)       = SHAKE256(PK.seed || ADRS || M_l, 8n)
//
// SLH-DSA makes millions of these calls per signature, almost all of them F,
// H and PRF. Rather than the SHAKE_* API, which updates the service indicator
// and resets a full context per call, they use the Keccak primitives in
// sha/internal.h directly:
//
// * The inputs of F, H and PRF are PK.seed, ADRS and one or two n-byte
//   values. These fit in one block and are multiples of 8 bytes, so they are
//   XORed into the state a 64-bit lane at a time and cost exactly one
//   permutation, or one 4-way permutation for four of them.
// * T_l, PRF_msg and H_msg use a minimal incremental sponge.
//
// All of them use the scratch space in |state|, which may then hold secret
// data. Callers cleanse it with the rest of |state| at the end of each
// operation.

#include "./internal.h"

#define SLHDSA_SHAKE256_PAD 0x1f
#define SLHDSA_KECCAK_LANES (KECCAK1600_ROWS * KECCAK1600_ROWS)

typedef uint64_t slh_dsa_keccak_row[KECCAK1600_ROWS];
typedef slh_dsa_keccak_row slh_dsa_keccak_state[KECCAK1600_ROWS];

// slh_dsa_keccak and slh_dsa_keccak_x4 view the flat states in |state| as the
// types the Keccak functions take.
static slh_dsa_keccak_row *slh_dsa_keccak(SLHDSA_STATE *state) {
  return (slh_dsa_keccak_row *)state->keccak;
}

static slh_dsa_keccak_state *slh_dsa_keccak_x4(SLHDSA_STATE *state) {
  return (slh_dsa_keccak_state *)state->keccak_x4;
}

static void slh_dsa_shake256_begin(SLHDSA_STATE *state) {
  OPENSSL_memset(state->keccak, 0, sizeof(state->keccak));
  state->block_len = 0;
}

static void slh_dsa_shake256_absorb(SLHDSA_STATE *state, const uint8_t *in,
                                    size_t in_len) {
  // |in| may be NULL if |in_len| is zero, for an empty prefix or message.
  if (in_len == 0) {
    return;
  }
  const size_t rate = SHAKE256_BLOCKSIZE;
  if (state->block_len != 0) {
    size_t todo = rate - state->block_len;
    if (todo > in_len) {
      todo = in_len;
    }
    OPENSSL_memcpy(state->block + state->block_len, in, todo);
    state->block_len += todo;
    in += todo;
    in_len -= todo;
    if (state->block_len < rate) {
      return;
    }
    Keccak1600_Absorb(slh_dsa_keccak(state), state->block, rate, rate);
    state->block_len = 0;
  }
  // Absorb whole blocks directly from |in| and buffer the rest.
  const size_t rest =
      Keccak1600_Absorb(slh_dsa_keccak(state), in, in_len, rate);
  OPENSSL_memcpy(state->block, in + in_len - rest, rest);
  state->block_len = rest;
}

// slh_dsa_shake256_end pads and absorbs the final block, then writes
// |out_len| <= SHAKE256_BLOCKSIZE bytes of output.
static void slh_dsa_shake256_end(SLHDSA_STATE *state, uint8_t *out,
                                 size_t out_len) {
  const size_t rate = SHAKE256_BLOCKSIZE;
  assert(out_len <= rate);
  OPENSSL_memset(state->block + state->block_len, 0, rate - state->block_len);
  state->block[state->block_len] ^= SLHDSA_SHAKE256_PAD;
  state->block[rate - 1] ^= 0x80;
  Keccak1600_Absorb(slh_dsa_keccak(state), state->block, rate, rate);
  // |padded| is zero because the final block was permuted by the absorb.
  Keccak1600_Squeeze(slh_dsa_keccak(state), out, out_len, rate,
                     /*padded=*/0);
}

// slh_dsa_lanes_xor XORs the |len|-byte |in|, a multiple of 8 bytes, into
// |lanes| starting at lane |*pos|, and advances |*pos|.
static void slh_dsa_lanes_xor(uint64_t *lanes, size_t *pos, const uint8_t *in,
                              size_t len) {
  assert(len % 8 == 0);
  for (size_t i = 0; i < len; i += 8) {
    const uint64_t lane = CRYPTO_load_u64_le(in + i);
    lanes[*pos] ^= lane;
    (*pos)++;
  }
}

// slh_dsa_lanes_absorb XORs PK.seed || ADRS || |m1| || |m2| into the zeroed
// state |lanes| and pads it as a single SHAKE256 block. |m2| may be NULL.
static void slh_dsa_lanes_absorb(const SLHDSA_STATE *state, uint64_t *lanes,
                                 const uint8_t adrs[SLHDSA_ADRS_BYTES],
                                 const uint8_t *m1, const uint8_t *m2) {
  const size_t n = state->params->n;
  size_t pos = 0;
  slh_dsa_lanes_xor(lanes, &pos, state->pk_seed, n);
  slh_dsa_lanes_xor(lanes, &pos, adrs, SLHDSA_ADRS_BYTES);
  slh_dsa_lanes_xor(lanes, &pos, m1, n);
  if (m2 != NULL) {
    slh_dsa_lanes_xor(lanes, &pos, m2, n);
  }
  // The input is at most 3n + 32 = 128 bytes, so the padding bytes fall in
  // the same block.
  assert(pos < SHAKE256_BLOCKSIZE / 8);
  lanes[pos] ^= SLHDSA_SHAKE256_PAD;
  lanes[SHAKE256_BLOCKSIZE / 8 - 1] ^= UINT64_C(0x80) << 56;
}

static void slh_dsa_lanes_extract(const uint64_t *lanes, uint8_t *out,
                                  size_t n) {
  for (size_t i = 0; i < n / 8; i++) {
    CRYPTO_store_u64_le(out + 8 * i, lanes[i]);
  }
}

// slh_dsa_thash computes SHAKE256(PK.seed || ADRS || |m1| || |m2|, 8n), where
// |m2| may be NULL. |out| may alias |m1| or |m2|.
static void slh_dsa_thash(SLHDSA_STATE *state, uint8_t *out,
                          const uint8_t adrs[SLHDSA_ADRS_BYTES],
                          const uint8_t *m1, const uint8_t *m2) {
  OPENSSL_memset(state->keccak, 0, sizeof(state->keccak));
  slh_dsa_lanes_absorb(state, state->keccak, adrs, m1, m2);
  KeccakF1600(slh_dsa_keccak(state));
  slh_dsa_lanes_extract(state->keccak, out, state->params->n);
}

void slh_dsa_f(SLHDSA_STATE *state, uint8_t *out,
               const uint8_t adrs[SLHDSA_ADRS_BYTES], const uint8_t *in) {
  slh_dsa_thash(state, out, adrs, in, NULL);
}

void slh_dsa_h(SLHDSA_STATE *state, uint8_t *out,
               const uint8_t adrs[SLHDSA_ADRS_BYTES], const uint8_t *left,
               const uint8_t *right) {
  slh_dsa_thash(state, out, adrs, left, right);
}

void slh_dsa_prf(SLHDSA_STATE *state, uint8_t *out,
                 const uint8_t adrs[SLHDSA_ADRS_BYTES]) {
  slh_dsa_thash(state, out, adrs, state->sk_seed, NULL);
}

// slh_dsa_thash_x4 computes SHAKE256(PK.seed || ADRS_i || in_i, 8n) for four
// n-byte inputs with one 4-way Keccak permutation. |out[i]| may alias any
// |in[j]|.
static void slh_dsa_thash_x4(SLHDSA_STATE *state, uint8_t *const out[4],
                             uint8_t adrs[4][SLHDSA_ADRS_BYTES],
                             const uint8_t *const in[4]) {
  OPENSSL_memset(state->keccak_x4, 0, sizeof(state->keccak_x4));
  for (size_t i = 0; i < 4; i++) {
    slh_dsa_lanes_absorb(state, &state->keccak_x4[i * SLHDSA_KECCAK_LANES],
                         adrs[i], in[i], NULL);
  }
  Keccak1600_x4(slh_dsa_keccak_x4(state));
  for (size_t i = 0; i < 4; i++) {
    slh_dsa_lanes_extract(&state->keccak_x4[i * SLHDSA_KECCAK_LANES], out[i],
                          state->params->n);
  }
}

void slh_dsa_f_x4(SLHDSA_STATE *state, uint8_t *const out[4],
                  uint8_t adrs[4][SLHDSA_ADRS_BYTES],
                  const uint8_t *const in[4]) {
  slh_dsa_thash_x4(state, out, adrs, in);
}

void slh_dsa_prf_x4(SLHDSA_STATE *state, uint8_t *const out[4],
                    uint8_t adrs[4][SLHDSA_ADRS_BYTES]) {
  const uint8_t *const sk_seed[4] = {state->sk_seed, state->sk_seed,
                                     state->sk_seed, state->sk_seed};
  slh_dsa_thash_x4(state, out, adrs, sk_seed);
}

void slh_dsa_t(SLHDSA_STATE *state, uint8_t *out,
               const uint8_t adrs[SLHDSA_ADRS_BYTES], const uint8_t *in,
               size_t in_len) {
  slh_dsa_shake256_begin(state);
  slh_dsa_shake256_absorb(state, state->pk_seed, state->params->n);
  slh_dsa_shake256_absorb(state, adrs, SLHDSA_ADRS_BYTES);
  slh_dsa_shake256_absorb(state, in, in_len);
  slh_dsa_shake256_end(state, out, state->params->n);
}

void slh_dsa_prf_msg(SLHDSA_STATE *state, uint8_t *out, const uint8_t *opt_rand,
                     const uint8_t *pre, size_t pre_len, const uint8_t *msg,
                     size_t msg_len) {
  const size_t n = state->params->n;
  slh_dsa_shake256_begin(state);
  slh_dsa_shake256_absorb(state, state->sk_prf, n);
  slh_dsa_shake256_absorb(state, opt_rand, n);
  slh_dsa_shake256_absorb(state, pre, pre_len);
  slh_dsa_shake256_absorb(state, msg, msg_len);
  slh_dsa_shake256_end(state, out, n);
}

void slh_dsa_h_msg(SLHDSA_STATE *state, uint8_t *out, const uint8_t *r,
                   const uint8_t *pre, size_t pre_len, const uint8_t *msg,
                   size_t msg_len) {
  const size_t n = state->params->n;
  slh_dsa_shake256_begin(state);
  slh_dsa_shake256_absorb(state, r, n);
  slh_dsa_shake256_absorb(state, state->pk_seed, n);
  slh_dsa_shake256_absorb(state, state->pk_root, n);
  slh_dsa_shake256_absorb(state, pre, pre_len);
  slh_dsa_shake256_absorb(state, msg, msg_len);
  slh_dsa_shake256_end(state, out, state->params->m);
}
