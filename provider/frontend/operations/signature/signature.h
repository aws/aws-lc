// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_PROVIDER_FRONTEND_OPERATIONS_SIGNATURE_SIGNATURE_H
#define AWSLC_PROVIDER_FRONTEND_OPERATIONS_SIGNATURE_SIGNATURE_H

// The frontend contract for the signature operation: the FIPS verdict cell a
// family's context holds.
//
// libcrypto runs EVP_DigestSignFinal and EVP_DigestVerifyFinal on a duplicate
// it then frees, unless EVP_MD_CTX_FLAG_FINALISE is set. The caller's context
// reports that final's verdict only because dupctx shares the cell.

#if defined(__cplusplus)
extern "C" {
#endif

typedef struct awslc_prov_signature_verdict_st AWSLC_PROV_SIGNATURE_VERDICT;

// Init takes a new cell seeded with awslc_prov_ctx_is_fips. A successful
// parameter change unshares with one seeded from the current verdict, so only
// init re-approves. Call within a bracket, which translates allocation failure.
AWSLC_PROV_SIGNATURE_VERDICT *awslc_prov_signature_verdict_new(int approved);

// These accept the NULL |verdict| of a context before its first init, which
// reads as unapproved.
void awslc_prov_signature_verdict_up_ref(AWSLC_PROV_SIGNATURE_VERDICT *verdict);
void awslc_prov_signature_verdict_free(AWSLC_PROV_SIGNATURE_VERDICT *verdict);
int awslc_prov_signature_verdict_approved(
    const AWSLC_PROV_SIGNATURE_VERDICT *verdict);

// Clears |verdict| unless |approved|, a finishing call's own flag from
// AWSLC_PROV_CALL_END_*.
void awslc_prov_signature_verdict_record(AWSLC_PROV_SIGNATURE_VERDICT *verdict,
                                         int approved);

#if defined(__cplusplus)
}  // extern "C"
#endif

#endif  // AWSLC_PROVIDER_FRONTEND_OPERATIONS_SIGNATURE_SIGNATURE_H
