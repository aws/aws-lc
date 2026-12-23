// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <stdatomic.h>

#include "boundary.h"
#include "frontend/operations/signature/signature.h"

// Contexts sharing a cell may run on different threads.
struct awslc_prov_signature_verdict_st {
  atomic_int refs;
  atomic_int approved;
};

AWSLC_PROV_SIGNATURE_VERDICT *awslc_prov_signature_verdict_new(int approved) {
  AWSLC_PROV_SIGNATURE_VERDICT *verdict = awslc_prov_zalloc(sizeof(*verdict));

  if (verdict != NULL) {
    atomic_init(&verdict->refs, 1);
    atomic_init(&verdict->approved, approved);
  }
  return verdict;
}

void awslc_prov_signature_verdict_up_ref(
    AWSLC_PROV_SIGNATURE_VERDICT *verdict) {
  if (verdict != NULL) {
    atomic_fetch_add(&verdict->refs, 1);
  }
}

void awslc_prov_signature_verdict_free(AWSLC_PROV_SIGNATURE_VERDICT *verdict) {
  if (verdict != NULL && atomic_fetch_sub(&verdict->refs, 1) == 1) {
    awslc_prov_clear_free(verdict, sizeof(*verdict));
  }
}

int awslc_prov_signature_verdict_approved(
    const AWSLC_PROV_SIGNATURE_VERDICT *verdict) {
  return verdict != NULL && atomic_load(&verdict->approved);
}

void awslc_prov_signature_verdict_record(AWSLC_PROV_SIGNATURE_VERDICT *verdict,
                                         int approved) {
  if (!approved) {
    atomic_store(&verdict->approved, 0);
  }
}
