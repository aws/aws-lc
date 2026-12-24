// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef AWSLC_HEADER_SERVICE_INDICATOR_H
#define AWSLC_HEADER_SERVICE_INDICATOR_H

#include <assert.h>

#include <openssl/base.h>

#if defined(__cplusplus)
extern "C" {
#endif

// FIPS 140-3 Approved Security Service Indicator


// In a FIPS build, |FIPS_service_indicator_before_call| and
// |FIPS_service_indicator_after_call| both read the same per-thread counter,
// which is incremented whenever an approved service is called. In a non-FIPS
// build they return zero and one, respectively, for compatibility.
//
// |FIPS_service_indicator_before_call| is intended to be called right before
// an approved service, while |FIPS_service_indicator_after_call| should be
// called immediately after. If the values returned from these two functions are
// not equal, this means that the service called in between is deemed to be
// approved. If the values are still the same, this means the counter has not
// been incremented, and the service called is otherwise not approved for FIPS.


OPENSSL_EXPORT uint64_t FIPS_service_indicator_before_call(void);
OPENSSL_EXPORT uint64_t FIPS_service_indicator_after_call(void);

OPENSSL_EXPORT const char* awslc_version_string(void);

enum FIPSStatus {
  AWSLC_NOT_APPROVED = 0,
  AWSLC_APPROVED = 1
};

// AWSLC_MODULE_NAME_STRING is the name of the cryptographic module, "AWS-LC
// FIPS" in FIPS builds and "AWS-LC" otherwise.
#if defined(AWSLC_FIPS)
#define AWSLC_MODULE_NAME_STRING AWSLC_VERSION_NAME " FIPS"
#else
#define AWSLC_MODULE_NAME_STRING AWSLC_VERSION_NAME
#endif

// CALL_SERVICE_AND_CHECK_APPROVED executes |func| once and sets |approved| to
// |AWSLC_APPROVED| or |AWSLC_NOT_APPROVED| according to the linked library's
// service indicator. With a non-FIPS library it reports |AWSLC_APPROVED| for
// compatibility. Callers must check the service's return value separately.
#define CALL_SERVICE_AND_CHECK_APPROVED(approved, func)                     \
  do {                                                                      \
    uint64_t awslc_indicator_before, awslc_indicator_after;                 \
    (approved) = AWSLC_NOT_APPROVED;                                        \
    awslc_indicator_before = FIPS_service_indicator_before_call();          \
    func;                                                                   \
    awslc_indicator_after = FIPS_service_indicator_after_call();            \
    if (awslc_indicator_before != awslc_indicator_after) {                  \
      assert(awslc_indicator_before + 1 == awslc_indicator_after);          \
      (approved) = AWSLC_APPROVED;                                          \
    }                                                                       \
  } while (0)

#define AWSLC_MODE_STRING AWSLC_MODULE_NAME_STRING " "

#define AWSLC_VERSION_STRING AWSLC_MODE_STRING AWSLC_VERSION_NUMBER_STRING


#if defined(__cplusplus)
}  // extern C
#endif

#endif  // AWSLC_SERVICE_INDICATOR_H
