// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#ifndef HEADER_VM_UBE_DETECT
#define HEADER_VM_UBE_DETECT

#include <openssl/base.h>

#ifdef __cplusplus
extern "C" {
#endif

#if !defined(AWSLC_SYSGENID_PATH)
  #define AWSLC_SYSGENID_PATH "/dev/sysgenid"
#endif

#if !defined(AWSLC_VMCLOCK_PATH)
  #define AWSLC_VMCLOCK_PATH "/dev/vmclock0"
#endif

// VM UBE-type uniqueness breaking event (ube detection).
//
// CRYPTO_get_vm_ube_generation provides the VM UBE generation number for
// the current process. The value changes whenever the address space is
// resumed from a snapshot or clone; only inequality is meaningful, since
// vmclock guarantees neither monotonicity nor a non-zero value.
//
// Two detection mechanisms are supported:
//   1. vmclock -- /dev/vmclock0 (preferred). See
//      https://uapi-group.org/specifications/specs/vmclock/
//   2. SysGenID -- /dev/sysgenid (fallback). See
//      https://lkml.org/lkml/2021/3/8/677
//
// vmclock is preferred when available. If neither is available, the function
// reports that VM UBE detection is not supported.
//
// It returns 0 if an initialized interface cannot be read consistently (a
// vmclock seqlock that never settles); the UBE layer treats this as a
// transient failure of this one call, not a reason to disable detection.
// Otherwise, it returns 1, with a generation number of 0 if VM UBE detection
// is not supported.
OPENSSL_EXPORT int CRYPTO_get_vm_ube_generation(
                                          uint64_t *vm_ube_generation_number);

// CRYPTO_get_vm_ube_active returns 1 if the file system presents a VM UBE
// interface (vmclock or SysGenID) and the library has successfully initialized
// its use. Otherwise, it returns 0.
OPENSSL_EXPORT int CRYPTO_get_vm_ube_active(void);

// CRYPTO_get_vm_ube_supported returns 1 if a VM UBE interface (vmclock or
// SysGenID) was successfully initialized. Otherwise, it returns 0. This is
// currently equivalent to |CRYPTO_get_vm_ube_active|.
OPENSSL_EXPORT int CRYPTO_get_vm_ube_supported(void);

// CRYPTO_get_vm_ube_sysgenid_active returns 1 if the SysGenID backend was
// successfully initialized. Otherwise, it returns 0, including when vmclock is
// the active backend. Entropy source selection uses this rather than
// |CRYPTO_get_vm_ube_supported|: SysGenID opts out of CPU Jitter, vmclock does
// not.
OPENSSL_EXPORT int CRYPTO_get_vm_ube_sysgenid_active(void);

// CRYPTO_get_sysgenid_path returns the path used for the SysGenId interface.
OPENSSL_EXPORT const char *CRYPTO_get_sysgenid_path(void);

// CRYPTO_get_vmclock_path returns the path used for the vmclock interface.
OPENSSL_EXPORT const char *CRYPTO_get_vmclock_path(void);

#if defined(OPENSSL_LINUX) && defined(AWSLC_TEST_SYSGENID)
// HAZMAT_init_sysgenid_file should only be used for testing. It creates and
// initializes the sysgenid path indicated by AWSLC_SYSGENID_PATH.
// On success, it returns 1. Otherwise, returns 0.
OPENSSL_EXPORT int HAZMAT_init_sysgenid_file(void);
#endif

#if defined(OPENSSL_LINUX) && defined(AWSLC_TEST_VMCLOCK)
// HAZMAT_init_vmclock_file should only be used for testing. It creates and
// initializes the vmclock path indicated by AWSLC_VMCLOCK_PATH.
// On success, it returns 1. Otherwise, returns 0.
OPENSSL_EXPORT int HAZMAT_init_vmclock_file(void);
#endif

#if defined(OPENSSL_LINUX) && defined(AWSLC_VM_UBE_TESTING)
// HAZMAT_reinit_vm_ube_FOR_TESTING (testing only) unmaps any active backend and
// re-runs init against the current stand-in file(s), so tests can exercise init
// outcomes (corrupt or inaccessible device) the once-per-process path can't
// reach. Single-threaded test context only.
OPENSSL_EXPORT void HAZMAT_reinit_vm_ube_FOR_TESTING(void);
#endif

#ifdef __cplusplus
}
#endif

#endif /* HEADER_VM_UBE_DETECT */
