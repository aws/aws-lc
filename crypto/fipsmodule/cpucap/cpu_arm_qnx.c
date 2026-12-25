// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include "internal.h"

#if defined(OPENSSL_ARM) && defined(__QNX__) && !defined(OPENSSL_STATIC_ARMCAP)

#include <stddef.h>
#include <stdint.h>
#include <sys/syspage.h>

#include <openssl/arm_arch.h>

#include "../../internal.h"

// On QNX Neutrino, the startup program probes CPU features at boot and records
// them in the |flags| field of each |cpuinfo| entry in the read-only system
// page (<sys/syspage.h>, which pulls in <arm/syspage.h> for ARM_CPU_FLAG_*).
// Use SYSPAGE_ARRAY_IDX when available so the stride follows the startup
// program's entry size rather than sizeof(struct cpuinfo_entry).
static uint32_t arm_qnx_detect_caps(void) {
  unsigned num_cpu = _syspage_ptr->num_cpu;
  if (num_cpu == 0) {
    return 0;
  }

  // Only report features present on every core, in case the system is
  // heterogeneous and the thread migrates.
  uint32_t flags = ~(uint32_t)0;
#if defined(SYSPAGE_ARRAY_IDX)
  for (unsigned i = 0; i < num_cpu; i++) {
    flags &= SYSPAGE_ARRAY_IDX(cpuinfo, i)->flags;
  }
#else
  // QNX 6.5/6.6 lacks SYSPAGE_ARRAY_IDX; infer the stride assuming a dense
  // cpuinfo array with no trailing bytes and a fixed |flags| field offset.
  OPENSSL_STATIC_ASSERT(
      sizeof(((const struct cpuinfo_entry *)0)->flags) == sizeof(uint32_t),
      cpuinfo_flags_must_be_u32)
  const size_t total_size = SYSPAGE_ENTRY_SIZE(cpuinfo);
  if (total_size % num_cpu != 0) {
    return 0;
  }
  const size_t entry_size = total_size / num_cpu;
  const size_t flags_offset = offsetof(struct cpuinfo_entry, flags);
  if (entry_size < flags_offset + sizeof(uint32_t)) {
    return 0;
  }
  const unsigned char *base = (const unsigned char *)SYSPAGE_ENTRY(cpuinfo);
  for (unsigned i = 0; i < num_cpu; i++) {
    uint32_t core_flags = 0;
    OPENSSL_memcpy(&core_flags, base + i * entry_size + flags_offset,
                   sizeof(core_flags));
    flags &= core_flags;
  }
#endif

  return (flags & ARM_CPU_FLAG_NEON) ? ARMV7_NEON : 0;
}

void OPENSSL_cpuid_setup(void) {
  OPENSSL_armcap_P |= arm_qnx_detect_caps();
  OPENSSL_cpucap_initialized = 1;
}

#endif  // OPENSSL_ARM && __QNX__ && !OPENSSL_STATIC_ARMCAP
