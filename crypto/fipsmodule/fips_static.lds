/* Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC
 *
 * Linker script for the partial link (ld -r) of the static FIPS module, bcm.o.
 *
 * Everything the module contains is placed in a single output .text section
 * so that every reference within the module is a fixed, PC-relative distance
 * and therefore link-independent:
 *
 *   .text.awslc_bcm_support   redirector stubs, BSS accessors, CPU capability
 *                             stubs: unhashed, they hold the link-dependent
 *                             references to code and data outside the module.
 *   BORINGSSL_bcm_text_start
 *   code and read-only data   hashed by the power-on integrity test.
 *   BORINGSSL_bcm_text_end
 *   .awslc_bcm_hash           the expected value, injected by inject_hash.
 *
 * util/fipstools/bcm_static_symbols -verify checks the result. The section
 * list here must match its isHashedSection. */

SECTIONS
{
  .text : {
    *(.text.awslc_bcm_support)
    HIDDEN(BORINGSSL_bcm_text_start = .);
    *(.text)
    /* Compilers place some code in these sections even without
     * -ffunction-sections. */
    *(.text.unlikely .text.unlikely.*)
    *(.text.hot .text.hot.*)
    *(.text.startup .text.startup.*)
    *(.text.exit .text.exit.*)
    *(SORT(.text.sorted.*))
    *(.text.*)
    /* Read-only data is moved into .text so that its distance from the code
     * is fixed. */
    *(.rodata)
    *(.rodata.*)
    HIDDEN(BORINGSSL_bcm_text_end = .);
    *(.awslc_bcm_hash)
  }

  /DISCARD/ : {
    /* These sections must not exist in the module: mutable data cannot be
     * hashed and pointer-bearing constant data needs absolute relocations.
     * Discarding them turns any slip-up into a link error rather than a
     * module that fails its integrity test. bcm_static_symbols reports the
     * offending object first. */
    *(.data)
    *(.data.*)
    *(.rel.ro)
    *(.rela.dyn)
    *(.tdata .tdata.*)
    *(.tbss .tbss.*)
  }
}
