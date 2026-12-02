// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

//! `bcm-rust.o` as a FIPS module of its own, where it serves libcrypto's
//! SHA-224 and SHA-256 functions: its integrity check and power-on
//! self-tests, in the FIPS builds crypto/CMakeLists.txt lists. This is a
//! prototype. The check works the way bcm.o's does, but the module isn't
//! validated and its hash isn't FIPS-valid.
//!
//! The module region holds the crate's code and constants, between a start and
//! an end marker. inject_hash writes the region's HMAC-SHA256 into the
//! expected hash after the region, and at load time the module recomputes the
//! HMAC and compares. Shared FIPS builds hash the region in the final library,
//! once the link has fixed every reference, as they hash bcm.o's. There the
//! fold's linker script makes the region (cmake/cargo.cmake).
//!
//! Static FIPS builds hash the region in `bcm-rust.o`, before the consumer's
//! final link, so every reference module code makes has to resolve the same
//! way in every link. They build `bcm-rust.o` from the crate's object and its
//! copy of the SHA-256 assembly through bcm.o's steps
//! (crypto/fipsmodule/CMakeLists.txt): `bcm_static_symbols -redirect` sends
//! calls out of the module through stubs outside the region, fips_static.lds
//! puts the stubs, the region and the hash in one section, and
//! `bcm_static_symbols -verify` checks that every relocation left in the
//! region stays inside it. x86_64 builds first turn rustc's calls through the
//! GOT into direct ones (util/fipstools/rust_got_calls).
//!
//! So module code follows C's module rules. The crate is built the same way in
//! every build, so they bind all of it:
//!
//! - **Data outside the module is reached only through accessor functions**,
//!   such as the CPU flags' (`cpu.rs`). bcm_static_symbols rejects a direct
//!   reference.
//! - **Mutable statics start zeroed and are reached only through an
//!   accessor**, as with C's `DEFINE_BSS_GET`: module code calls an undefined
//!   `<name>_bss_get`, and `<name>_bss_get_impl`, which returns the static's
//!   address, sits in the `.text.awslc_bcm_support` section and stays global,
//!   as the exports do. In static FIPS builds `bcm_static_symbols -redirect`
//!   connects the two outside the region, and rejects a direct reference. The
//!   crate has no mutable statics yet.
//! - **Module code takes the address only of the crate's private functions**,
//!   not of an extern function or of one the crate exports. rustc reads those
//!   addresses from the GOT, which static FIPS builds reject.
//! - **No data the loader patches** in module code: no statics holding
//!   pointers, no trait objects, no panic messages or locations. The partial
//!   link discards `.data.rel.ro`, and bcm_static_symbols rejects it. Windows
//!   shared builds check this rule as well: COFF has no `.data.rel.ro`, so a
//!   constant that holds a pointer stays in the region, and inject_hash fails
//!   on the fix-up the loader would make to it.

use crate::sha256::{SHA256_IV, Sha256Ctx};

// The module region's bounds outside static FIPS builds. On ELF, bcm-rust.lds
// puts these sections first and last in the module's one section, and module
// code reads their addresses PC-relative, from inside it. On COFF the fold
// does the same by renaming sections (cmake/rust_crate_object_fold.cmake), and
// inject_hash finds the bounds by these names in the linker's map file.
#[cfg(not(any(target_vendor = "apple", awslc_fips_static)))]
#[cfg_attr(windows, unsafe(export_name = "BORINGSSL_bcm_rust_text_start"))]
#[unsafe(link_section = ".bcm_rust_text_start")]
static TEXT_START: u8 = 0;

#[cfg(not(any(target_vendor = "apple", awslc_fips_static)))]
#[cfg_attr(windows, unsafe(export_name = "BORINGSSL_bcm_rust_text_end"))]
#[unsafe(link_section = ".bcm_rust_text_end")]
static TEXT_END: u8 = 0;

// On Mach-O, the partial link puts the module's code and constants in one
// section, __TEXT,__bcm_rust (cmake/cargo.cmake), and the linker defines
// these symbols at its start and end.
#[cfg(target_vendor = "apple")]
unsafe extern "C" {
    #[link_name = "\u{1}section$start$__TEXT$__bcm_rust"]
    static TEXT_START: u8;
    #[link_name = "\u{1}section$end$__TEXT$__bcm_rust"]
    static TEXT_END: u8;
}

/// inject_hash replaces this placeholder (`RustUninitHashValue`) with the
/// region's HMAC-SHA256. Its section comes after the module region.
#[cfg(not(awslc_fips_static))]
#[cfg_attr(
    not(target_vendor = "apple"),
    unsafe(link_section = ".bcm_rust_text_hash")
)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__bcm_rust_hash")
)]
static TEXT_HASH: [u8; 32] = [
    0xeb, 0xa0, 0xdc, 0x87, 0x3f, 0x90, 0x5a, 0x73, 0xae, 0x32, 0xd8, 0xb2, 0x74, 0xd9, 0x4c, 0x7c,
    0x50, 0x48, 0x00, 0xe1, 0xb2, 0xee, 0x1c, 0x96, 0x64, 0x35, 0x99, 0x82, 0xae, 0xfc, 0x2d, 0xd8,
];

/// The region's start and end, and where its expected hash is.
#[cfg(not(awslc_fips_static))]
fn region() -> (*const u8, *const u8, *const u8) {
    (
        core::ptr::addr_of!(TEXT_START),
        core::ptr::addr_of!(TEXT_END),
        (&raw const TEXT_HASH).cast(),
    )
}

/// The address of the symbol `$name`, which bcm-rust.o's partial link defines
/// in the module's one section. rustc would read an extern static's address
/// from the GOT, so module code computes it PC-relative, as C's hidden
/// declarations do.
#[cfg(awslc_fips_static)]
macro_rules! module_symbol {
    ($name:literal) => {{
        let address: *const u8;
        // SAFETY: the instructions only compute an address.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!(
                concat!("lea {}, [rip + ", $name, "]"),
                out(reg) address,
                options(pure, nomem, nostack, preserves_flags),
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!(
                concat!("adrp {0}, ", $name, "\nadd {0}, {0}, :lo12:", $name),
                out(reg) address,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        address
    }};
}

/// In static FIPS builds, fips_static.lds defines the region's markers, and
/// bcm_static_symbols writes the hash placeholder, under bcm.o's names. The
/// last step of bcm-rust.o's build makes them local and gives them bcm-rust.o's
/// names (crypto/fipsmodule/CMakeLists.txt).
#[cfg(awslc_fips_static)]
fn region() -> (*const u8, *const u8, *const u8) {
    (
        module_symbol!("BORINGSSL_bcm_text_start"),
        module_symbol!("BORINGSSL_bcm_text_end"),
        module_symbol!("BORINGSSL_bcm_text_hash"),
    )
}

/// The SHA-256 digest of the concatenation of `parts`.
fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut ctx = Sha256Ctx::new(SHA256_IV, 32);
    for part in parts {
        ctx.update(part);
    }
    let mut out = [0; 32];
    ctx.finish_into(&mut out);
    out
}

/// HMAC-SHA256 (FIPS 198-1) with a key of at most 64 bytes.
fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mut padded_key = [0u8; 64];
    padded_key[..key.len()].copy_from_slice(key);
    let mut pad = [0u8; 64];
    for (pad, key) in pad.iter_mut().zip(padded_key) {
        *pad = key ^ 0x36;
    }
    let inner = sha256(&[&pad, data]);
    for (pad, key) in pad.iter_mut().zip(padded_key) {
        *pad = key ^ 0x5c;
    }
    sha256(&[&pad, &inner])
}

/// The SHA-256 known-answer test. bcm-rust.o's vectors differ from bcm.o's,
/// so tools that find and break one of bcm.o's tests by its input bytes, such
/// as `break-kat.go`, find exactly one copy.
fn sha256_kat() -> bool {
    const INPUT: [u8; 16] = [
        0xa7, 0x27, 0x3a, 0x11, 0xaf, 0xd5, 0x87, 0xf7, 0xe7, 0x73, 0xf0, 0x17, 0x7f, 0x00, 0x0a,
        0x4b,
    ];
    const DIGEST: [u8; 32] = [
        0x47, 0xdc, 0x42, 0xdb, 0x99, 0x38, 0xd7, 0xd8, 0xfa, 0x03, 0xe0, 0xc4, 0x8f, 0xbe, 0xac,
        0x6a, 0x6d, 0x26, 0x32, 0x14, 0x95, 0xeb, 0x67, 0xeb, 0x24, 0x98, 0xd5, 0xa6, 0x29, 0x85,
        0xdb, 0x1c,
    ];
    sha256(&[&INPUT]) == DIGEST
}

/// The HMAC-SHA256 known-answer test, with the input as both key and
/// message, as bcm.o's is.
fn hmac_sha256_kat() -> bool {
    const INPUT: [u8; 16] = [
        0xa1, 0xf7, 0x78, 0xfc, 0xa0, 0xa4, 0x2f, 0xe6, 0xd8, 0x10, 0xfb, 0x2f, 0xc2, 0x68, 0x86,
        0x53,
    ];
    const MAC: [u8; 32] = [
        0x68, 0x3b, 0xa2, 0xee, 0x70, 0x8d, 0x42, 0xf4, 0x04, 0xf9, 0x63, 0xe0, 0xa2, 0x4c, 0x13,
        0xdc, 0x3c, 0xf0, 0x21, 0x85, 0x18, 0x7d, 0xac, 0xec, 0x48, 0x29, 0xcc, 0xfd, 0x9f, 0x16,
        0x88, 0x7f,
    ];
    hmac_sha256(&INPUT, &INPUT) == MAC
}

/// Checks the module's code and constants against the HMAC-SHA256 that
/// inject_hash embedded, with bcm.o's key of 64 zero bytes.
fn integrity_check() -> bool {
    let (start, end, hash) = region();
    let start = start.expose_provenance();
    let end = end.expose_provenance();
    let Some(len) = end.checked_sub(start) else {
        return false;
    };
    // SAFETY: `start` and `end` are the start and end of the region, in one
    // section, so the `len` bytes from `start` are mapped and never written:
    // they are the module's own code and constants. Like bcm.o's check, this
    // reads machine code, which Rust's memory model doesn't describe; the
    // exposed address keeps the optimizer from assuming the read stays inside
    // the start marker.
    let text = unsafe {
        core::slice::from_raw_parts(core::ptr::with_exposed_provenance::<u8>(start), len)
    };
    let mut expected = [0u8; 32];
    for (i, expected) in expected.iter_mut().enumerate() {
        // A volatile read, so the compiler can't use the placeholder's value,
        // which inject_hash replaces after compilation.
        // SAFETY: the expected hash is 32 bytes.
        *expected = unsafe { core::ptr::read_volatile(hash.add(i)) };
    }
    hmac_sha256(&[0; 64], text) == expected
}

/// The module's power-on self-tests, in bcm.o's order: the SHA-256 and
/// HMAC-SHA256 known-answer tests, then the integrity check, which uses them.
fn self_test() -> bool {
    sha256_kat() && hmac_sha256_kat() && integrity_check()
}

/// Runs the self-tests when bcm-rust.o is loaded, the way bcm.o's constructor
/// runs its own, independently of bcm.o, and stops the process if one fails.
/// A static link includes bcm-rust.o, and so this constructor, only if
/// something calls into the module.
extern "C" fn power_on_self_test() {
    if !self_test() {
        crate::rt::die();
    }
}

// bcm.o's constructor fills in the CPU flags, so this one runs after it. ELF
// and Mach-O builds get that order from libcrypto's link line. The Windows CRT
// runs .CRT$XC* initializers in the order of their names, and bcm.o's is in
// .CRT$XCU.
#[used]
#[cfg_attr(
    not(any(target_vendor = "apple", windows)),
    unsafe(link_section = ".init_array")
)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__DATA,__mod_init_func")
)]
#[cfg_attr(windows, unsafe(link_section = ".CRT$XCV"))]
static POWER_ON_SELF_TEST: extern "C" fn() = power_on_self_test;
