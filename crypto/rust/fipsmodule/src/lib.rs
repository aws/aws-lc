// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

//! Rust code folded into libcrypto as `bcm-rust.o` (cmake/cargo.cmake). Its
//! C-ABI functions, declared in `internal.h`, are internal to libcrypto. Those
//! that can fail return 1 on success and 0 on failure.
//!
//! CMake sets the `awslc_asm` cfg where AWS-LC builds its assembly, as
//! `OPENSSL_NO_ASM` and `ARCH` decide for C, and `awslc_no_avx` with
//! `MY_ASSEMBLER_IS_TOO_OLD_FOR_AVX`. Rust then calls the assembly C uses,
//! in bcm-rust.o's own copy, whose functions carry a `_bcm_rust` suffix
//! (crypto/fipsmodule/CMakeLists.txt). If the cfgs disagree with C, the link
//! fails on a missing function.
//!
//! The crate is FIPS module code, built the same way in every build, so all
//! of it follows C's module rules, which `fips.rs` lists. Only the integrity
//! check and self-tests are FIPS-only: in FIPS builds, CMake sets the
//! `awslc_fips` cfg, and `bcm-rust.o` becomes a FIPS module of its own.

#![no_std]

/// The C name of `name`, for `export_name` and `link_name`. rustc doesn't see
/// the BORINGSSL_PREFIX headers, so in a prefix build CMake sets the
/// `awslc_prefix` cfg and the BORINGSSL_PREFIX environment variable, and the
/// name takes the prefix, as `internal.h` and the C code give it.
#[cfg(not(awslc_prefix))]
macro_rules! c_name {
    ($name:expr) => {
        $name
    };
}
#[cfg(awslc_prefix)]
macro_rules! c_name {
    ($name:expr) => {
        concat!(env!("BORINGSSL_PREFIX"), "_", $name)
    };
}

#[cfg(awslc_asm)]
mod cpu;
#[cfg(awslc_fips)]
mod fips;
mod sha256;

/// Builds a byte slice from a C pointer and length.
///
/// Returns `None` if `ptr` is NULL with a non-zero `len`, or if `len` exceeds
/// `isize::MAX`. A zero `len` yields an empty slice regardless of `ptr`, since
/// C callers commonly pass NULL for empty buffers but `from_raw_parts` forbids
/// it.
///
/// # Safety
///
/// If `len` is non-zero and `ptr` is non-NULL, `ptr` must be valid for reads
/// of `len` bytes for the lifetime `'a`, and the memory must not be mutated
/// during that lifetime.
unsafe fn slice_from_c<'a>(ptr: *const u8, len: usize) -> Option<&'a [u8]> {
    if len == 0 {
        return Some(&[]);
    }
    if ptr.is_null() || len > isize::MAX as usize {
        return None;
    }
    // SAFETY: `ptr` is non-NULL, `len` is in range, and the caller guarantees
    // `ptr` is valid for reads of `len` bytes for `'a`.
    Some(unsafe { core::slice::from_raw_parts(ptr, len) })
}

/// Runtime support a `no_std` staticlib must provide.
mod rt {
    unsafe extern "C" {
        fn abort() -> !;
    }

    /// Stops the process.
    pub(crate) fn die() -> ! {
        // SAFETY: `abort` takes no arguments and never returns.
        unsafe { abort() }
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
        die()
    }

    /// The prebuilt `core` is built for unwinding, but at the opt-level CMake
    /// forces, rustup's builds leave no reference to the personality routine
    /// in `bcm-rust.o`. MSYS2's builds of Rust keep one on Windows' GNU
    /// targets, so the crate defines the routine there under a name of its
    /// own, which no consumer's Rust defines, and every build there renames
    /// the reference to it with objcopy (cmake/cargo.cmake). Nothing unwinds
    /// through Rust frames here, so it stops the process.
    #[cfg(all(windows, target_env = "gnu"))]
    #[unsafe(export_name = c_name!("awslc_rust_eh_personality"))]
    extern "C" fn personality() -> ! {
        die()
    }
}
