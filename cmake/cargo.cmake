# Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

# Builds the Rust crate with CMake-forced Cargo settings into one object,
# bcm-rust.o, that build_libcrypto() adds the way the FIPS build adds bcm.o.
# Consumers still link only libcrypto.
# Cargo discovery comes from the caracal PoC's cmake/cargo.cmake.

# With ENABLE_RUST=AUTO, the default, a failed check below logs why and builds
# without Rust, where ENABLE_RUST=ON fails configure. message() with no mode
# prints the GitHub Actions annotation without "-- ", so it shows on the job's
# summary page. return() leaves this included file, not the caller.
macro(rust_unsupported)
  if(ENABLE_RUST STREQUAL "AUTO")
    string(CONCAT rust_reason ${ARGN})
    message(STATUS "ENABLE_RUST=AUTO: building without Rust: ${rust_reason}")
    message("::warning title=ENABLE_RUST::building without Rust: ${rust_reason}")
    set(ENABLE_RUST OFF)
    return()
  endif()
  message(FATAL_ERROR ${ARGN})
endmacro()

# Multi-config generators build one bcm-rust.o per configuration. The build tool
# expands ${CMAKE_CFG_INTDIR} in custom command outputs on every CMake
# version; $<CONFIG> there needs CMake 3.20.
if(CMAKE_CONFIGURATION_TYPES)
  set(RUST_CONFIG_DIR "/${CMAKE_CFG_INTDIR}")
else()
  set(RUST_CONFIG_DIR "")
endif()
# Cargo builds one target per run, so bcm-rust.o holds one architecture.
if(APPLE AND CMAKE_OSX_ARCHITECTURES MATCHES ";")
  rust_unsupported("ENABLE_RUST does not support universal binaries")
endif()

find_program(CARGO_EXECUTABLE NAMES cargo
             HINTS "$ENV{CARGO_HOME}/bin" "$ENV{HOME}/.cargo/bin")
find_program(RUSTC_EXECUTABLE NAMES rustc
             HINTS "$ENV{CARGO_HOME}/bin" "$ENV{HOME}/.cargo/bin")
if(NOT CARGO_EXECUTABLE OR NOT RUSTC_EXECUTABLE)
  rust_unsupported("ENABLE_RUST is set but cargo/rustc was not found. Install a "
                      "Rust toolchain or set CARGO_EXECUTABLE and RUSTC_EXECUTABLE.")
endif()
execute_process(COMMAND ${RUSTC_EXECUTABLE} -vV
  RESULT_VARIABLE rustc_result OUTPUT_VARIABLE rustc_vv ERROR_VARIABLE rustc_err
  OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_STRIP_TRAILING_WHITESPACE)
if(NOT rustc_result EQUAL 0 OR NOT rustc_vv)
  rust_unsupported("ENABLE_RUST: '${RUSTC_EXECUTABLE} -vV' failed: ${rustc_err}")
endif()
string(REGEX MATCH "^[^\n]*" RUSTC_VERSION_OUTPUT "${rustc_vv}")
string(REGEX MATCH "\nhost: ([^\r\n]+)" rust_host "${rustc_vv}")
set(rust_host "${CMAKE_MATCH_1}")
message(STATUS "Found cargo: ${CARGO_EXECUTABLE}; rustc: ${RUSTC_EXECUTABLE} (${RUSTC_VERSION_OUTPUT})")
# The crate uses the 2024 edition, which needs rustc 1.85.
string(REGEX MATCH "[0-9]+\\.[0-9]+\\.[0-9]+" RUSTC_VERSION "${RUSTC_VERSION_OUTPUT}")
if(RUSTC_VERSION VERSION_LESS 1.85)
  rust_unsupported("ENABLE_RUST needs rustc 1.85 or newer, for the 2024 edition; "
                      "found '${RUSTC_VERSION_OUTPUT}'")
endif()

# The C library check and the partial links get the C flags from the toolchain
# file or the user, such as -m32, and the compiler target. AWS-LC adds its own
# flags after this file runs: with -fsanitize, clang links a sanitizer runtime
# into bcm-rust.o even with -nostdlib. -fno-sanitize=all, which GCC 4.8 lacks,
# keeps out one passed in CFLAGS.
if(CMAKE_HOST_WIN32)
  separate_arguments(RUST_LINK_C_FLAGS WINDOWS_COMMAND "${CMAKE_C_FLAGS}")
else()
  separate_arguments(RUST_LINK_C_FLAGS UNIX_COMMAND "${CMAKE_C_FLAGS}")
endif()
if(CMAKE_C_FLAGS MATCHES "-fsanitize=")
  list(APPEND RUST_LINK_C_FLAGS -fno-sanitize=all)
endif()
if(CMAKE_C_COMPILER_TARGET AND CMAKE_C_COMPILE_OPTIONS_TARGET)
  list(APPEND RUST_LINK_C_FLAGS "${CMAKE_C_COMPILE_OPTIONS_TARGET}${CMAKE_C_COMPILER_TARGET}")
endif()

# rust_target_from_c(<var>) sets <var> to the Rust target triple of the C
# toolchain, or to "" for a system it doesn't know. The CPU comes from
# CMAKE_SYSTEM_PROCESSOR, because gcc -m32 still reports an x86_64 triple, or
# from the compiler's triple when a toolchain sets only CMAKE_SYSTEM_NAME. On
# Linux the C library and the ARM float ABI come from the C headers' macros
# (zig's -dumpmachine reports musl when zig builds against glibc), else from
# the triple.
function(rust_target_from_c var)
  set(c_triple "${CMAKE_C_COMPILER_TARGET}")
  if(NOT c_triple AND NOT MSVC)
    execute_process(COMMAND ${CMAKE_C_COMPILER} -dumpmachine
      OUTPUT_VARIABLE c_triple OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
  endif()
  string(TOLOWER "${CMAKE_SYSTEM_PROCESSOR}" cpu)
  if(NOT cpu)
    string(REGEX MATCH "^[^-]+" cpu "${c_triple}")
  endif()
  string(REGEX REPLACE "^(amd64|x64)$" x86_64 cpu "${cpu}")
  string(REGEX REPLACE "^(x86|i[3-6]86)$" i686 cpu "${cpu}")
  string(REGEX REPLACE "^arm64$" aarch64 cpu "${cpu}")
  string(REGEX REPLACE "^arm.*" arm cpu "${cpu}")
  string(REGEX REPLACE "^ppc" powerpc cpu "${cpu}")
  string(REGEX REPLACE "^riscv(64)?$" riscv64gc cpu "${cpu}")
  set(libc gnu)
  if(c_triple MATCHES "musl|uclibc")
    set(libc "${CMAKE_MATCH_0}")
  endif()
  string(REGEX MATCH "hf$" hf "${c_triple}")
  if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
    # musl defines no macro of its own.
    set(probe "${CMAKE_CURRENT_BINARY_DIR}/rust_libc_probe.c")
    file(WRITE "${probe}" "#include <features.h>
#if defined(__UCLIBC__)
awslc_libc=uclibc
#elif defined(__GLIBC__)
awslc_libc=gnu
#else
awslc_libc=musl
#endif
#if defined(__ARM_PCS_VFP)
awslc_float=hf
#endif
")
    set(sysroot "")
    if(CMAKE_SYSROOT AND CMAKE_C_COMPILE_OPTIONS_SYSROOT)
      set(sysroot "${CMAKE_C_COMPILE_OPTIONS_SYSROOT}${CMAKE_SYSROOT}")
    endif()
    execute_process(COMMAND ${CMAKE_C_COMPILER} ${RUST_LINK_C_FLAGS} ${sysroot} -E "${probe}"
      RESULT_VARIABLE rc OUTPUT_VARIABLE macros ERROR_QUIET)
    if(rc EQUAL 0 AND macros MATCHES "awslc_libc=([a-z]+)")
      set(libc "${CMAKE_MATCH_1}")
      set(hf "")
      if(macros MATCHES "awslc_float=hf")
        set(hf hf)
      endif()
    endif()
  endif()

  set(target "")
  if(c_triple MATCHES "^wasm32-wasip2")
    set(target wasm32-wasip2)
  elseif(c_triple MATCHES "^wasm32-wasi")
    set(target wasm32-wasip1)
  elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
    if(cpu STREQUAL "arm" AND libc STREQUAL "uclibc")
      # Rust has no generic arm uClibc target, only armv5te and armv7.
      set(target armv7-unknown-linux-uclibceabi${hf})
    elseif(cpu STREQUAL "arm" AND c_triple MATCHES "^armv7")
      set(target armv7-unknown-linux-${libc}eabi${hf})
    elseif(cpu STREQUAL "arm")
      set(target arm-unknown-linux-${libc}eabi${hf})
    else()
      set(target ${cpu}-unknown-linux-${libc})
    endif()
  elseif(CMAKE_SYSTEM_NAME STREQUAL "Android")
    if(cpu STREQUAL "arm")
      set(target armv7-linux-androideabi)
    else()
      set(target ${cpu}-linux-android)
    endif()
  elseif(CMAKE_SYSTEM_NAME STREQUAL "Darwin")
    set(target ${cpu}-apple-darwin)
  elseif(CMAKE_SYSTEM_NAME STREQUAL "iOS")
    set(target ${cpu}-apple-ios)
    string(TOLOWER "${CMAKE_OSX_SYSROOT}" sysroot)
    if(cpu STREQUAL "aarch64" AND sysroot MATCHES "simulator")
      string(APPEND target -sim)
    endif()
  elseif(CMAKE_SYSTEM_NAME STREQUAL "Windows")
    # clang.exe can target the MSVC ABI too. MinGW Clang (MSYS2 clang64, zig)
    # is Rust's gnullvm.
    if(MSVC OR c_triple MATCHES "msvc")
      set(target ${cpu}-pc-windows-msvc)
    elseif(CMAKE_C_COMPILER_ID STREQUAL "GNU")
      set(target ${cpu}-pc-windows-gnu)
    else()
      set(target ${cpu}-pc-windows-gnullvm)
    endif()
  endif()
  set(${var} "${target}" PARENT_SCOPE)
endfunction()

set(RUST_TARGET "" CACHE STRING "Rust target triple to build for when ENABLE_RUST is on \
(default: the host, or when cross-compiling, the target of the C toolchain)")
# RUST_CARGO_TARGET is Cargo's --target, empty to build for rustc's host.
set(RUST_CARGO_TARGET "${RUST_TARGET}")
if(CMAKE_CROSSCOMPILING AND NOT RUST_TARGET)
  if(DEFINED ENV{CARGO_MANIFEST_DIR} AND DEFINED ENV{TARGET})
    # A Cargo build script runs CMake (aws-lc-sys): build for Cargo's target.
    set(RUST_CARGO_TARGET "$ENV{TARGET}")
  elseif(CMAKE_SYSTEM_NAME STREQUAL "Emscripten")
    rust_unsupported("ENABLE_RUST does not support Emscripten: its -pthread build "
                        "needs Rust's std rebuilt with -Zbuild-std")
  else()
    rust_target_from_c(RUST_CARGO_TARGET)
    if(NOT RUST_CARGO_TARGET)
      rust_unsupported("ENABLE_RUST can't derive a Rust target for ${CMAKE_SYSTEM_NAME} "
                          "${CMAKE_SYSTEM_PROCESSOR}; set RUST_TARGET")
    endif()
  endif()
  # CMake counts every build with a preset CMAKE_SYSTEM_NAME as cross, native
  # ones too (zig, MSYS2, the cmake crate on Apple). Those need no --target.
  if(RUST_CARGO_TARGET STREQUAL rust_host)
    set(RUST_CARGO_TARGET "")
  endif()
endif()
if(RUST_CARGO_TARGET)
  # rustc prints no target-libdir for a target it doesn't know.
  execute_process(COMMAND ${RUSTC_EXECUTABLE} --print target-libdir --target ${RUST_CARGO_TARGET}
    OUTPUT_VARIABLE target_libdir OUTPUT_STRIP_TRAILING_WHITESPACE ERROR_QUIET)
  if(target_libdir)
    file(GLOB libcore "${target_libdir}/libcore-*.rlib")
  endif()
  if(NOT libcore)
    rust_unsupported("ENABLE_RUST: no Rust standard library for ${RUST_CARGO_TARGET}: "
                        "rustup target add ${RUST_CARGO_TARGET}")
  endif()
  message(STATUS "Rust target: ${RUST_CARGO_TARGET}")
  set(rust_triple "${RUST_CARGO_TARGET}")
else()
  set(rust_triple "${rust_host}")
endif()

# Consumer-supplied rustc flags, the Rust analogue of CMAKE_C_FLAGS. They reach
# rustc with ours, as `cargo rustc` arguments (cargo_add_rust_object).
set(RUST_FLAGS "" CACHE STRING "Extra rustc flags (semicolon-separated list)")
# Cargo passes RUST_FLAGS after the profile settings forced below, and rustc
# keeps the last of a repeated -C option: -Copt-level=0 brought panic data back.
set(forced_codegen "opt-level|lto|codegen-units|panic|debuginfo|debug-assertions|overflow-checks|incremental")
foreach(flag IN LISTS RUST_FLAGS)
  if(flag MATCHES "^(-C *|--codegen[= ]*)?(${forced_codegen})(=|$)" OR flag MATCHES "^-[Og]$")
    message(FATAL_ERROR "RUST_FLAGS must not contain '${flag}': CMake forces "
                        "opt-level, lto, codegen-units, panic, debug info and checks")
  endif()
endforeach()

# bcm-rust.o is rustc's object for the crate (cargo_add_rust_object), and its
# check reads the object's symbols with the C toolchain's nm. MSVC has none,
# and the other COFF and wasm toolchains are LLVM's, so those use llvm-nm, from
# the C toolchain or rustup's llvm-tools. Windows FIPS builds also rename the
# crate's COMDAT constants with llvm-objcopy (cmake/rust_crate_object_fold.cmake).
set(RUST_COFF OFF)
if(rust_triple MATCHES "-windows-(msvc|gnullvm)$")
  set(RUST_COFF ON)
endif()
set(RUST_NM "${CMAKE_NM}")
set(llvm_tools "")
if(RUST_COFF OR rust_triple MATCHES "^wasm")
  list(APPEND llvm_tools nm)
endif()
if(RUST_COFF AND FIPS)
  list(APPEND llvm_tools objcopy)
endif()
if(llvm_tools)
  # The host's target-libdir is <sysroot>/lib/rustlib/<host>/lib.
  execute_process(COMMAND ${RUSTC_EXECUTABLE} --print target-libdir
    OUTPUT_VARIABLE rust_libdir OUTPUT_STRIP_TRAILING_WHITESPACE)
  # Linux packages often install clang as a symlink into the LLVM bin directory.
  get_filename_component(c_compiler_dir "${CMAKE_C_COMPILER}" DIRECTORY)
  get_filename_component(c_compiler_real "${CMAKE_C_COMPILER}" REALPATH)
  get_filename_component(c_compiler_real_dir "${c_compiler_real}" DIRECTORY)
  foreach(tool IN LISTS llvm_tools)
    string(TOUPPER "${tool}" TOOL)
    find_program(RUST_LLVM_${TOOL} NAMES llvm-${tool} NO_DEFAULT_PATH
                 HINTS "${c_compiler_dir}" "${c_compiler_real_dir}" "${rust_libdir}/../bin")
    if(NOT RUST_LLVM_${TOOL})
      rust_unsupported("ENABLE_RUST for ${rust_triple} needs llvm-${tool}: "
                          "rustup component add llvm-tools")
    endif()
  endforeach()
  if(RUST_LLVM_NM)
    set(RUST_NM "${RUST_LLVM_NM}")
  endif()
endif()
if(NOT RUST_NM)
  rust_unsupported("ENABLE_RUST needs nm")
endif()
if(ENABLE_RUST STREQUAL "AUTO")
  message(STATUS "ENABLE_RUST=AUTO: building with Rust")
  message("::notice title=ENABLE_RUST::building with Rust")
endif()

# rust_symbol_prefix(<var>) sets <var> to the prefix BORINGSSL_PREFIX builds
# give C symbols, without its underscore, or to "". Supplied headers set their
# own prefix, which can differ: aws-lc-sys passes BORINGSSL_PREFIX=<prefix>_
# with headers that define <prefix>.
function(rust_symbol_prefix var)
  set(prefix "${BORINGSSL_PREFIX}")
  if(BORINGSSL_PREFIX AND BORINGSSL_PREFIX_HEADERS_PATH)
    file(STRINGS "${BORINGSSL_PREFIX_HEADERS_PATH}/openssl/boringssl_prefix_symbols.h"
         prefix_define REGEX "^#define BORINGSSL_PREFIX [A-Za-z0-9_]+" LIMIT_COUNT 1)
    if(prefix_define)
      string(REGEX REPLACE "^#define BORINGSSL_PREFIX ([A-Za-z0-9_]+).*" "\\1"
             prefix "${prefix_define}")
    endif()
  endif()
  set(${var} "${prefix}" PARENT_SCOPE)
endfunction()

# rust_object_symbols(<var> <name>...) sets <var> to the names C symbols
# <name>... have in object files: with the BORINGSSL_PREFIX prefix, and on
# Apple with Mach-O's leading underscore.
function(rust_object_symbols var)
  rust_symbol_prefix(prefix)
  if(prefix)
    set(prefix "${prefix}_")
  endif()
  if(APPLE)
    set(prefix "_${prefix}")
  endif()
  set(syms "")
  foreach(name IN LISTS ARGN)
    list(APPEND syms "${prefix}${name}")
  endforeach()
  set(${var} ${syms} PARENT_SCOPE)
endfunction()

# cargo_add_rust_object(OUTPUT <object> MANIFEST_PATH <Cargo.toml>
#                       [CFGS <cfg>...] EXPORTS <sym>... IMPORTS <sym>...
#                       [ASM <object library>] [OBJECTS_VAR <var>]
#                       [FIPS_MODULE [STATIC_MODULE | COFF_SECTIONS <coff_sections>]])
#
# Adds a custom command producing OUTPUT from rustc's object for the crate
# (--emit=obj), built with each of CFGS set as a Rust cfg. After fat LTO, with
# one codegen unit, that object holds the code the crate uses from core, and
# only the crate's exported functions are global, so none of Rust's own
# symbols reach libcrypto. The build fails unless those functions are EXPORTS
# and the object refers outside itself only to IMPORTS, the C runtime
# functions and linker symbols below, and a FIPS module's markers
# (cmake/rust_crate_object_fold.cmake). With BORINGSSL_PREFIX, EXPORTS and
# IMPORTS carry the prefix in both the Rust and the C code. Use OUTPUT as a
# source file of a target in the same directory.
#
# libcrypto doesn't export EXPORTS, which rustc gives default visibility. C
# declares them hidden (crypto/rust/fipsmodule/internal.h), which on ELF
# makes them hidden in any shared object, and Windows exports only functions
# marked for export. A Mach-O symbol's visibility comes from its definition
# alone, so on Apple a partial link hides them.
#
# ASM names an object library of the crate's own copy of its assembly. Where
# a partial link makes OUTPUT, the copy goes into OUTPUT. OBJECTS_VAR lists
# OUTPUT and, where the copy is an object of its own, the copy.
#
# With FIPS_MODULE, OUTPUT is a FIPS module of its own: the crate gets the
# awslc_fips cfg, and its code and constants and the copy's go in one region,
# which shared FIPS builds hash in the final library. On ELF a partial link
# with bcm-rust.lds makes the region, as fips_shared.lds does for bcm.o, on
# Apple a partial link renames sections, and on COFF COFF_SECTIONS does. With
# STATIC_MODULE, OUTPUT goes through the static FIPS module's steps instead
# (crypto/fipsmodule/CMakeLists.txt). Those take the copy separately, and
# `bcm_static_symbols -redirect` needs EXPORTS hidden in the object itself:
# rustc can't do that on stable, so a partial link with a stub of .hidden
# directives does.
function(cargo_add_rust_object)
  cmake_parse_arguments(arg "FIPS_MODULE;STATIC_MODULE" "OUTPUT;MANIFEST_PATH;ASM;OBJECTS_VAR;COFF_SECTIONS"
                        "CFGS;EXPORTS;IMPORTS" ${ARGN})
  get_filename_component(crate_dir "${arg_MANIFEST_PATH}" DIRECTORY)
  file(GLOB_RECURSE rust_sources "${crate_dir}/*.rs" "${crate_dir}/Cargo.toml" "${crate_dir}/Cargo.lock")
  file(STRINGS "${arg_MANIFEST_PATH}" package_name REGEX "^name = \"[^\"]+\"" LIMIT_COUNT 1)
  string(REGEX REPLACE "^name = \"([^\"]+)\".*" "\\1" package_name "${package_name}")

  set(target_dir "${AWSLC_BINARY_DIR}/cargo${RUST_CONFIG_DIR}")
  set(cargo_target_args "")
  if(RUST_CARGO_TARGET)
    set(cargo_target_args --target "${RUST_CARGO_TARGET}")
  endif()

  # Debug (or no build type) gets Rust's debug settings, anything else Release's.
  string(TOLOWER "${CMAKE_BUILD_TYPE}" build_type_lower)
  if(CMAKE_CONFIGURATION_TYPES)
    set(is_debug "$<CONFIG:Debug>")
  elseif(build_type_lower MATCHES "^(debug)?$")
    set(is_debug 1)
  else()
    set(is_debug 0)
  endif()
  # Debug uses opt-level 2. Below it, core's unwinding code stays in the
  # object and refers to rust_eh_personality, which only Rust's std defines.
  set(rust_opt "$<${is_debug}:2>$<$<NOT:${is_debug}>:3>")
  set(rust_debug "$<${is_debug}:true>$<$<NOT:${is_debug}>:false>")

  # Forced settings. --config outranks Cargo.toml and config files.
  set(P "profile.release")
  set(forced_config
    --config "${P}.opt-level=${rust_opt}"
    --config "${P}.lto=\"fat\""
    --config "${P}.codegen-units=1"
    --config "${P}.panic=\"abort\""
    --config "${P}.debug=${rust_debug}"
    --config "${P}.debug-assertions=${rust_debug}"
    --config "${P}.overflow-checks=${rust_debug}"
    --config "${P}.incremental=false"
    --config "build.rustc-wrapper=\"\""
    --config "build.rustc-workspace-wrapper=\"\"")
  set(rustflags ${RUST_FLAGS})
  foreach(cfg IN LISTS arg_CFGS)
    list(APPEND rustflags "--cfg=${cfg}")
  endforeach()
  if(arg_FIPS_MODULE)
    list(APPEND rustflags --cfg=awslc_fips)
  endif()
  # On ELF, rustc calls the functions it doesn't define through the GOT under
  # full RELRO, its default, and directly under partial RELRO, as C does.
  # Static FIPS builds reject a GOT reference in module code
  # (crypto/rust/fipsmodule/src/fips.rs). rustc doesn't link here, so this
  # changes only the calls. Calls LLVM inserts, such as memcpy, still go
  # through the GOT under fat LTO.
  if(NOT APPLE AND NOT WIN32 AND NOT rust_triple MATCHES "^wasm")
    list(APPEND rustflags -Crelro-level=partial)
  endif()
  # src/lib.rs prefixes its exports with the prefix the C code gets from
  # boringssl_prefix_symbols.h.
  rust_symbol_prefix(symbol_prefix)
  if(symbol_prefix)
    list(APPEND rustflags --cfg=awslc_prefix)
  endif()
  # One codegen unit after fat LTO, so one object.
  get_filename_component(output_dir "${arg_OUTPUT}" DIRECTORY)
  get_filename_component(output_name "${arg_OUTPUT}" NAME_WE)
  set(crate_obj "${output_dir}/${output_name}_rustc${CMAKE_C_OUTPUT_EXTENSION}")
  list(APPEND rustflags "--emit=obj=${crate_obj}")
  # The rustflags go to rustc as `cargo rustc` arguments, not in
  # CARGO_ENCODED_RUSTFLAGS: its 0x1f separator can't be written into a Visual
  # Studio project, which is XML. An empty CARGO_ENCODED_RUSTFLAGS still
  # outranks RUSTFLAGS and config-file rustflags, so none of those reach rustc.
  # RUSTC and RUSTC_WRAPPER env vars are read by Cargo directly, so pin them too.
  set(cargo_env ${CMAKE_COMMAND} -E env
    "RUSTC=${RUSTC_EXECUTABLE}"
    "RUSTC_WRAPPER="
    "RUSTC_WORKSPACE_WRAPPER="
    "CARGO_ENCODED_RUSTFLAGS="
    "BORINGSSL_PREFIX=${symbol_prefix}"
    --unset=RUSTFLAGS)
  if(APPLE)
    # rustc reads the deployment target from the environment. Match the C code.
    if(IOS)
      set(deployment_var IPHONEOS_DEPLOYMENT_TARGET)
    else()
      set(deployment_var MACOSX_DEPLOYMENT_TARGET)
    endif()
    if(CMAKE_OSX_DEPLOYMENT_TARGET)
      list(APPEND cargo_env "${deployment_var}=${CMAKE_OSX_DEPLOYMENT_TARGET}")
    else()
      list(APPEND cargo_env "--unset=${deployment_var}")
    endif()
  endif()

  rust_object_symbols(export_syms ${arg_EXPORTS})
  set(exports_file "${CMAKE_CURRENT_BINARY_DIR}/rust_exports.txt")
  string(REPLACE ";" "\n" exports_text "${export_syms}")
  file(WRITE "${exports_file}" "${exports_text}\n")

  # What the crate's object may refer to outside itself, besides IMPORTS:
  #  - C library functions. LLVM calls the memory functions for copies,
  #    comparisons and zeroing, and the panic handler calls abort. C's own
  #    objects call them too.
  #  - Symbols the linker defines: the GOT (i686), the TOC (ppc64), and
  #    wasm-ld's stack pointer, memory base and function table.
  #  - The personality routine 32-bit Arm's unwind tables name, from the C
  #    toolchain's runtime, as for C's objects.
  # Nothing from Rust's own runtime, compiler_builtins, which fat LTO doesn't
  # take in: a helper it would provide fails this check instead of the link.
  rust_object_symbols(allowed ${arg_IMPORTS})
  foreach(sym abort memcpy memmove memset memcmp bcmp bzero __bzero __aeabi_unwind_cpp_pr0)
    if(APPLE)
      set(sym "_${sym}")
    endif()
    list(APPEND allowed "${sym}")
  endforeach()
  list(APPEND allowed _GLOBAL_OFFSET_TABLE_ .TOC.
       __stack_pointer __memory_base __table_base __indirect_function_table)
  # A FIPS module's markers. Apple's linker defines the region's bounds, and
  # in static FIPS builds bcm_static_symbols and fips_static.lds define the
  # markers and the hash. On COFF the crate defines the bounds as globals.
  set(markers "")
  if(arg_STATIC_MODULE)
    list(APPEND allowed BORINGSSL_bcm_text_start BORINGSSL_bcm_text_end BORINGSSL_bcm_text_hash)
  elseif(arg_FIPS_MODULE AND APPLE)
    list(APPEND allowed "section$start$__TEXT$__bcm_rust" "section$end$__TEXT$__bcm_rust")
  elseif(arg_FIPS_MODULE AND WIN32)
    set(markers BORINGSSL_bcm_rust_text_start BORINGSSL_bcm_rust_text_end)
  endif()
  set(globals_file "${CMAKE_CURRENT_BINARY_DIR}/${output_name}_globals.txt")
  set(globals ${export_syms} ${markers})
  string(REPLACE ";" "\n" globals_text "${globals}")
  file(WRITE "${globals_file}" "${globals_text}\n")
  set(allowed_file "${CMAKE_CURRENT_BINARY_DIR}/${output_name}_allowed.txt")
  string(REPLACE ";" "\n" allowed_text "${allowed}")
  file(WRITE "${allowed_file}" "${allowed_text}\n")
  set(check_args "-DNM=${RUST_NM}" "-DOBJECT=${crate_obj}" "-DGLOBALS_FILE=${globals_file}"
    "-DALLOWED_FILE=${allowed_file}")
  set(check COMMAND ${CMAKE_COMMAND} ${check_args}
    -P "${AWSLC_SOURCE_DIR}/cmake/rust_crate_object_fold.cmake")

  # The partial links run through the driver CMake links C programs with,
  # which tells the linker the target: with only objects as input, lld 14
  # needs -m and Apple's ld -arch and -platform_version. zig's Apple toolchain
  # file sets /usr/bin/cc as that driver.
  string(REGEX MATCH "^[^ ]+" link_driver "${CMAKE_C_LINK_EXECUTABLE}")
  if(NOT link_driver OR link_driver MATCHES "^<")
    set(link_driver "${CMAKE_C_COMPILER}")
  endif()
  set(partial_link ${link_driver} -r -nostdlib ${RUST_LINK_C_FLAGS})
  # Where no partial link takes the copy in, libcrypto takes it as
  # <OUTPUT>-asm. Under its source's name, libcrypto.a would hold two members
  # of that name, C's and the copy, and tools that read the archive by member
  # name, such as util/read_symbols.go, would see only one of them.
  set(asm_objects "")
  set(asm_output "")
  set(fold_depends "")
  if(arg_ASM)
    set(asm_objects "$<TARGET_OBJECTS:${arg_ASM}>")
    set(asm_output "${output_dir}/${output_name}-asm${CMAKE_C_OUTPUT_EXTENSION}")
    set(fold_depends ${arg_ASM} "${asm_objects}")
  endif()
  set(objects "${arg_OUTPUT}")
  set(outputs "${arg_OUTPUT}")
  if(arg_ASM AND NOT (APPLE OR arg_STATIC_MODULE OR (arg_FIPS_MODULE AND NOT RUST_COFF)))
    list(APPEND objects "${asm_output}")
    list(APPEND outputs "${asm_output}")
  endif()
  if(arg_STATIC_MODULE)
    # clang before 10 leaves out of the stub's object a symbol that only a
    # .hidden directive names, so the stub also refers to each export, from a
    # section the objcopy removes. Without the note, the linker would give the
    # stub an executable stack.
    set(hidden_stub "${CMAKE_CURRENT_BINARY_DIR}/rust_exports_hidden.s")
    string(REPLACE ";" "\n.hidden " hidden_text "${export_syms}")
    string(REPLACE ";" "\n.long " refs_text "${export_syms}")
    file(WRITE "${hidden_stub}" ".hidden ${hidden_text}\n"
         ".section .awslc_hidden_refs,\"\",%progbits\n.long ${refs_text}\n"
         ".section .note.GNU-stack,\"\",%progbits\n")
    set(hidden_obj "${output_dir}/${output_name}_hidden.o")
    set(fold_commands
      ${check}
      COMMAND ${partial_link} -o "${hidden_obj}" "${hidden_stub}" "${crate_obj}"
      COMMAND ${CMAKE_OBJCOPY} --remove-section=.awslc_hidden_refs "${hidden_obj}" "${arg_OUTPUT}")
  elseif(APPLE)
    # Same -arch, -platform_version and SDK as the C code. The exports become
    # private externs, Mach-O's hidden. Apple's compilers call aarch64 arm64.
    string(REPLACE aarch64 arm64 osx_arch "${CMAKE_SYSTEM_PROCESSOR}")
    list(APPEND partial_link -arch ${osx_arch})
    if(CMAKE_OSX_SYSROOT)
      list(APPEND partial_link -isysroot "${CMAKE_OSX_SYSROOT}")
    endif()
    if(CMAKE_OSX_DEPLOYMENT_TARGET)
      list(APPEND partial_link "${CMAKE_C_OSX_DEPLOYMENT_TARGET_FLAG}${CMAKE_OSX_DEPLOYMENT_TARGET}")
    endif()
    # A FIPS module's code and constants go in one section, the module region,
    # as bcm-rust.lds does on ELF. These are all the sections ld64 puts code
    # and constants in, not only the ones rustc and the assembly use today: one
    # left out would stay outside the region without failing the build. A
    # constant that needs a rebase can't move into __TEXT, so it fails the link.
    set(module_args "")
    if(arg_FIPS_MODULE)
      foreach(section __TEXT,__text __TEXT,__const __TEXT,__literal4 __TEXT,__literal8
                      __TEXT,__literal16 __TEXT,__cstring __DATA,__const)
        list(APPEND module_args "-Wl,-rename_section,${section},__TEXT,__bcm_rust")
      endforeach()
    endif()
    set(fold_commands
      ${check}
      COMMAND ${partial_link} -Wl,-keep_private_externs "-Wl,-unexported_symbols_list,${exports_file}"
        ${module_args} -o "${arg_OUTPUT}" "${crate_obj}" ${asm_objects})
  elseif(arg_FIPS_MODULE AND RUST_COFF)
    set(asm_args "")
    if(arg_ASM)
      set(asm_args "-DASM_OBJECT=${asm_objects}" "-DASM_OUTPUT=${asm_output}")
    endif()
    list(APPEND fold_depends ${arg_COFF_SECTIONS})
    set(fold_commands
      COMMAND ${CMAKE_COMMAND} ${check_args} "-DOUTPUT=${arg_OUTPUT}"
        "-DLLVM_OBJCOPY=${RUST_LLVM_OBJCOPY}" "-DCOFF_SECTIONS=${arg_COFF_SECTIONS}" ${asm_args}
        -P "${AWSLC_SOURCE_DIR}/cmake/rust_crate_object_fold.cmake")
  elseif(arg_FIPS_MODULE)
    list(APPEND fold_depends "${crate_dir}/bcm-rust.lds")
    set(fold_commands
      ${check}
      COMMAND ${partial_link} "-Wl,-T,${crate_dir}/bcm-rust.lds" -o "${arg_OUTPUT}"
        "${crate_obj}" ${asm_objects})
  else()
    set(fold_commands
      ${check}
      COMMAND ${CMAKE_COMMAND} -E copy "${crate_obj}" "${arg_OUTPUT}")
    if(arg_ASM)
      list(APPEND fold_commands COMMAND ${CMAKE_COMMAND} -E copy "${asm_objects}" "${asm_output}")
    endif()
  endif()

  # Cargo doesn't track the object, so a fresh crate would leave it missing or
  # stale. Cleaning the crate first makes rustc write it each time the sources
  # change.
  add_custom_command(
    OUTPUT ${outputs}
    COMMAND ${CMAKE_COMMAND} -E make_directory "${output_dir}"
    COMMAND ${cargo_env} ${CARGO_EXECUTABLE} clean -p "${package_name}"
      --manifest-path "${arg_MANIFEST_PATH}" --target-dir "${target_dir}"
      --release ${cargo_target_args}
    COMMAND ${cargo_env} ${CARGO_EXECUTABLE} rustc --lib
      --locked --offline
      --manifest-path "${arg_MANIFEST_PATH}"
      --target-dir "${target_dir}"
      --release
      ${cargo_target_args}
      ${forced_config}
      -- ${rustflags}
    ${fold_commands}
    DEPENDS ${rust_sources} "${AWSLC_SOURCE_DIR}/cmake/rust_crate_object_fold.cmake"
      ${fold_depends}
    COMMENT "Building Rust crate ${package_name} into ${output_name}"
    USES_TERMINAL
    VERBATIM)
  if(arg_OBJECTS_VAR)
    set(${arg_OBJECTS_VAR} ${objects} PARENT_SCOPE)
  endif()
endfunction()
