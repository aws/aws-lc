# Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

# Checks rustc's object for the crate, OBJECT, for cargo.cmake, which runs this
# with `cmake -P`. The build fails unless the global symbols OBJECT defines are
# those GLOBALS_FILE lists, and it refers only to those ALLOWED_FILE lists. NM
# is an nm that prints the POSIX format.
#
# With COFF_SECTIONS, a Windows FIPS build, OUTPUT is then OBJECT as a FIPS
# module (crypto/rust/fipsmodule/src/fips.rs). Where ELF has bcm-rust.lds,
# COFF_SECTIONS renames the code and constants of OBJECT and of ASM_OBJECT, the
# crate's copy of its assembly, into one group of sections, which the linker
# sorts by their $ suffix and merges into one section, .bcmrs: the start marker
# in $a, the module in $m and the end marker in $z. ASM_OUTPUT is the copy
# afterwards. The hash goes to .rdata, outside the region. Sections not named
# here, such as .data, .pdata and .xdata, stay outside the region. The crate's
# COMDAT constants get names of their own, so that none folds with an
# identical constant outside the module.
#
# Inputs (-D): NM OBJECT GLOBALS_FILE ALLOWED_FILE, and optionally
# OUTPUT LLVM_OBJCOPY COFF_SECTIONS ASM_OBJECT ASM_OUTPUT

# MSVC names float and vector constants __real@<hex>, __xmm@<hex> and so on,
# in COMDAT sections, exactly as MSVC's C compiler does. MinGW reaches C data
# through a pointer named .refptr.<symbol>, in a COMDAT section, as MinGW's C
# compiler does. Duplicates fold.
set(comdat_constant "^(__(real|xmm|ymm|zmm)@[0-9a-f]+|\\.refptr\\..+)$")

function(run)
  execute_process(COMMAND ${ARGN} RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
  if(NOT rc EQUAL 0)
    string(REPLACE ";" " " cmd "${ARGN}")
    message(FATAL_ERROR "rust crate object check: '${cmd}' failed:\n${out}${err}")
  endif()
  set(run_out "${out}" PARENT_SCOPE)
endfunction()

# The global symbols, one per line: "<symbol> <type> ...". U is undefined, and
# w and v are weak undefined.
run(${NM} -g -P "${OBJECT}")
string(REPLACE "\n" ";" nm_lines "${run_out}")
set(defined_syms "")
set(constants "")
set(undefined "")
foreach(line IN LISTS nm_lines)
  if(line MATCHES "^([^ ]+) ([A-Za-z])")
    set(sym "${CMAKE_MATCH_1}")
    if(CMAKE_MATCH_2 MATCHES "^[Uwv]$")
      list(APPEND undefined "${sym}")
    elseif(sym MATCHES "${comdat_constant}")
      list(APPEND constants "${sym}")
    else()
      list(APPEND defined_syms "${sym}")
    endif()
  endif()
endforeach()

file(STRINGS "${GLOBALS_FILE}" expected)
list(SORT defined_syms)
list(SORT expected)
if(NOT defined_syms STREQUAL expected)
  message(FATAL_ERROR "rust crate object check: ${OBJECT} defines global symbols "
                      "'${defined_syms}', expected only '${expected}'")
endif()
file(STRINGS "${ALLOWED_FILE}" allowed)
foreach(sym IN LISTS undefined)
  list(FIND allowed "${sym}" i)
  if(i EQUAL -1)
    message(FATAL_ERROR "rust crate object check: ${OBJECT} refers to ${sym}, which "
                        "cmake/cargo.cmake doesn't allow (cargo_add_rust_object)")
  endif()
endforeach()

if(NOT COFF_SECTIONS)
  return()
endif()

# Write temporary files and rename them only at the end, so a failed step
# leaves no OUTPUT that a later build would treat as up to date.
set(tmp "${OUTPUT}.tmp")
run(${CMAKE_COMMAND} -E copy "${OBJECT}" "${tmp}")
set(renames "")
foreach(sym IN LISTS constants)
  list(APPEND renames "--redefine-sym=${sym}=${sym}_bcm_rust")
endforeach()
if(renames)
  run(${LLVM_OBJCOPY} ${renames} "${tmp}")
endif()
set(objects "${tmp}")
if(ASM_OBJECT)
  set(asm_tmp "${ASM_OUTPUT}.tmp")
  run(${CMAKE_COMMAND} -E copy "${ASM_OBJECT}" "${asm_tmp}")
  list(APPEND objects "${asm_tmp}")
endif()
foreach(obj IN LISTS objects)
  run("${COFF_SECTIONS}" -o "${obj}" "${obj}"
    ".bcm_rust_text_start=.bcmrs$a,code" ".bcm_rust_text_end=.bcmrs$z,code"
    ".bcm_rust_text_hash=.rdata" ".text*=.bcmrs$m" ".rdata*=.bcmrs$m,code"
    ".rodata*=.bcmrs$m,code")
endforeach()
if(ASM_OBJECT)
  file(RENAME "${asm_tmp}" "${ASM_OUTPUT}")
endif()
file(RENAME "${tmp}" "${OUTPUT}")
