# Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

# Makes rustc's object for the crate, OBJECT, a FIPS module in Windows FIPS
# builds, for cargo.cmake, which runs this with `cmake -P`. OUTPUT is the
# module (crypto/rust/fipsmodule/src/fips.rs). ASM_LIB holds the crate's copy
# of its assembly as one object, and ASM_OUTPUT is that object afterwards.
# Where ELF has bcm-rust.lds, COFF_SECTIONS renames both objects' code and
# constants into one group of sections, which the linker sorts by their $
# suffix and merges into one section, .bcmrs: the start marker in $a, the
# module in $m and the end marker in $z. The hash goes to .rdata, outside the
# region. Sections not named here, such as .data, .pdata and .xdata, stay
# outside the region. The crate's COMDAT constants get names of their own, so
# that none folds with an identical constant outside the module.
#
# Inputs (-D): OBJECT OUTPUT LLVM_NM LLVM_OBJCOPY COFF_SECTIONS, and optionally
# LLVM_AR ASM_LIB ASM_OUTPUT

# MSVC names float and vector constants __real@<hex>, __xmm@<hex> and so on,
# in COMDAT sections, exactly as MSVC's C compiler does. Duplicates fold.
set(comdat_constant "^__(real|xmm|ymm|zmm)@[0-9a-f]+$")

function(run)
  execute_process(COMMAND ${ARGN} RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
  if(NOT rc EQUAL 0)
    string(REPLACE ";" " " cmd "${ARGN}")
    message(FATAL_ERROR "rust crate object fold: '${cmd}' failed:\n${out}${err}")
  endif()
  set(run_out "${out}" PARENT_SCOPE)
endfunction()

# Write temporary files and rename them only at the end, so a failed step
# leaves no OUTPUT that a later build would treat as up to date.
set(tmp "${OUTPUT}.tmp")
run(${CMAKE_COMMAND} -E copy "${OBJECT}" "${tmp}")
run(${LLVM_NM} --extern-only --defined-only --format=just-symbols "${tmp}")
string(REPLACE "\n" ";" symbols "${run_out}")
set(renames "")
foreach(sym IN LISTS symbols)
  if(sym MATCHES "${comdat_constant}")
    list(APPEND renames "--redefine-sym=${sym}=${sym}_bcm_rust")
  endif()
endforeach()
if(renames)
  run(${LLVM_OBJCOPY} ${renames} "${tmp}")
endif()
set(objects "${tmp}")
if(ASM_LIB)
  run(${LLVM_AR} t "${ASM_LIB}")
  string(STRIP "${run_out}" asm_members)
  string(REPLACE "\n" ";" asm_members "${asm_members}")
  list(LENGTH asm_members n)
  if(NOT n EQUAL 1)
    message(FATAL_ERROR "rust crate object fold: ${ASM_LIB} holds ${n} objects, expected one")
  endif()
  set(asm_tmp "${ASM_OUTPUT}.tmp")
  execute_process(COMMAND ${LLVM_AR} p "${ASM_LIB}" "${asm_members}" OUTPUT_FILE "${asm_tmp}"
                  RESULT_VARIABLE rc)
  if(NOT rc EQUAL 0)
    message(FATAL_ERROR "rust crate object fold: can't extract ${asm_members} from ${ASM_LIB}")
  endif()
  list(APPEND objects "${asm_tmp}")
endif()
foreach(obj IN LISTS objects)
  run("${COFF_SECTIONS}" -o "${obj}" "${obj}"
    ".bcm_rust_text_start=.bcmrs$a,code" ".bcm_rust_text_end=.bcmrs$z,code"
    ".bcm_rust_text_hash=.rdata" ".text*=.bcmrs$m" ".rdata*=.bcmrs$m,code"
    ".rodata*=.bcmrs$m,code")
endforeach()
if(ASM_LIB)
  file(RENAME "${asm_tmp}" "${ASM_OUTPUT}")
endif()
file(RENAME "${tmp}" "${OUTPUT}")
