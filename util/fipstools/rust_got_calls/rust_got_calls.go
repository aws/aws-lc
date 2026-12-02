// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// rust_got_calls rewrites the GOT references in rustc's x86_64 object for
// bcm-rust.o into direct ones, before bcm_static_symbols -redirect, which
// rejects GOT relocations in the static FIPS module.
//
// rustc's x86_64 Linux target calls functions it doesn't define through the
// GOT, and fat LTO keeps that for the calls LLVM inserts itself (memcpy,
// memset, bcmp, 128-bit division), even though bcm-rust.o's other calls are
// direct. C's module has none, because awslc_bcm_visibility.h declares every
// function hidden. This tool changes rustc's output to fit the module, so it's
// a small delocator for rustc's output. It's a short-term workaround until
// rustc stops using the GOT for these calls under fat LTO.
//
// It rewrites three instruction forms, the ones a linker writes when it
// relaxes the same relocations against a local symbol, and fails on any other
// GOT relocation:
//
//   - call *sym@GOTPCREL(%rip) becomes addr32 call sym.
//   - jmp *sym@GOTPCREL(%rip) becomes jmp sym; nop.
//   - movq sym@GOTPCREL(%rip), %reg becomes leaq sym(%rip), %reg, for the
//     functions in libcalls only. LLVM loads a libcall's address this way
//     when a function calls it more than once. The same form loads the
//     address of data or of a function, which module code may not take, and
//     those keep failing the build.
package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"flag"
	"fmt"
	"os"
)

// libcalls are the functions LLVM calls on its own, for which a GOT load may
// become a leaq.
var libcalls = map[string]bool{
	"memcpy": true, "memmove": true, "memset": true, "memcmp": true, "bcmp": true,
	"__udivti3": true, "__umodti3": true, "__divti3": true, "__modti3": true,
}

// gotRelocs are the x86_64 relocation types that refer to the GOT.
var gotRelocs = map[elf.R_X86_64]bool{
	elf.R_X86_64_GOT32: true, elf.R_X86_64_GOTPCREL: true, elf.R_X86_64_GOTOFF64: true,
	elf.R_X86_64_GOTPC32: true, elf.R_X86_64_GOT64: true, elf.R_X86_64_GOTPCREL64: true,
	elf.R_X86_64_GOTPC64: true, elf.R_X86_64_GOTPLT64: true, elf.R_X86_64_PLTOFF64: true,
	elf.R_X86_64_GOTPCRELX: true, elf.R_X86_64_REX_GOTPCRELX: true,
	43 /* CODE_4_GOTPCRELX */ : true, 46 /* CODE_5_GOTPCRELX */ : true, 49 /* CODE_6_GOTPCRELX */ : true,
}

// form returns which instruction holds the GOT field at file offset p, at
// offset off in its section: 'c' for call, 'j' for jmp, 'm' for movq, or 0.
func form(buf []byte, p, off uint64, typ elf.R_X86_64) byte {
	if off < 3 {
		return 0
	}
	callJmp := typ == elf.R_X86_64_GOTPCREL || typ == elf.R_X86_64_GOTPCRELX
	switch {
	case callJmp && buf[p-2] == 0xff && buf[p-1] == 0x15:
		return 'c'
	case callJmp && buf[p-2] == 0xff && buf[p-1] == 0x25:
		return 'j'
	case (typ == elf.R_X86_64_GOTPCREL || typ == elf.R_X86_64_REX_GOTPCRELX) &&
		(buf[p-3] == 0x48 || buf[p-3] == 0x4c) && buf[p-2] == 0x8b && buf[p-1]&0xc7 == 0x05:
		return 'm'
	}
	return 0
}

// rewrite patches buf, the bytes of f, in place and returns how many
// relocations it changed.
func rewrite(f *elf.File, buf []byte) (int, error) {
	if f.Machine != elf.EM_X86_64 || f.Class != elf.ELFCLASS64 || f.Type != elf.ET_REL {
		return 0, fmt.Errorf("not an x86_64 relocatable object")
	}
	syms, err := f.Symbols()
	if err != nil {
		return 0, err
	}
	n := 0
	for _, rs := range f.Sections {
		if rs.Type == elf.SHT_REL {
			return n, fmt.Errorf("unexpected SHT_REL section %s", rs.Name)
		}
		if rs.Type != elf.SHT_RELA || int(rs.Info) >= len(f.Sections) {
			continue
		}
		target := f.Sections[rs.Info]
		ents := buf[rs.Offset : rs.Offset+rs.Size]
		for i := 0; i+24 <= len(ents); i += 24 {
			e := ents[i : i+24]
			off, info := binary.LittleEndian.Uint64(e), binary.LittleEndian.Uint64(e[8:])
			addend := int64(binary.LittleEndian.Uint64(e[16:]))
			typ := elf.R_X86_64(info & 0xffffffff)
			if !gotRelocs[typ] {
				continue
			}
			name := "?"
			if s := elf.R_SYM64(info); s > 0 && int(s) <= len(syms) {
				name = syms[s-1].Name
			}
			where := fmt.Sprintf("%s+%#x: %v against %q", target.Name, off, typ, name)
			p := target.Offset + off
			kind := form(buf, p, off, typ)
			if target.Flags&elf.SHF_EXECINSTR == 0 || addend != -4 || kind == 0 ||
				binary.LittleEndian.Uint32(buf[p:]) != 0 {
				return n, fmt.Errorf("%s: not a call, jmp or movq through the GOT", where)
			}
			if kind == 'm' && !libcalls[name] {
				return n, fmt.Errorf("%s: loads an address through the GOT. Module code may take the address only of the crate's private functions, and reads data outside the module through accessors", where)
			}
			// Another relocation inside the instruction would change too.
			for j := 0; j+24 <= len(ents); j += 24 {
				q := binary.LittleEndian.Uint64(ents[j:])
				if j != i && q+3 >= off && q < off+4 {
					return n, fmt.Errorf("%s: overlaps another relocation", where)
				}
			}
			newType := elf.R_X86_64_PLT32
			switch kind {
			case 'c': // addr32 call sym
				buf[p-2], buf[p-1] = 0x67, 0xe8
			case 'j': // jmp sym; nop
				copy(buf[p-2:p+4], []byte{0xe9, 0, 0, 0, 0, 0x90})
				off--
			case 'm': // leaq sym(%rip), %reg
				buf[p-2] = 0x8d
				newType = elf.R_X86_64_PC32
			}
			binary.LittleEndian.PutUint64(e, off)
			binary.LittleEndian.PutUint64(e[8:], info&^0xffffffff|uint64(newType))
			n++
		}
	}
	return n, nil
}

func main() {
	in := flag.String("in", "", "rustc's object")
	out := flag.String("out", "", "Output object")
	flag.Parse()
	if *in == "" || *out == "" {
		flag.Usage()
		os.Exit(2)
	}
	buf, err := os.ReadFile(*in)
	if err == nil {
		var f *elf.File
		if f, err = elf.NewFile(bytes.NewReader(buf)); err == nil {
			if _, err = rewrite(f, buf); err == nil {
				err = os.WriteFile(*out, buf, 0644)
			}
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "rust_got_calls: %s: %s\n", *in, err)
		os.Exit(1)
	}
}
