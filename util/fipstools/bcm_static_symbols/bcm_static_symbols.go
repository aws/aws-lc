// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

// bcm_static_symbols implements the symbol-level half of the static FIPS
// module build. It replaces delocate: rather than rewriting the compiler's
// textual assembly, the module is compiled normally (with hidden visibility,
// see crypto/fipsmodule/awslc_bcm_visibility.h), partially linked with
// crypto/fipsmodule/fips_static.lds, and this tool only inspects ELF symbol and
// relocation tables.
//
// The invariant the static build must satisfy is that every relocation inside
// the hashed region (BORINGSSL_bcm_text_start to BORINGSSL_bcm_text_end) is
// link-independent: it must resolve to a location inside the module's single
// output .text section, so that its value is the same in every final link and
// can be computed, and hashed, when the module is built.
//
// The tool has two modes.
//
// -redirect inspects the archive of module objects before the partial link. For
// every symbol that the hashed code references but the module does not define
// (calls out to libc, OPENSSL_malloc, ERR_put_error, ...) it emits a small
// redirector stub into the unhashed .text.awslc_bcm_support section, and an
// objcopy --redefine-syms list that points the module at the stub. The stub's
// own jump to the real target is link-dependent, but it is outside of the hash.
// The mode fails if the hashed code references data outside of the module, uses
// the GOT, or contains absolute or TLS relocations: those cannot be fixed by a
// redirector and must be fixed in the source.
//
// -verify inspects the partially-linked module and fails unless every
// relocation inside the hashed region targets the module's own .text section.
// It also emits definitions for the module's undefined symbols so that a
// throwaway executable can be linked from the module, from which inject_hash
// reads the relocated module bytes.
package main

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"sort"
	"strings"

	"github.com/aws/aws-lc/util/ar"
	"github.com/aws/aws-lc/util/fipstools/fipscommon"
)

const (
	// supportSection holds code that is part of bcm.o but outside of the
	// hashed region: redirector stubs, BSS accessors and the stubs emitted by
	// AWSLC_LEAQ_OPENSSL_IA32CAP_P.
	supportSection = ".text.awslc_bcm_support"
	// hashSection holds the expected integrity hash. It is placed after
	// BORINGSSL_bcm_text_end.
	hashSection = ".awslc_bcm_hash"
	// redirectorPrefix is prepended to the name of each out-of-module symbol to
	// name its redirector stub.
	redirectorPrefix = "AWSLC_bcm_redirector_"
	textStartSymbol  = "BORINGSSL_bcm_text_start"
	textEndSymbol    = "BORINGSSL_bcm_text_end"
	textHashSymbol   = "BORINGSSL_bcm_text_hash"
	bssGetSuffix     = "_bss_get"
	bssGetImplSuffix = "_bss_get_impl"
)

// symTypeGNUIFunc is elf.STT_GNU_IFUNC, which Go 1.22's debug/elf doesn't
// have. go.mod allows Go 1.20.
const symTypeGNUIFunc = elf.SymType(10)

// knownDataSymbols are data symbols that the C library or the toolchain define.
// They are not visible in the objects passed with -extern-objects but must
// never be redirected.
var knownDataSymbols = map[string]bool{
	"stdin": true, "stdout": true, "stderr": true, "environ": true,
	"__environ": true, "errno": true, "optarg": true, "optind": true,
	"_GLOBAL_OFFSET_TABLE_": true, "__dso_handle": true,
}

func isMarker(name string) bool {
	return name == textStartSymbol || name == textEndSymbol || name == textHashSymbol
}

// isHashedSection returns whether input section |name| ends up inside the
// hashed region of the module. This must match fips_static.lds.
func isHashedSection(name string) bool {
	if name == supportSection {
		return false
	}
	return name == ".text" || strings.HasPrefix(name, ".text.") ||
		name == ".rodata" || strings.HasPrefix(name, ".rodata.")
}

// isModuleTextSection returns whether input section |name| is placed in the
// output .text section of the module, inside or outside of the hashed region.
func isModuleTextSection(name string) bool {
	return isHashedSection(name) || name == supportSection || name == hashSection
}

type object struct {
	name    string
	file    *elf.File
	symbols []elf.Symbol
}

type reloc struct {
	offset  uint64
	typ     uint32
	sym     *elf.Symbol // nil for symbol index zero.
	addend  int64
	section *elf.Section // The section the relocation applies to.
}

func openObject(name string, contents []byte) (*object, error) {
	f, err := elf.NewFile(bytes.NewReader(contents))
	if err != nil {
		return nil, fmt.Errorf("%s: %s", name, err)
	}
	if f.Class != elf.ELFCLASS64 || f.Data != elf.ELFDATA2LSB {
		return nil, fmt.Errorf("%s: only 64-bit little-endian ELF objects are supported", name)
	}
	if f.Machine != elf.EM_X86_64 && f.Machine != elf.EM_AARCH64 {
		return nil, fmt.Errorf("%s: unsupported machine %s; the static FIPS module supports x86_64 and aarch64", name, f.Machine)
	}
	syms, err := f.Symbols()
	if err != nil && !errors.Is(err, elf.ErrNoSymbols) {
		return nil, fmt.Errorf("%s: %s", name, err)
	}
	return &object{name: name, file: f, symbols: syms}, nil
}

// readObjects reads |path|, which is either an ELF object or an archive of
// them.
func readObjects(path string) ([]*object, error) {
	contents, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	if !bytes.HasPrefix(contents, []byte("!<arch>\n")) {
		obj, err := openObject(path, contents)
		if err != nil {
			return nil, err
		}
		return []*object{obj}, nil
	}
	members, err := ar.ParseAR(bytes.NewReader(contents))
	if err != nil {
		return nil, fmt.Errorf("%s: %s", path, err)
	}
	var names []string
	for name := range members {
		names = append(names, name)
	}
	sort.Strings(names)
	var objs []*object
	for _, name := range names {
		obj, err := openObject(path+"("+name+")", members[name])
		if err != nil {
			return nil, err
		}
		objs = append(objs, obj)
	}
	return objs, nil
}

// relocations returns the relocations of every SHT_RELA section of |obj|.
func (obj *object) relocations() ([]reloc, error) {
	var ret []reloc
	for _, sec := range obj.file.Sections {
		if sec.Type == elf.SHT_REL {
			return nil, fmt.Errorf("%s: unexpected SHT_REL section %q", obj.name, sec.Name)
		}
		if sec.Type != elf.SHT_RELA {
			continue
		}
		if int(sec.Info) >= len(obj.file.Sections) {
			return nil, fmt.Errorf("%s: relocation section %q has invalid target", obj.name, sec.Name)
		}
		target := obj.file.Sections[sec.Info]
		data, err := sec.Data()
		if err != nil {
			return nil, fmt.Errorf("%s: %s", obj.name, err)
		}
		r := bytes.NewReader(data)
		for {
			var rela elf.Rela64
			if err := binary.Read(r, binary.LittleEndian, &rela); err == io.EOF {
				break
			} else if err != nil {
				return nil, fmt.Errorf("%s: reading %q: %s", obj.name, sec.Name, err)
			}
			symIdx := elf.R_SYM64(rela.Info)
			var sym *elf.Symbol
			if symIdx != 0 {
				if int(symIdx) > len(obj.symbols) {
					return nil, fmt.Errorf("%s: relocation references invalid symbol %d", obj.name, symIdx)
				}
				sym = &obj.symbols[symIdx-1]
			}
			ret = append(ret, reloc{
				offset:  rela.Off,
				typ:     elf.R_TYPE64(rela.Info),
				sym:     sym,
				addend:  rela.Addend,
				section: target,
			})
		}
	}
	return ret, nil
}

// sectionName returns the name of the section that |sym| is defined in, or the
// empty string if it is not defined in a regular section.
func (obj *object) sectionName(sym *elf.Symbol) string {
	if sym.Section == elf.SHN_UNDEF || sym.Section >= elf.SHN_LORESERVE ||
		int(sym.Section) >= len(obj.file.Sections) {
		return ""
	}
	return obj.file.Sections[sym.Section].Name
}

func relocName(machine elf.Machine, typ uint32) string {
	if machine == elf.EM_X86_64 {
		return elf.R_X86_64(typ).String()
	}
	return elf.R_AARCH64(typ).String()
}

type relocKind int

const (
	// relocBranch is a direct call or jump.
	relocBranch relocKind = iota
	// relocAddress materialises the address of its target PC-relatively.
	relocAddress
	// relocLoad loads from or stores to its target, i.e. its target is data.
	relocLoad
	// relocPCRel is any other PC-relative relocation, for example the
	// difference between two labels in a jump table.
	relocPCRel
	// relocForbidden is never link-independent: GOT, TLS and absolute
	// relocations.
	relocForbidden
)

// classify returns the kind of relocation |r|, which applies to |data|, the
// contents of the section the relocation applies to.
func classify(machine elf.Machine, r *reloc, data []byte) relocKind {
	if machine == elf.EM_X86_64 {
		switch elf.R_X86_64(r.typ) {
		case elf.R_X86_64_PLT32:
			return relocBranch
		case elf.R_X86_64_PC32:
			// A RIP-relative operand. Distinguish `lea sym(%rip)`, which takes
			// the address, and branches from memory accesses. The opcode
			// precedes the ModR/M byte, which precedes the displacement. This
			// does not need to be perfect: relocLoad only adds a diagnostic
			// for out-of-module targets, and those are rejected unless they
			// are known to be functions.
			if r.offset >= 2 && r.offset <= uint64(len(data)) {
				opcode, modrm := data[r.offset-2], data[r.offset-1]
				if opcode == 0x8d && modrm&0xc7 == 0x05 {
					return relocAddress
				}
				if modrm&0xc7 == 0x05 {
					return relocLoad
				}
				if modrm == 0xe8 || modrm == 0xe9 {
					// call/jmp rel32: the "ModR/M" byte is the opcode.
					return relocBranch
				}
			}
			return relocPCRel
		case elf.R_X86_64_PC64:
			return relocPCRel
		}
		return relocForbidden
	}

	switch elf.R_AARCH64(r.typ) {
	case elf.R_AARCH64_CALL26, elf.R_AARCH64_JUMP26, elf.R_AARCH64_CONDBR19,
		elf.R_AARCH64_TSTBR14:
		return relocBranch
	case elf.R_AARCH64_ADR_PREL_PG_HI21, elf.R_AARCH64_ADR_PREL_PG_HI21_NC,
		elf.R_AARCH64_ADD_ABS_LO12_NC, elf.R_AARCH64_ADR_PREL_LO21:
		return relocAddress
	case elf.R_AARCH64_LDST8_ABS_LO12_NC, elf.R_AARCH64_LDST16_ABS_LO12_NC,
		elf.R_AARCH64_LDST32_ABS_LO12_NC, elf.R_AARCH64_LDST64_ABS_LO12_NC,
		elf.R_AARCH64_LDST128_ABS_LO12_NC, elf.R_AARCH64_LD_PREL_LO19:
		return relocLoad
	case elf.R_AARCH64_PREL32, elf.R_AARCH64_PREL64, elf.R_AARCH64_PREL16:
		return relocPCRel
	}
	return relocForbidden
}

// externTypes returns the type of every symbol defined in |paths|, which are
// the objects linked alongside the module.
func externTypes(paths []string) (map[string]elf.SymType, error) {
	types := make(map[string]elf.SymType)
	for _, path := range paths {
		objs, err := readObjects(path)
		if err != nil {
			return nil, err
		}
		for _, obj := range objs {
			for _, sym := range obj.symbols {
				if sym.Section == elf.SHN_UNDEF || elf.ST_BIND(sym.Info) == elf.STB_LOCAL {
					continue
				}
				types[sym.Name] = elf.ST_TYPE(sym.Info)
			}
		}
	}
	return types, nil
}

func readResponseFile(path string) ([]string, error) {
	contents, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var ret []string
	for _, line := range strings.Split(string(contents), "\n") {
		line = strings.Trim(strings.TrimSpace(line), "\"")
		if len(line) > 0 {
			ret = append(ret, line)
		}
	}
	return ret, nil
}

type errorList []string

func (e *errorList) add(format string, args ...interface{}) {
	*e = append(*e, fmt.Sprintf(format, args...))
}

func (e errorList) err() error {
	if len(e) == 0 {
		return nil
	}
	sort.Strings(e)
	// Deduplicate.
	var out []string
	for i, s := range e {
		if i == 0 || s != e[i-1] {
			out = append(out, s)
		}
	}
	const max = 50
	msg := strings.Join(out, "\n")
	if len(out) > max {
		msg = strings.Join(out[:max], "\n") + fmt.Sprintf("\n... and %d more", len(out)-max)
	}
	return errors.New(msg)
}

// bssGetImpl returns the module's definition of the accessor that |target|, a
// DEFINE_BSS_GET accessor the module calls, redirects to, or "" if there is
// none. That is |target|_impl, or in a BORINGSSL_PREFIX build
// <prefix>_|target|_impl: the prefix headers rename the definition, which the
// symbol list names, but not the accessor the module calls, which nothing
// defines. A name can end in another accessor's name, so of several
// candidates it takes the one whose prefix the most module symbols share.
func bssGetImpl(defined map[string]string, target string) (string, error) {
	impl := target + "_impl"
	if _, ok := defined[impl]; ok {
		return impl, nil
	}
	best, bestCount, tie := "", 0, false
	for name := range defined {
		if !strings.HasSuffix(name, "_"+impl) {
			continue
		}
		prefix := strings.TrimSuffix(name, impl)
		count := 0
		for other := range defined {
			if strings.HasPrefix(other, prefix) {
				count++
			}
		}
		switch {
		case count > bestCount:
			best, bestCount, tie = name, count, false
		case count == bestCount:
			tie = true
		}
	}
	if tie {
		return "", fmt.Errorf("can't tell which accessor %q redirects to", target)
	}
	return best, nil
}

func doRedirect(inPath, asmPath, symsPath, externRSP string) error {
	objs, err := readObjects(inPath)
	if err != nil {
		return err
	}
	machine := objs[0].file.Machine

	var externPaths []string
	if len(externRSP) > 0 {
		if externPaths, err = readResponseFile(externRSP); err != nil {
			return err
		}
	}
	extern, err := externTypes(externPaths)
	if err != nil {
		return err
	}

	var errs errorList

	// Collect the module's global symbol definitions.
	defined := make(map[string]string)
	for _, obj := range objs {
		if obj.file.Machine != machine {
			return fmt.Errorf("%s: mixed machine types", obj.name)
		}
		for _, sec := range obj.file.Sections {
			if sec.Flags&elf.SHF_ALLOC == 0 || sec.Size == 0 {
				continue
			}
			switch {
			case sec.Type == elf.SHT_NOBITS && (sec.Name == ".bss" || strings.HasPrefix(sec.Name, ".bss.")):
			case sec.Type == elf.SHT_INIT_ARRAY || sec.Type == elf.SHT_FINI_ARRAY:
			case sec.Name == ".eh_frame" || sec.Type == elf.SHT_NOTE:
			case isModuleTextSection(sec.Name):
			default:
				// .data, .data.rel.ro, TLS and anything else: the module may
				// not contain mutable data or data with relocations.
				errs.add("%s: unsupported section %q in the FIPS module; the module may not contain initialised mutable data, pointer-containing constants or thread-locals", obj.name, sec.Name)
			}
			if sec.Flags&elf.SHF_GROUP != 0 && isModuleTextSection(sec.Name) {
				errs.add("%s: section %q is in a COMDAT group; the FIPS module may not contain vague-linkage definitions", obj.name, sec.Name)
			}
		}
		for i := range obj.symbols {
			sym := &obj.symbols[i]
			bind := elf.ST_BIND(sym.Info)
			if sym.Section == elf.SHN_UNDEF || bind == elf.STB_LOCAL || sym.Name == "" {
				continue
			}
			if bind == elf.STB_WEAK {
				errs.add("%s: weak definition of %q; the FIPS module may not contain weak definitions because they can be replaced at link time", obj.name, sym.Name)
			}
			if vis := elf.ST_VISIBILITY(sym.Other); vis != elf.STV_HIDDEN && vis != elf.STV_PROTECTED {
				errs.add("%s: %q has default visibility; symbols defined in the FIPS module must be hidden or protected so references to them are not preemptable", obj.name, sym.Name)
			}
			if prev, ok := defined[sym.Name]; ok {
				errs.add("duplicate symbol %q defined in %s and %s", sym.Name, prev, obj.name)
			}
			defined[sym.Name] = obj.name
		}
	}

	// Walk every relocation in the hashed sections.
	redirects := make(map[string]string) // symbol -> stub target
	for _, obj := range objs {
		relocs, err := obj.relocations()
		if err != nil {
			return err
		}
		dataCache := make(map[*elf.Section][]byte)
		for i := range relocs {
			r := &relocs[i]
			if !isHashedSection(r.section.Name) {
				continue
			}
			data, ok := dataCache[r.section]
			if !ok {
				if data, err = r.section.Data(); err != nil {
					return err
				}
				dataCache[r.section] = data
			}
			where := fmt.Sprintf("%s: %s+0x%x", obj.name, r.section.Name, r.offset)
			name := relocName(machine, r.typ)
			kind := classify(machine, r, data)
			if r.sym == nil {
				errs.add("%s: %s relocation without a symbol", where, name)
				continue
			}
			target := r.sym.Name
			if kind == relocForbidden {
				errs.add("%s: %s relocation against %q is not link-independent (GOT, TLS and absolute relocations are not allowed in the FIPS module)", where, name, target)
				continue
			}
			if r.sym.Section != elf.SHN_UNDEF {
				// Defined in this object, possibly a section symbol.
				if sec := obj.sectionName(r.sym); !isModuleTextSection(sec) {
					if len(target) == 0 {
						target = sec
					}
					errs.add("%s: %s relocation against %q in section %q; the hashed code may only reference .text and .rodata. Mutable data must be reached through DEFINE_BSS_GET accessors", where, name, target, sec)
				}
				continue
			}
			if isMarker(target) {
				continue
			}
			if _, ok := defined[target]; ok {
				// Defined elsewhere in the module. Check its section below
				// once all objects have been seen.
				continue
			}
			if elf.ST_BIND(r.sym.Info) == elf.STB_WEAK {
				errs.add("%s: reference to weak undefined symbol %q; it may resolve to NULL and cannot be redirected. Reach it through a function outside the module", where, target)
				continue
			}
			isData := knownDataSymbols[target]
			if typ, ok := extern[target]; ok && typ != elf.STT_FUNC && typ != symTypeGNUIFunc {
				isData = true
			}
			if isData || kind == relocLoad {
				errs.add("%s: %s relocation against %q, which is data outside of the FIPS module. Reach it through a function outside of the module", where, name, target)
				continue
			}
			stubTarget := target
			if strings.HasSuffix(target, bssGetSuffix) {
				impl, err := bssGetImpl(defined, target)
				if err != nil {
					errs.add("%s: %s", where, err)
					continue
				}
				if len(impl) > 0 {
					stubTarget = impl
				}
			}
			redirects[target] = stubTarget
		}
	}

	// References to symbols defined in other module objects must also be in
	// the module's text.
	sectionOf := make(map[string]string)
	for _, obj := range objs {
		for i := range obj.symbols {
			sym := &obj.symbols[i]
			if sym.Section != elf.SHN_UNDEF && elf.ST_BIND(sym.Info) != elf.STB_LOCAL {
				sectionOf[sym.Name] = obj.sectionName(sym)
			}
		}
	}
	for _, obj := range objs {
		relocs, err := obj.relocations()
		if err != nil {
			return err
		}
		for i := range relocs {
			r := &relocs[i]
			if !isHashedSection(r.section.Name) || r.sym == nil || r.sym.Section != elf.SHN_UNDEF {
				continue
			}
			if sec, ok := sectionOf[r.sym.Name]; ok && !isModuleTextSection(sec) {
				errs.add("%s: %s+0x%x: reference to %q in section %q; the hashed code may only reference .text and .rodata", obj.name, r.section.Name, r.offset, r.sym.Name, sec)
			}
		}
	}

	if err := errs.err(); err != nil {
		return err
	}

	var names []string
	for name := range redirects {
		names = append(names, name)
	}
	sort.Strings(names)

	var syms, asm bytes.Buffer
	asm.WriteString(`// Generated by util/fipstools/bcm_static_symbols. Do not edit.
//
// Redirector stubs for the static FIPS module. The module's references to
// symbols it does not define are renamed to these stubs, which live in the
// module's output .text section but outside of the hashed region. Each stub
// jumps to the real symbol.

.section .note.GNU-stack, "", %progbits
`)
	fmt.Fprintf(&asm, ".section %s, \"ax\", %%progbits\n", supportSection)
	if machine == elf.EM_AARCH64 {
		// ADRP computes Page(S+A) - Page(P) with 4KiB pages, and the
		// ADD/LDST LO12 relocations use the low 12 bits of the target
		// address. The relocated bytes of the module therefore only match
		// between the sample link and the final link if the module has the
		// same placement modulo 4KiB in both. Force 4KiB alignment of the
		// module's .text, of which this section is the first part.
		asm.WriteString(".p2align 12\n")
	}
	for _, name := range names {
		stub := redirectorPrefix + name
		fmt.Fprintf(&syms, "%s %s\n", name, stub)
		fmt.Fprintf(&asm, "\n.type %s, %%function\n.globl %s\n.hidden %s\n", stub, stub, stub)
		if machine == elf.EM_AARCH64 {
			// BTI c, which is a NOP on cores without BTI. The stub may be
			// the target of an indirect call because the module's
			// references to |name|, including its address, are renamed.
			fmt.Fprintf(&asm, ".p2align 2\n%s:\n.cfi_startproc\n\thint #34\n\tb %s\n.cfi_endproc\n", stub, redirects[name])
		} else {
			// ENDBR64, which is a NOP on CPUs without CET, for the same
			// reason.
			fmt.Fprintf(&asm, ".p2align 4\n%s:\n.cfi_startproc\n\t.byte 0xf3,0x0f,0x1e,0xfa\n\tjmp %s@PLT\n.cfi_endproc\n", stub, redirects[name])
		}
		fmt.Fprintf(&asm, ".size %s, .-%s\n", stub, stub)
	}

	// The expected integrity hash. It is placed after
	// BORINGSSL_bcm_text_end by fips_static.lds and replaced by inject_hash.
	fmt.Fprintf(&asm, "\n.section %s, \"a\", %%progbits\n.p2align 4\n", hashSection)
	fmt.Fprintf(&asm, ".type %s, %%object\n.globl %s\n.hidden %s\n.size %s, %d\n%s:\n",
		textHashSymbol, textHashSymbol, textHashSymbol, textHashSymbol, len(fipscommon.UninitHashValue), textHashSymbol)
	var hexBytes []string
	for _, b := range fipscommon.UninitHashValue {
		hexBytes = append(hexBytes, fmt.Sprintf("0x%02x", b))
	}
	fmt.Fprintf(&asm, "\t.byte %s\n", strings.Join(hexBytes, ","))

	if err := os.WriteFile(asmPath, asm.Bytes(), 0644); err != nil {
		return err
	}
	return os.WriteFile(symsPath, syms.Bytes(), 0644)
}

func doVerify(inPath, defsPath string) error {
	objs, err := readObjects(inPath)
	if err != nil {
		return err
	}
	if len(objs) != 1 {
		return fmt.Errorf("%s: expected a single object", inPath)
	}
	obj := objs[0]
	machine := obj.file.Machine
	var errs errorList

	textIndex := -1
	for i, sec := range obj.file.Sections {
		if sec.Flags&elf.SHF_ALLOC == 0 {
			continue
		}
		if sec.Name == ".text" {
			textIndex = i
			continue
		}
		if sec.Flags&elf.SHF_EXECINSTR != 0 || strings.HasPrefix(sec.Name, ".rodata") ||
			strings.HasPrefix(sec.Name, ".text") || sec.Name == hashSection {
			errs.add("section %q was not merged into .text by the linker script; its contents would escape the integrity check", sec.Name)
		}
		if strings.HasPrefix(sec.Name, ".data") || strings.HasPrefix(sec.Name, ".tdata") || strings.HasPrefix(sec.Name, ".tbss") {
			errs.add("unexpected section %q in the FIPS module", sec.Name)
		}
	}
	if textIndex < 0 {
		return errors.New("no .text section in the FIPS module")
	}

	var start, end, hash *uint64
	for i := range obj.symbols {
		sym := &obj.symbols[i]
		var p **uint64
		switch sym.Name {
		case textStartSymbol:
			p = &start
		case textEndSymbol:
			p = &end
		case textHashSymbol:
			p = &hash
		default:
			continue
		}
		if int(sym.Section) != textIndex {
			return fmt.Errorf("%s is not defined in .text", sym.Name)
		}
		if *p != nil {
			return fmt.Errorf("duplicate %s", sym.Name)
		}
		v := sym.Value
		*p = &v
	}
	if start == nil || end == nil || hash == nil {
		return fmt.Errorf("missing %s, %s or %s", textStartSymbol, textEndSymbol, textHashSymbol)
	}
	if *start > *end {
		return errors.New("module start is after module end")
	}
	if *hash >= *start && *hash < *end {
		return errors.New("the integrity hash is inside the hashed region")
	}

	relocs, err := obj.relocations()
	if err != nil {
		return err
	}
	text := obj.file.Sections[textIndex]
	data, err := text.Data()
	if err != nil {
		return err
	}
	count := 0
	for i := range relocs {
		r := &relocs[i]
		if r.section != text || r.offset < *start || r.offset >= *end {
			continue
		}
		count++
		name := relocName(machine, r.typ)
		if classify(machine, r, data) == relocForbidden {
			errs.add(".text+0x%x: %s relocation is not link-independent", r.offset, name)
			continue
		}
		if r.sym == nil || int(r.sym.Section) != textIndex {
			target := "<none>"
			if r.sym != nil {
				target = r.sym.Name
			}
			errs.add(".text+0x%x: %s relocation against %q, which is not in the module's .text", r.offset, name, target)
		}
	}
	if err := errs.err(); err != nil {
		return err
	}

	// Emit dummy definitions for every undefined symbol so that a sample
	// executable can be linked from the module. Only the module's own,
	// link-independent, relocations matter for the hash, so the values are
	// irrelevant.
	var defs bytes.Buffer
	defs.WriteString("// Generated by util/fipstools/bcm_static_symbols. Do not edit.\n")
	defs.WriteString(".section .note.GNU-stack, \"\", %progbits\n.data\n")
	seen := make(map[string]bool)
	for i := range obj.symbols {
		sym := &obj.symbols[i]
		if sym.Section != elf.SHN_UNDEF || sym.Name == "" || seen[sym.Name] ||
			sym.Name == "_GLOBAL_OFFSET_TABLE_" {
			continue
		}
		seen[sym.Name] = true
		fmt.Fprintf(&defs, ".globl %s\n.hidden %s\n%s:\n", sym.Name, sym.Name, sym.Name)
	}
	defs.WriteString(".quad 0\n")
	fmt.Printf("bcm_static_symbols: %d link-independent relocations in %d bytes of hashed code\n", count, *end-*start)
	return os.WriteFile(defsPath, defs.Bytes(), 0644)
}

func main() {
	redirect := flag.Bool("redirect", false, "Generate redirector stubs and a redefine-syms list for a module archive")
	verify := flag.Bool("verify", false, "Verify a partially-linked module and generate sample-link definitions")
	in := flag.String("in", "", "Input archive (-redirect) or object (-verify)")
	outAsm := flag.String("out-asm", "", "Output assembly for -redirect")
	outSyms := flag.String("out-syms", "", "Output objcopy --redefine-syms file for -redirect")
	externObjects := flag.String("extern-objects", "", "Response file listing the objects linked alongside the module, used to identify data symbols (-redirect)")
	outDefs := flag.String("out-defs", "", "Output assembly with sample-link definitions for -verify")
	flag.Parse()

	var err error
	switch {
	case *redirect && !*verify && len(*in) > 0 && len(*outAsm) > 0 && len(*outSyms) > 0:
		err = doRedirect(*in, *outAsm, *outSyms, *externObjects)
	case *verify && !*redirect && len(*in) > 0 && len(*outDefs) > 0:
		err = doVerify(*in, *outDefs)
	default:
		flag.Usage()
		os.Exit(2)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "bcm_static_symbols: %s\n", err)
		os.Exit(1)
	}
}
