// Copyright (c) 2017, Google Inc.
// SPDX-License-Identifier: ISC

// inject_hash parses an archive containing a file object file. It finds a FIPS
// module inside that object, calculates its hash and replaces the default hash
// value in the object with the calculated value.
package main

import (
	"bytes"
	"crypto/hmac"
	"crypto/sha256"
	"debug/elf"
	"debug/macho"
	"debug/pe"
	"encoding/binary"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/aws/aws-lc/util/ar"
	"github.com/aws/aws-lc/util/fipstools/fipscommon"
)

func doLinux(objectBytes []byte, isStatic bool) ([]byte, []byte, error) {

	object, err := elf.NewFile(bytes.NewReader(objectBytes))
	if err != nil {
		return nil, nil, errors.New("failed to parse object: " + err.Error())
	}

	// Find the .text and, optionally, .data sections.

	var textSection, rodataSection *elf.Section
	var textSectionIndex, rodataSectionIndex elf.SectionIndex
	for i, section := range object.Sections {
		switch section.Name {
		case ".text":
			textSectionIndex = elf.SectionIndex(i)
			textSection = section
		case ".rodata":
			rodataSectionIndex = elf.SectionIndex(i)
			rodataSection = section
		}
	}

	if textSection == nil {
		return nil, nil, errors.New("failed to find .text section in object")
	}

	// Find the starting and ending symbols for the module.

	var textStart, textEnd, rodataStart, rodataEnd *uint64

	symbols, err := object.Symbols()
	if err != nil {
		return nil, nil, errors.New("failed to parse symbols: " + err.Error())
	}

	for _, symbol := range symbols {
		var base uint64
		switch symbol.Section {
		case textSectionIndex:
			base = textSection.Addr
		case rodataSectionIndex:
			if rodataSection == nil {
				continue
			}
			base = rodataSection.Addr
		default:
			continue
		}

		if isStatic {
			// Static objects appear to have different semantics about whether symbol
			// values are relative to their section or not.
			base = 0
		} else if symbol.Value < base {
			return nil, nil, fmt.Errorf("symbol %q at %x, which is below base of %x", symbol.Name, symbol.Value, base)
		}

		value := symbol.Value - base
		switch symbol.Name {
		case "BORINGSSL_bcm_text_start":
			if textStart != nil {
				return nil, nil, errors.New("duplicate start symbol found")
			}
			textStart = &value
		case "BORINGSSL_bcm_text_end":
			if textEnd != nil {
				return nil, nil, errors.New("duplicate end symbol found")
			}
			textEnd = &value
		case "BORINGSSL_bcm_rodata_start":
			if rodataStart != nil {
				return nil, nil, errors.New("duplicate rodata start symbol found")
			}
			rodataStart = &value
		case "BORINGSSL_bcm_rodata_end":
			if rodataEnd != nil {
				return nil, nil, errors.New("duplicate rodata end symbol found")
			}
			rodataEnd = &value
		default:
			continue
		}
	}

	if textStart == nil || textEnd == nil {
		return nil, nil, errors.New("could not find .text module boundaries in object")
	}

	if (rodataStart == nil) != (rodataSection == nil) {
		return nil, nil, errors.New("rodata start marker inconsistent with rodata section presence")
	}

	if (rodataStart != nil) != (rodataEnd != nil) {
		return nil, nil, errors.New("rodata marker presence inconsistent")
	}

	if max := textSection.Size; *textStart > max || *textStart > *textEnd || *textEnd > max {
		return nil, nil, fmt.Errorf("invalid module .text boundaries: start: %x, end: %x, max: %x", *textStart, *textEnd, max)
	}

	if rodataSection != nil {
		if max := rodataSection.Size; *rodataStart > max || *rodataStart > *rodataEnd || *rodataEnd > max {
			return nil, nil, fmt.Errorf("invalid module .rodata boundaries: start: %x, end: %x, max: %x", *rodataStart, *rodataEnd, max)
		}
	}

	// Extract the module from the .text section and hash it.

	text := textSection.Open()
	if _, err := text.Seek(int64(*textStart), 0); err != nil {
		return nil, nil, errors.New("failed to seek to module start in .text: " + err.Error())
	}
	moduleText := make([]byte, *textEnd-*textStart)
	if _, err := io.ReadFull(text, moduleText); err != nil {
		return nil, nil, errors.New("failed to read .text: " + err.Error())
	}

	// Maybe extract the module's read-only data too
	var moduleROData []byte
	if rodataSection != nil {
		rodata := rodataSection.Open()
		if _, err := rodata.Seek(int64(*rodataStart), 0); err != nil {
			return nil, nil, errors.New("failed to seek to module start in .rodata: " + err.Error())
		}
		moduleROData = make([]byte, *rodataEnd-*rodataStart)
		if _, err := io.ReadFull(rodata, moduleROData); err != nil {
			return nil, nil, errors.New("failed to read .rodata: " + err.Error())
		}
	}

	return moduleText, moduleROData, nil
}

func doAppleOS(objectBytes []byte) ([]byte, []byte, error) {

	object, err := macho.NewFile(bytes.NewReader(objectBytes))
	if err != nil {
		return nil, nil, errors.New("failed to parse object: " + err.Error())
	}

	// Find the __text and, optionally, __const sections.
	// They are both in __TEXT segment and are unique.
	var textSection, rodataSection *macho.Section
	var textSectionIndex, rodataSectionIndex int
	for i, section := range object.Sections {
		if section.Seg == "__TEXT" && section.Name == "__text" {
			textSection = section
			textSectionIndex = i + 1
		}
		if section.Seg == "__TEXT" && section.Name == "__const" {
			rodataSection = section
			rodataSectionIndex = i + 1
		}
	}

	if textSection == nil {
		return nil, nil, errors.New("failed to find __text section in object")
	}

	// Find the starting and ending symbols for the module.
	var textStart, textEnd, rodataStart, rodataEnd *uint64

	symbols := object.Symtab.Syms
	if symbols == nil {
		return nil, nil, errors.New("failed to parse symbols: " + err.Error())
	}

	for _, symbol := range symbols {
		var base uint64
		switch int(symbol.Sect) {
		case textSectionIndex:
			base = textSection.Addr
		case rodataSectionIndex:
			if rodataSection == nil {
				continue
			}
			base = rodataSection.Addr
		default:
			continue
		}

		if symbol.Name != "" && symbol.Name != " " && symbol.Value < base {
			return nil, nil, fmt.Errorf("symbol %q at %x, which is below base of %x\n", symbol.Name, symbol.Value, base)
		}

		// Skip debugging symbols
		//
		// #define	N_STAB	0xe0  /* if any of these bits set, a symbolic debugging entry */
		//
		// "Only symbolic debugging entries have some of the N_STAB bits set and if any of these bits are set then it is
		// a symbolic debugging entry (a stab).  In which case then the values of the n_type field (the entire field)
		// are given in <mach-o/stab.h>"
		//
		// https://github.com/apple-oss-distributions/xnu/blob/main/EXTERNAL_HEADERS/mach-o/nlist.h
		if symbol.Type&0xe0 != 0 {
			continue
		}

		value := symbol.Value - base
		switch symbol.Name {
		case "_BORINGSSL_bcm_text_start":
			if textStart != nil {
				return nil, nil, errors.New("duplicate start symbol found")
			}
			textStart = &value
		case "_BORINGSSL_bcm_text_end":
			if textEnd != nil {
				return nil, nil, errors.New("duplicate end symbol found")
			}
			textEnd = &value
		case "_BORINGSSL_bcm_rodata_start":
			if rodataStart != nil {
				return nil, nil, errors.New("duplicate rodata start symbol found")
			}
			rodataStart = &value
		case "_BORINGSSL_bcm_rodata_end":
			if rodataEnd != nil {
				return nil, nil, errors.New("duplicate rodata end symbol found")
			}
			rodataEnd = &value
		default:
			continue
		}
	}

	if textStart == nil || textEnd == nil {
		return nil, nil, errors.New("could not find .text module boundaries in object")
	}

	if (rodataStart == nil) != (rodataSection == nil) {
		return nil, nil, errors.New("rodata start marker inconsistent with rodata section presence")
	}

	if (rodataStart != nil) != (rodataEnd != nil) {
		return nil, nil, errors.New("rodata marker presence inconsistent")
	}

	if max := textSection.Size; *textStart > max || *textStart > *textEnd || *textEnd > max {
		return nil, nil, fmt.Errorf("invalid module __text boundaries: start: %x, end: %x, max: %x", *textStart, *textEnd, max)
	}

	if rodataSection != nil {
		if max := rodataSection.Size; *rodataStart > max || *rodataStart > *rodataEnd || *rodataEnd > max {
			return nil, nil, fmt.Errorf("invalid module __const boundaries: start: %x, end: %x, max: %x", *rodataStart, *rodataEnd, max)
		}
	}

	// Extract the module from the __text section.
	text := textSection.Open()
	if _, err := text.Seek(int64(*textStart), 0); err != nil {
		return nil, nil, errors.New("failed to seek to module start in __text: " + err.Error())
	}
	moduleText := make([]byte, *textEnd-*textStart)
	if _, err := io.ReadFull(text, moduleText); err != nil {
		return nil, nil, errors.New("failed to read __text: " + err.Error())
	}

	// Maybe extract the module's read-only data too
	var moduleROData []byte
	if rodataSection != nil {
		rodata := rodataSection.Open()
		if _, err := rodata.Seek(int64(*rodataStart), 0); err != nil {
			return nil, nil, errors.New("failed to seek to module start in __const: " + err.Error())
		}
		moduleROData = make([]byte, *rodataEnd-*rodataStart)
		if _, err := io.ReadFull(rodata, moduleROData); err != nil {
			return nil, nil, errors.New("failed to read __const: " + err.Error())
		}
	}

	return moduleText, moduleROData, nil
}

func doWindows(objectBytes []byte, mapPath string) ([]byte, []byte, error) {
	symbolAddrs, err := fipscommon.ParseMapFile(mapPath)
	if err != nil {
		return nil, nil, err
	}

	peInfo, err := fipscommon.ParsePE(objectBytes)
	if err != nil {
		return nil, nil, err
	}

	extractRegion := func(startSym, endSym string) ([]byte, error) {
		startOff, err := peInfo.ResolveSymbolFileOffset(symbolAddrs, startSym)
		if err != nil {
			return nil, err
		}
		endOff, err := peInfo.ResolveSymbolFileOffset(symbolAddrs, endSym)
		if err != nil {
			return nil, err
		}
		if startOff >= endOff || endOff > uint64(len(objectBytes)) {
			return nil, fmt.Errorf("invalid boundaries: start=0x%x end=0x%x filesize=%d", startOff, endOff, len(objectBytes))
		}
		buf := make([]byte, endOff-startOff)
		copy(buf, objectBytes[startOff:endOff])
		return buf, nil
	}

	moduleText, err := extractRegion("BORINGSSL_bcm_text_start", "BORINGSSL_bcm_text_end")
	if err != nil {
		return nil, nil, err
	}

	// The Windows FIPS build is always a shared library (see the `windowsOS`
	// branch of `do` below, which rejects static inputs). In shared builds the
	// runtime integrity check in bcm.c hashes the rodata region in addition
	// to the text region, so the map file must contain both rodata markers.
	// Silently skipping rodata here would produce a hash that disagrees with
	// what the runtime computes and the DLL would fail the power-on self-test.
	_, hasRodataStart := symbolAddrs["BORINGSSL_bcm_rodata_start"]
	_, hasRodataEnd := symbolAddrs["BORINGSSL_bcm_rodata_end"]
	if !hasRodataStart || !hasRodataEnd {
		return nil, nil, errors.New("rodata markers missing from map file; Windows FIPS shared build requires both BORINGSSL_bcm_rodata_start and BORINGSSL_bcm_rodata_end")
	}
	moduleROData, err := extractRegion("BORINGSSL_bcm_rodata_start", "BORINGSSL_bcm_rodata_end")
	if err != nil {
		return nil, nil, err
	}

	return moduleText, moduleROData, nil
}

func doMingw(objectBytes []byte) ([]byte, []byte, error) {
	module, err := fipscommon.FindMingwModule(objectBytes)
	if err != nil {
		return nil, nil, err
	}

	moduleText := module.Text.Bytes(objectBytes)
	regions := []*fipscommon.PERegion{&module.Text}
	var moduleROData []byte
	if module.ROData != nil {
		moduleROData = module.ROData.Bytes(objectBytes)
		regions = append(regions, module.ROData)
	}

	// The runtime integrity check hashes the module as mapped in memory, so,
	// as on every other FIPS target, nothing may rewrite a hashed byte when the
	// image is loaded. MinGW images have two mechanisms that do. The Windows
	// loader applies base relocations (e.g. to .refptr cells emitted when the
	// module is not built with -mcmodel=small), and the MinGW CRT applies
	// runtime pseudo-relocations to references to data that the linker
	// auto-imported from another DLL. Fail the build if either touches the
	// module.
	baseRelocs, err := peBaseRelocations(module.File)
	if err != nil {
		return nil, nil, err
	}
	pseudoRelocs, err := mingwPseudoRelocations(module.File)
	if err != nil {
		return nil, nil, err
	}
	for _, fixups := range []struct {
		kind   string
		relocs []peReloc
	}{
		{"base relocation", baseRelocs},
		{"runtime pseudo-relocation", pseudoRelocs},
	} {
		for _, reloc := range fixups.relocs {
			for _, region := range regions {
				if region.Overlaps(reloc.rva, reloc.width) {
					return nil, nil, fmt.Errorf("%s at RVA 0x%x lies inside the FIPS module %s region [0x%x, 0x%x); the module must be relocation-free", fixups.kind, reloc.rva, region.Section, region.RVA, region.RVA+region.Size)
				}
			}
		}
	}

	return moduleText, moduleROData, nil
}

// peReloc is the location and width of bytes that are rewritten when a PE image
// is loaded.
type peReloc struct {
	rva, width uint64
}

// peBaseRelocations returns the location and width of every base relocation
// in the PE image's base relocation directory.
func peBaseRelocations(object *pe.File) ([]peReloc, error) {
	var dir pe.DataDirectory
	switch oh := object.OptionalHeader.(type) {
	case *pe.OptionalHeader64:
		if oh.NumberOfRvaAndSizes > pe.IMAGE_DIRECTORY_ENTRY_BASERELOC {
			dir = oh.DataDirectory[pe.IMAGE_DIRECTORY_ENTRY_BASERELOC]
		}
	case *pe.OptionalHeader32:
		if oh.NumberOfRvaAndSizes > pe.IMAGE_DIRECTORY_ENTRY_BASERELOC {
			dir = oh.DataDirectory[pe.IMAGE_DIRECTORY_ENTRY_BASERELOC]
		}
	default:
		return nil, errors.New("unsupported or missing PE optional header")
	}
	if dir.Size == 0 {
		return nil, nil
	}

	var table []byte
	for _, section := range object.Sections {
		if dir.VirtualAddress < section.VirtualAddress {
			continue
		}
		offset := uint64(dir.VirtualAddress - section.VirtualAddress)
		if offset >= uint64(section.VirtualSize) {
			continue
		}
		data, err := section.Data()
		if err != nil {
			return nil, errors.New("failed to read base relocation section: " + err.Error())
		}
		if offset+uint64(dir.Size) > uint64(len(data)) {
			return nil, errors.New("base relocation directory extends past its section")
		}
		table = data[offset : offset+uint64(dir.Size)]
		break
	}
	if table == nil {
		return nil, errors.New("base relocation directory is not inside any section")
	}

	// IMAGE_REL_BASED_* types from the PE/COFF specification.
	const (
		relBasedAbsolute = 0
		relBasedHigh     = 1
		relBasedLow      = 2
		relBasedHighLow  = 3
		relBasedHighAdj  = 4
		relBasedDir64    = 10
	)

	var relocs []peReloc
	for len(table) > 0 {
		if len(table) < 8 {
			return nil, errors.New("truncated base relocation block")
		}
		page := uint64(binary.LittleEndian.Uint32(table[0:4]))
		blockSize := binary.LittleEndian.Uint32(table[4:8])
		if blockSize < 8 || blockSize%2 != 0 || uint64(blockSize) > uint64(len(table)) {
			return nil, fmt.Errorf("malformed base relocation block for page 0x%x", page)
		}
		entries := table[8:blockSize]
		for i := 0; i < len(entries); i += 2 {
			entry := binary.LittleEndian.Uint16(entries[i:])
			var width uint64
			switch entry >> 12 {
			case relBasedAbsolute:
				// Block padding, not a relocation.
				continue
			case relBasedHigh, relBasedLow:
				width = 2
			case relBasedHighAdj:
				width = 2
				// The following entry holds the low 16 bits of the target.
				i += 2
			case relBasedHighLow:
				width = 4
			case relBasedDir64:
				width = 8
			default:
				// Be conservative about types this tool does not model.
				width = 8
			}
			relocs = append(relocs, peReloc{rva: page + uint64(entry&0xfff), width: width})
		}
		table = table[blockSize:]
	}
	return relocs, nil
}

// mingwPseudoRelocations returns the location and width of every runtime
// pseudo-relocation in a MinGW-built PE image.
//
// Pseudo-relocations are a MinGW convention, not part of the PE format, so they
// are absent from the base relocation directory. GNU ld emits one for each
// reference to data that it auto-imported from another DLL, i.e. data that was
// not declared dllimport. The MinGW CRT applies them when the image is loaded,
// before any constructor runs, by rewriting the referencing bytes in place,
// wherever they are (including in .text). The linker script brackets the list
// with the two symbols that the CRT finds it by.
func mingwPseudoRelocations(object *pe.File) ([]peReloc, error) {
	const (
		startName = "__RUNTIME_PSEUDO_RELOC_LIST__"
		endName   = "__RUNTIME_PSEUDO_RELOC_LIST_END__"
	)

	section, start, err := peSectionSymbol(object, startName)
	if err != nil {
		return nil, err
	}
	endSection, end, err := peSectionSymbol(object, endName)
	if err != nil {
		return nil, err
	}
	if section != endSection || start > end {
		return nil, fmt.Errorf("inconsistent runtime pseudo-relocation list: %s is at %s+0x%x, but %s is at %s+0x%x", startName, section.Name, start, endName, endSection.Name, end)
	}

	data, err := section.Data()
	if err != nil {
		return nil, fmt.Errorf("failed to read %s data: %s", section.Name, err)
	}
	if end > uint64(len(data)) {
		return nil, fmt.Errorf("runtime pseudo-relocation list extends past the end of %s", section.Name)
	}

	return parseMingwPseudoRelocs(data[start:end])
}

// peSectionSymbol returns the section that defines the symbol |name|, and the
// symbol's offset from the start of that section.
func peSectionSymbol(object *pe.File, name string) (*pe.Section, uint64, error) {
	var section *pe.Section
	var offset uint64
	for _, symbol := range object.Symbols {
		if symbol.Name != name {
			continue
		}
		if section != nil {
			return nil, 0, fmt.Errorf("duplicate symbol %q found", name)
		}
		// COFF section numbers are 1-based. Zero and negative values mark
		// undefined, absolute, and debugging symbols.
		sn := int(symbol.SectionNumber)
		if sn < 1 || sn > len(object.Sections) {
			return nil, 0, fmt.Errorf("symbol %q is not defined in a section", name)
		}
		section = object.Sections[sn-1]
		offset = uint64(symbol.Value)
	}
	if section == nil {
		return nil, 0, fmt.Errorf("symbol %q not found in object", name)
	}
	return section, offset, nil
}

// parseMingwPseudoRelocs decodes a runtime pseudo-relocation list. It mirrors
// do_pseudo_reloc in mingw-w64's crt/pseudo-reloc.c, which is the code that
// applies the list, but rejects the lists that function would misread.
func parseMingwPseudoRelocs(list []byte) ([]peReloc, error) {
	const (
		headerSize  = 12
		v1EntrySize = 8
		v2EntrySize = 12
		version1    = 0
		version2    = 1
	)

	// The CRT ignores a list that is too short to hold a single entry.
	if len(list) < v1EntrySize {
		return nil, nil
	}

	word := func(offset int) uint32 {
		return binary.LittleEndian.Uint32(list[offset:])
	}

	// A header is two zero words followed by a version. It is optional for
	// version 1, whose entries follow it, or start the list if it is absent.
	if len(list) >= headerSize && word(0) == 0 && word(4) == 0 && word(8) == version1 {
		list = list[headerSize:]
		if len(list) < v1EntrySize {
			return nil, errors.New("truncated runtime pseudo-relocation list")
		}
	}

	var relocs []peReloc

	// No version 1 entry is all zeros, so one cannot be mistaken for a header.
	if word(0) != 0 || word(4) != 0 {
		// Each entry is {addend, target RVA}. The CRT adds the addend to the
		// 32-bit value at the target.
		if len(list)%v1EntrySize != 0 {
			return nil, errors.New("truncated version 1 runtime pseudo-relocation entry")
		}
		for i := 0; i < len(list); i += v1EntrySize {
			relocs = append(relocs, peReloc{rva: uint64(word(i + 4)), width: 4})
		}
		return relocs, nil
	}

	if len(list) < headerSize {
		return nil, errors.New("truncated runtime pseudo-relocation list header")
	}
	if version := word(8); version != version2 {
		return nil, fmt.Errorf("unsupported runtime pseudo-relocation list version %d", version)
	}
	list = list[headerSize:]

	// Each entry is {symbol RVA, target RVA, flags}. The low byte of the flags
	// is the width, in bits, of the value that the CRT rewrites at the target.
	if len(list)%v2EntrySize != 0 {
		return nil, errors.New("truncated version 2 runtime pseudo-relocation entry")
	}
	for i := 0; i < len(list); i += v2EntrySize {
		bits := word(i+8) & 0xff
		switch bits {
		case 8, 16, 32, 64:
		default:
			return nil, fmt.Errorf("unsupported runtime pseudo-relocation width of %d bits", bits)
		}
		relocs = append(relocs, peReloc{rva: uint64(word(i + 4)), width: uint64(bits / 8)})
	}
	return relocs, nil
}

func do(outPath, oInput string, arInput string, appleOS bool, windowsOS bool, mapFile string, mingw bool) error {
	var objectBytes []byte
	var isStatic bool
	var perm os.FileMode

	modeCount := 0
	if appleOS {
		modeCount++
	}
	if windowsOS {
		modeCount++
	}
	if mingw {
		modeCount++
	}
	if modeCount > 1 {
		return fmt.Errorf("-apple, -windows, and -mingw are mutually exclusive")
	}

	if windowsOS && len(mapFile) == 0 {
		return fmt.Errorf("-map is required when -windows is set")
	}
	if !windowsOS && len(mapFile) != 0 {
		return fmt.Errorf("-map is only valid when -windows is set")
	}

	if len(arInput) > 0 {
		isStatic = true

		if len(oInput) > 0 {
			return fmt.Errorf("-in-archive and -in-object are mutually exclusive")
		}

		if appleOS {
			return fmt.Errorf("only shared libraries can be handled on macOS/iOS")
		}

		if windowsOS {
			return fmt.Errorf("only shared libraries can be handled on Windows")
		}
		if mingw {
			return fmt.Errorf("only shared libraries can be handled on MinGW")
		}

		fi, err := os.Stat(arInput)
		if err != nil {
			return err
		}
		perm = fi.Mode()

		arFile, err := os.Open(arInput)
		if err != nil {
			return err
		}
		defer arFile.Close()

		ar, err := ar.ParseAR(arFile)
		if err != nil {
			return err
		}

		if len(ar) != 1 {
			return fmt.Errorf("expected one file in archive, but found %d", len(ar))
		}

		for _, contents := range ar {
			objectBytes = contents
		}
	} else if len(oInput) > 0 {
		fi, err := os.Stat(oInput)
		if err != nil {
			return err
		}
		perm = fi.Mode()

		if objectBytes, err = os.ReadFile(oInput); err != nil {
			return err
		}
		isStatic = strings.HasSuffix(oInput, ".o")
	} else {
		return fmt.Errorf("exactly one of -in-archive or -in-object is required")
	}

	var moduleText, moduleROData []byte
	var err error
	if windowsOS {
		moduleText, moduleROData, err = doWindows(objectBytes, mapFile)
	} else if appleOS {
		moduleText, moduleROData, err = doAppleOS(objectBytes)
	} else if mingw {
		moduleText, moduleROData, err = doMingw(objectBytes)
	} else {
		moduleText, moduleROData, err = doLinux(objectBytes, isStatic)
	}

	if err != nil {
		return err
	}

	var zeroKey [64]byte
	mac := hmac.New(sha256.New, zeroKey[:])

	if moduleROData != nil {
		var lengthBytes [8]byte
		binary.LittleEndian.PutUint64(lengthBytes[:], uint64(len(moduleText)))
		mac.Write(lengthBytes[:])
		mac.Write(moduleText)

		binary.LittleEndian.PutUint64(lengthBytes[:], uint64(len(moduleROData)))
		mac.Write(lengthBytes[:])
		mac.Write(moduleROData)
	} else {
		mac.Write(moduleText)
	}
	calculated := mac.Sum(nil)

	// Replace the default hash value in the object with the calculated
	// value and write it out.

	offset := bytes.Index(objectBytes, fipscommon.UninitHashValue[:])
	if offset < 0 {
		return errors.New("did not find uninitialised hash value in object file")
	}

	if bytes.Index(objectBytes[offset+1:], fipscommon.UninitHashValue[:]) >= 0 {
		return errors.New("found two occurrences of uninitialised hash value in object file")
	}

	copy(objectBytes[offset:], calculated)

	return os.WriteFile(outPath, objectBytes, perm&0777)
}

func main() {
	arInput := flag.String("in-archive", "", "Path to a .a file")
	oInput := flag.String("in-object", "", "Path to a .o file")
	outPath := flag.String("o", "", "Path to output object")
	appleOS := flag.Bool("apple", false, "Whether the FIPS module is built for macOS/iOS or not.")
	windowsOS := flag.Bool("windows", false, "Whether the FIPS module is built for Windows or not.")
	mapFile := flag.String("map", "", "Path to linker .map file (required for Windows)")
	mingw := flag.Bool("mingw", false, "Whether the FIPS module is built for a Windows MinGW toolchain or not.")

	flag.Parse()

	if err := do(*outPath, *oInput, *arInput, *appleOS, *windowsOS, *mapFile, *mingw); err != nil {
		fmt.Fprintf(os.Stderr, "%s\n", err)
		os.Exit(1)
	}
}
