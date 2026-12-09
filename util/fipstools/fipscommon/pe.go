// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

package fipscommon

import (
	"bytes"
	"debug/pe"
	"errors"
	"fmt"
	"os"
	"strconv"
	"strings"
)

// PEInfo holds parsed PE file information needed for symbol resolution.
type PEInfo struct {
	File      *pe.File
	ImageBase uint64
}

// ParseMapFile reads a Windows linker map file and returns a map of
// BORINGSSL_bcm_* symbol names to their Rva+Base addresses.
//
// MSVC-style map files (also produced by lld-link with /MAP:) contain several
// sections. Symbol addresses we care about live under a column-header line of
// the form:
//
//	 Address         Publics by Value              Rva+Base               Lib:Object
//
// followed by rows of the form:
//
//	 SSSS:OOOOOOOO  name  RRRRRRRRRRRRRRRR  [f]  Lib:Object
//
// A later "Static symbols" heading begins a section that reuses the row format,
// so anchoring parsing to the Publics header avoids accidentally picking up a
// same-named static symbol from some other translation unit. The
// BORINGSSL_bcm_* markers are `extern` and therefore only ever appear in
// Publics by Value in practice, but the anchor makes the intent explicit and
// the parser less fragile.
func ParseMapFile(mapPath string) (map[string]uint64, error) {
	data, err := os.ReadFile(mapPath)
	if err != nil {
		return nil, fmt.Errorf("failed to read map file: %s", err.Error())
	}

	symbols := make(map[string]uint64)
	inPublics := false
	sawPublicsHeading := false
	for _, line := range strings.Split(string(data), "\n") {
		trimmed := strings.TrimSpace(line)
		// Section headings are column-header / label lines with no leading
		// address column. Detect the Publics by Value column-header line
		// (which also contains the word "Address") and the Static symbols
		// label that terminates the public section.
		if strings.Contains(trimmed, "Publics by Value") {
			inPublics = true
			sawPublicsHeading = true
			continue
		}
		if trimmed == "Static symbols" {
			inPublics = false
			continue
		}
		if !inPublics {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) < 3 || !strings.Contains(fields[0], ":") {
			continue
		}
		name := fields[1]
		if !strings.HasPrefix(name, "BORINGSSL_bcm_") {
			continue
		}
		rvaBase, err := strconv.ParseUint(fields[2], 16, 64)
		if err != nil {
			return nil, fmt.Errorf("failed to parse Rva+Base for symbol %q: %s", name, err.Error())
		}
		if _, exists := symbols[name]; exists {
			return nil, fmt.Errorf("duplicate symbol %q in map file", name)
		}
		symbols[name] = rvaBase
	}

	// Guard against silently-malformed map files: if we never saw the
	// expected heading the caller will get confusing "symbol not found"
	// errors downstream. Surface the real problem here instead.
	if !sawPublicsHeading {
		return nil, fmt.Errorf("map file %q does not contain a \"Publics by Value\" section; is this an MSVC-style linker map?", mapPath)
	}

	return symbols, nil
}

// ParsePE parses a PE file from raw bytes and extracts the image base.
func ParsePE(objectBytes []byte) (*PEInfo, error) {
	peFile, err := pe.NewFile(bytes.NewReader(objectBytes))
	if err != nil {
		return nil, fmt.Errorf("failed to parse PE: %s", err.Error())
	}

	var imageBase uint64
	switch oh := peFile.OptionalHeader.(type) {
	case *pe.OptionalHeader64:
		imageBase = oh.ImageBase
	case *pe.OptionalHeader32:
		imageBase = uint64(oh.ImageBase)
	default:
		return nil, errors.New("unsupported PE optional header type")
	}

	return &PEInfo{File: peFile, ImageBase: imageBase}, nil
}

// ResolveSymbolFileOffset converts a symbol's Rva+Base address (from a linker
// map file) to a file offset within the PE binary.
func (p *PEInfo) ResolveSymbolFileOffset(symbolAddrs map[string]uint64, name string) (uint64, error) {
	addr, ok := symbolAddrs[name]
	if !ok {
		return 0, fmt.Errorf("symbol %q not found in map file", name)
	}
	if addr < p.ImageBase {
		return 0, fmt.Errorf("symbol %q address 0x%x is below image base 0x%x", name, addr, p.ImageBase)
	}
	rva := addr - p.ImageBase
	for _, s := range p.File.Sections {
		start := uint64(s.VirtualAddress)
		if rva >= start && rva < start+uint64(s.VirtualSize) {
			offsetInSection := rva - start
			if offsetInSection >= uint64(s.Size) {
				return 0, fmt.Errorf("RVA 0x%x for %q is in zero-fill/BSS region of section %s (offset 0x%x exceeds raw data size 0x%x)", rva, name, s.Name, offsetInSection, s.Size)
			}
			return offsetInSection + uint64(s.Offset), nil
		}
	}
	return 0, fmt.Errorf("RVA 0x%x for %q not found in any PE section", rva, name)
}

// PERegion is a contiguous run of bytes within one section of a PE image.
type PERegion struct {
	// Section is the name of the section that contains the region.
	Section string
	// RVA is the address of the region's first byte relative to the image base.
	RVA uint64
	// FileOffset is the offset of the region's first byte in the image file.
	FileOffset uint64
	// Size is the length of the region in bytes.
	Size uint64
}

// Bytes returns the region's contents. The result aliases |objectBytes|, which
// must be the image that the region was located in.
func (r *PERegion) Bytes(objectBytes []byte) []byte {
	return objectBytes[r.FileOffset : r.FileOffset+r.Size]
}

// Overlaps returns whether any of the |width| bytes at |rva| lie in the region.
func (r *PERegion) Overlaps(rva, width uint64) bool {
	return rva < r.RVA+r.Size && rva+width > r.RVA
}

// MingwModule describes where the FIPS module lies in a MinGW-built PE image.
type MingwModule struct {
	File *pe.File
	// Text is the code between the BORINGSSL_bcm_text_start and
	// BORINGSSL_bcm_text_end markers.
	Text PERegion
	// ROData is the read-only data between the BORINGSSL_bcm_rodata_start and
	// BORINGSSL_bcm_rodata_end markers.
	ROData PERegion
}

// FindMingwModule locates the FIPS module in a MinGW-built PE image. MinGW
// links do not produce an MSVC-style map file (see ParseMapFile), so the module
// is found through the marker symbols in the image's COFF symbol table.
//
// inject_hash.go uses this to decide which bytes to hash and break-hash.go uses
// it to decide which byte to corrupt, so both always agree on where the module
// is.
func FindMingwModule(objectBytes []byte) (*MingwModule, error) {
	object, err := pe.NewFile(bytes.NewReader(objectBytes))
	if err != nil {
		return nil, errors.New("failed to parse object: " + err.Error())
	}

	if object.Symbols == nil {
		return nil, errors.New("no symbol table found in object")
	}

	fileSize := uint64(len(objectBytes))
	text, err := findMingwRegion(object, ".text", "BORINGSSL_bcm_text", fileSize)
	if err != nil {
		return nil, err
	}
	// Windows uses .rdata for read-only data. The runtime integrity check of a
	// shared build always hashes it, so it is required just as .text is.
	rodata, err := findMingwRegion(object, ".rdata", "BORINGSSL_bcm_rodata", fileSize)
	if err != nil {
		return nil, err
	}
	return &MingwModule{File: object, Text: *text, ROData: *rodata}, nil
}

// findMingwRegion returns the part of the section named |sectionName| that lies
// between the |markerPrefix|_start and |markerPrefix|_end symbols.
func findMingwRegion(object *pe.File, sectionName, markerPrefix string, fileSize uint64) (*PERegion, error) {
	var section *pe.Section
	var sectionNumber int
	for i, s := range object.Sections {
		if s.Name != sectionName {
			continue
		}
		if section != nil {
			return nil, fmt.Errorf("found more than one %s section in object", sectionName)
		}
		section, sectionNumber = s, i+1 // COFF section numbers are 1-based.
	}
	if section == nil {
		return nil, fmt.Errorf("failed to find %s section in object", sectionName)
	}

	startName, endName := markerPrefix+"_start", markerPrefix+"_end"
	offsets := make(map[string]uint32)
	for _, symbol := range object.Symbols {
		if symbol.SectionNumber == 0 || (symbol.Name != startName && symbol.Name != endName) {
			continue // Ignore undefined references and unrelated symbols.
		}
		// A COFF symbol's value is relative to its defining section, not an RVA.
		if int(symbol.SectionNumber) != sectionNumber {
			return nil, fmt.Errorf("marker %q must be defined in %s, got COFF section %d", symbol.Name, sectionName, symbol.SectionNumber)
		}
		if _, ok := offsets[symbol.Name]; ok {
			return nil, fmt.Errorf("duplicate marker %q", symbol.Name)
		}
		offsets[symbol.Name] = symbol.Value
	}
	start, hasStart := offsets[startName]
	end, hasEnd := offsets[endName]
	if !hasStart || !hasEnd {
		return nil, fmt.Errorf("could not find %s module boundaries in object", sectionName)
	}
	return newPERegion(section, uint64(start), uint64(end), fileSize)
}

// newPERegion returns the region of |section| between the section-relative
// offsets |start| and |end|, in an image file that is |fileSize| bytes long.
func newPERegion(section *pe.Section, start, end, fileSize uint64) (*PERegion, error) {
	// Section.Size is the size of the section's raw data in the file. The
	// markers bracket real code and data, so an empty region is always wrong.
	if max := uint64(section.Size); start >= end || end > max {
		return nil, fmt.Errorf("invalid module %s boundaries: start: %x, end: %x, max: %x", section.Name, start, end, max)
	}

	// Section.Offset is the file offset of the section's raw data
	// (PointerToRawData).
	fileOffset := uint64(section.Offset) + start
	size := end - start
	if fileOffset+size > fileSize {
		return nil, fmt.Errorf("module %s region extends past end of file", section.Name)
	}

	return &PERegion{
		Section:    section.Name,
		RVA:        uint64(section.VirtualAddress) + start,
		FileOffset: fileOffset,
		Size:       size,
	}, nil
}
