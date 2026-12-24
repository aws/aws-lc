// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

package fipscommon

import (
	"debug/pe"
	"strings"
	"testing"
)

func TestMingwMarkerSections(t *testing.T) {
	// Both offsets fit in either section. Bounds checks alone cannot detect a
	// marker whose value is relative to the wrong section.
	sections := []*pe.Section{
		{SectionHeader: pe.SectionHeader{Name: ".rdata", Size: 32, Offset: 32, VirtualAddress: 0x2000}},
		{SectionHeader: pe.SectionHeader{Name: ".text", Size: 32, Offset: 64, VirtualAddress: 0x1000}},
	}
	const fileSize = 96
	for _, tc := range []struct {
		section, prefix string
		correct, wrong  int16
	}{
		{".text", "BORINGSSL_bcm_text", 2, 1},
		{".rdata", "BORINGSSL_bcm_rodata", 1, 2},
	} {
		t.Run(tc.section, func(t *testing.T) {
			image := &pe.File{Sections: sections, Symbols: []*pe.Symbol{
				{Name: tc.prefix + "_start", SectionNumber: tc.correct, Value: 4},
				{Name: tc.prefix + "_end", SectionNumber: tc.correct, Value: 12},
			}}
			region, err := findMingwRegion(image, tc.section, tc.prefix, fileSize)
			if err != nil {
				t.Fatal(err)
			}
			s := sections[tc.correct-1]
			want := PERegion{Section: tc.section, RVA: uint64(s.VirtualAddress) + 4, FileOffset: uint64(s.Offset) + 4, Size: 8}
			if region == nil || *region != want {
				t.Fatalf("got %+v, want %+v", region, want)
			}
			for _, marker := range image.Symbols {
				marker.SectionNumber = tc.wrong
				_, err := findMingwRegion(image, tc.section, tc.prefix, fileSize)
				if err == nil || !strings.Contains(err.Error(), marker.Name) {
					t.Errorf("misplaced %s: want error naming marker, got %v", marker.Name, err)
				}
				marker.SectionNumber = tc.correct
			}
		})
	}
}

func TestMingwRegionValidation(t *testing.T) {
	// The section under test is COFF section 1 and holds file bytes [64, 96).
	// The valid markers bracket file bytes [68, 76).
	const fileSize = 96
	syms := func(symbols ...*pe.Symbol) []*pe.Symbol { return symbols }
	for _, r := range []struct{ section, prefix string }{
		{".text", "BORINGSSL_bcm_text"},
		{".rdata", "BORINGSSL_bcm_rodata"},
	} {
		section := &pe.Section{SectionHeader: pe.SectionHeader{Name: r.section, Size: 32, Offset: 64}}
		other := &pe.Section{SectionHeader: pe.SectionHeader{Name: ".data", Size: 32, Offset: 32}}
		one := []*pe.Section{section}
		marker := func(suffix string, sectionNumber int16, value uint32) *pe.Symbol {
			return &pe.Symbol{Name: r.prefix + suffix, SectionNumber: sectionNumber, Value: value}
		}
		start, end := marker("_start", 1, 4), marker("_end", 1, 12)
		for _, tc := range []struct {
			name     string
			sections []*pe.Section
			symbols  []*pe.Symbol
			fileSize uint64
			wantErr  string // Empty if the image is valid.
		}{
			{"valid", one, syms(start, end), fileSize, ""},
			{"region ends at end of section", one, syms(start, marker("_end", 1, 32)), fileSize, ""},
			{"region ends at end of file", one, syms(start, end), 76, ""},
			{"missing section", []*pe.Section{other}, syms(start, end), fileSize, "failed to find"},
			{"duplicate section", []*pe.Section{section, section}, syms(start, end), fileSize, "more than one"},
			{"duplicate marker", one, syms(start, start, end), fileSize, "duplicate marker"},
			{"missing start marker", one, syms(end), fileSize, "could not find"},
			{"missing end marker", one, syms(start), fileSize, "could not find"},
			{"undefined end marker", one, syms(start, marker("_end", 0, 0)), fileSize, "could not find"},
			{"empty region", one, syms(start, marker("_end", 1, 4)), fileSize, "invalid module"},
			{"end before start", one, syms(start, marker("_end", 1, 3)), fileSize, "invalid module"},
			{"end past end of section", one, syms(start, marker("_end", 1, 33)), fileSize, "invalid module"},
			{"region past end of file", one, syms(start, end), 75, "past end of file"},
		} {
			t.Run(r.section+"/"+tc.name, func(t *testing.T) {
				image := &pe.File{Sections: tc.sections, Symbols: tc.symbols}
				region, err := findMingwRegion(image, r.section, r.prefix, tc.fileSize)
				if tc.wantErr == "" {
					if err != nil || region == nil {
						t.Fatalf("got (%v, %v), want a region", region, err)
					}
					return
				}
				if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
					t.Fatalf("got error %v, want one containing %q", err, tc.wantErr)
				}
			})
		}
	}
}
