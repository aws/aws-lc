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

func TestMingwAbsentROData(t *testing.T) {
	image := &pe.File{
		Sections: []*pe.Section{{SectionHeader: pe.SectionHeader{Name: ".text", Size: 32}}},
		Symbols:  []*pe.Symbol{{Name: "BORINGSSL_bcm_rodata_start", SectionNumber: 0}},
	}
	region, err := findMingwRegion(image, ".rdata", "BORINGSSL_bcm_rodata", 32)
	if err != nil || region != nil {
		t.Fatalf("absent .rdata with undefined symbol: got (%v, %v), want (nil, nil)", region, err)
	}
	image.Symbols[0].SectionNumber = 1
	if _, err := findMingwRegion(image, ".rdata", "BORINGSSL_bcm_rodata", 32); err == nil {
		t.Error("accepted a rodata marker defined in .text without an .rdata section")
	}
}
