// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

package main

import (
	"encoding/binary"
	"reflect"
	"testing"
)

func pseudoRelocList(words ...uint32) []byte {
	list := make([]byte, 4*len(words))
	for i, word := range words {
		binary.LittleEndian.PutUint32(list[4*i:], word)
	}
	return list
}

func TestParseMingwPseudoRelocs(t *testing.T) {
	tests := []struct {
		name    string
		list    []byte
		want    []peReloc
		wantErr bool
	}{
		{name: "empty"},
		{name: "too short to hold an entry", list: []byte{1, 2, 3, 4}},
		{name: "version 2 without entries", list: pseudoRelocList(0, 0, 1)},
		{
			// As GNU ld emits for a RIP-relative reference in .text and a
			// pointer in .rdata to auto-imported data.
			name: "version 2",
			list: pseudoRelocList(0, 0, 1, 0x91a8, 0x1332, 32, 0x91a0, 0x42d0, 64),
			want: []peReloc{{rva: 0x1332, width: 4}, {rva: 0x42d0, width: 8}},
		},
		{
			name: "version 2 with narrow widths",
			list: pseudoRelocList(0, 0, 1, 0x91a8, 0x1332, 8, 0x91a0, 0x1340, 16),
			want: []peReloc{{rva: 0x1332, width: 1}, {rva: 0x1340, width: 2}},
		},
		{
			// Only the low byte of the flags holds the width.
			name: "version 2 with other flags",
			list: pseudoRelocList(0, 0, 1, 0x91a8, 0x1332, 0x120),
			want: []peReloc{{rva: 0x1332, width: 4}},
		},
		{
			name:    "version 2 with unsupported width",
			list:    pseudoRelocList(0, 0, 1, 0x91a8, 0x1332, 24),
			wantErr: true,
		},
		{
			name:    "version 2 with truncated entry",
			list:    pseudoRelocList(0, 0, 1, 0x91a8, 0x1332),
			wantErr: true,
		},
		{
			name:    "unsupported version",
			list:    pseudoRelocList(0, 0, 2, 0x91a8, 0x1332, 32),
			wantErr: true,
		},
		{
			name:    "truncated header",
			list:    pseudoRelocList(0, 0),
			wantErr: true,
		},
		{
			name: "version 1 without header",
			list: pseudoRelocList(4, 0x1332, 8, 0x1340),
			want: []peReloc{{rva: 0x1332, width: 4}, {rva: 0x1340, width: 4}},
		},
		{
			name: "version 1 with header",
			list: pseudoRelocList(0, 0, 0, 4, 0x1332),
			want: []peReloc{{rva: 0x1332, width: 4}},
		},
		{
			name:    "version 1 with header but no entries",
			list:    pseudoRelocList(0, 0, 0),
			wantErr: true,
		},
		{
			name:    "version 1 with truncated entry",
			list:    pseudoRelocList(4, 0x1332, 8),
			wantErr: true,
		},
		{
			// The CRT skips a version 1 header and then looks for another.
			name: "version 2 after version 1 header",
			list: pseudoRelocList(0, 0, 0, 0, 0, 1, 0x91a8, 0x1332, 32),
			want: []peReloc{{rva: 0x1332, width: 4}},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got, err := parseMingwPseudoRelocs(test.list)
			if (err != nil) != test.wantErr {
				t.Fatalf("parseMingwPseudoRelocs() returned error %v, wanted error: %t", err, test.wantErr)
			}
			if !reflect.DeepEqual(got, test.want) {
				t.Errorf("parseMingwPseudoRelocs() = %+v, want %+v", got, test.want)
			}
		})
	}
}
