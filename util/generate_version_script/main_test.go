// Copyright Amazon.com Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

package main

import (
	"bytes"
	"fmt"
	"strings"
	"testing"
)

func TestParseVersion(t *testing.T) {
	tests := []struct {
		input     string
		wantMajor int
		wantMinor int
	}{
		{"AWS_LC_0.0", 0, 0},
		{"AWS_LC_1.0", 1, 0},
		{"AWS_LC_1.1", 1, 1},
		{"AWS_LC_2.0", 2, 0},
		{"AWS_LC_10.3", 10, 3},
		{"bad", 0, 0},
		{"AWS_LC_", 0, 0},
	}
	for _, tt := range tests {
		t.Run(tt.input, func(t *testing.T) {
			major, minor := parseVersion(tt.input)
			if major != tt.wantMajor || minor != tt.wantMinor {
				t.Errorf("parseVersion(%q) = (%d, %d), want (%d, %d)",
					tt.input, major, minor, tt.wantMajor, tt.wantMinor)
			}
		})
	}
}

func TestVersionLess(t *testing.T) {
	tests := []struct {
		a, b string
		want bool
	}{
		{"AWS_LC_0.0", "AWS_LC_1.0", true},
		{"AWS_LC_1.0", "AWS_LC_0.0", false},
		{"AWS_LC_1.0", "AWS_LC_1.1", true},
		{"AWS_LC_1.1", "AWS_LC_2.0", true},
		{"AWS_LC_0.0", "AWS_LC_0.0", false},
		{"AWS_LC_2.0", "AWS_LC_1.1", false},
	}
	for _, tt := range tests {
		t.Run(tt.a+"_vs_"+tt.b, func(t *testing.T) {
			got := versionLess(tt.a, tt.b)
			if got != tt.want {
				t.Errorf("versionLess(%q, %q) = %v, want %v", tt.a, tt.b, got, tt.want)
			}
		})
	}
}

func TestReadRegistryFrom(t *testing.T) {
	tests := []struct {
		name         string
		input        string
		wantVersions []string
		wantCounts   map[string]int
		wantErr      bool
	}{
		{
			name:         "empty input",
			input:        "",
			wantVersions: nil,
			wantCounts:   map[string]int{},
		},
		{
			name:         "comments and blank lines",
			input:        "# comment\n\n# another comment\n",
			wantVersions: nil,
			wantCounts:   map[string]int{},
		},
		{
			name:         "single version two fields",
			input:        "AES_encrypt AWS_LC_0.0\nAES_decrypt AWS_LC_0.0\n",
			wantVersions: []string{"AWS_LC_0.0"},
			wantCounts:   map[string]int{"AWS_LC_0.0": 2},
		},
		{
			name:         "single version three fields",
			input:        "AES_encrypt AWS_LC_0.0 PUBLIC\nCRYPTO_once AWS_LC_0.0 PRIVATE\n",
			wantVersions: []string{"AWS_LC_0.0"},
			wantCounts:   map[string]int{"AWS_LC_0.0": 2},
		},
		{
			name: "multiple versions sorted correctly",
			input: "AES_encrypt AWS_LC_0.0 PUBLIC\n" +
				"SSL_read AWS_LC_0.0 PUBLIC\n" +
				"new_func AWS_LC_1.0 PUBLIC\n" +
				"newer_func AWS_LC_2.0 PRIVATE\n",
			wantVersions: []string{"AWS_LC_0.0", "AWS_LC_1.0", "AWS_LC_2.0"},
			wantCounts:   map[string]int{"AWS_LC_0.0": 2, "AWS_LC_1.0": 1, "AWS_LC_2.0": 1},
		},
		{
			name:    "malformed line too few fields",
			input:   "AES_encrypt\n",
			wantErr: true,
		},
		{
			name:    "malformed line too many fields",
			input:   "AES_encrypt AWS_LC_0.0 PUBLIC EXTRA\n",
			wantErr: true,
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			versionSymbols, versions, err := readRegistryFrom(strings.NewReader(tt.input))
			if tt.wantErr {
				if err == nil {
					t.Fatal("expected error, got nil")
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if len(versions) != len(tt.wantVersions) {
				t.Fatalf("versions = %v, want %v", versions, tt.wantVersions)
			}
			for i, v := range versions {
				if v != tt.wantVersions[i] {
					t.Errorf("version[%d] = %q, want %q", i, v, tt.wantVersions[i])
				}
			}
			for v, wantCount := range tt.wantCounts {
				if got := len(versionSymbols[v]); got != wantCount {
					t.Errorf("len(versionSymbols[%q]) = %d, want %d", v, got, wantCount)
				}
			}
		})
	}
}

func TestReadRegistryFromVisibility(t *testing.T) {
	input := "foo AWS_LC_0.0\nbar AWS_LC_0.0 PRIVATE\nbaz AWS_LC_0.0 PRIVATE_CXX\n"
	versionSymbols, _, err := readRegistryFrom(strings.NewReader(input))
	if err != nil {
		t.Fatal(err)
	}
	syms := versionSymbols["AWS_LC_0.0"]
	want := map[string]visibility{
		"foo": visPublic,
		"bar": visPrivate,
		"baz": visPrivateCxx,
	}
	for _, s := range syms {
		if expected, ok := want[s.name]; ok {
			if s.visibility != expected {
				t.Errorf("symbol %q visibility = %q, want %q", s.name, s.visibility, expected)
			}
		}
	}
}

func TestWriteVersionScriptTo_SingleVersion(t *testing.T) {
	versions := []string{"AWS_LC_0.0"}
	versionSymbols := map[string][]symbolInfo{
		"AWS_LC_0.0": {
			{name: "AES_encrypt", visibility: "PUBLIC"},
			{name: "AES_decrypt", visibility: "PUBLIC"},
		},
	}

	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, versions, versionSymbols, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()

	// Check header comment.
	if !strings.Contains(output, "# GNU ld version script for AWS-LC") {
		t.Error("missing header comment")
	}
	// Check version block.
	if !strings.Contains(output, "AWS_LC_0.0 {") {
		t.Error("missing version block")
	}
	// Check symbols are present and sorted.
	if !strings.Contains(output, "    AES_decrypt;") {
		t.Error("missing AES_decrypt symbol")
	}
	if !strings.Contains(output, "    AES_encrypt;") {
		t.Error("missing AES_encrypt symbol")
	}
	// Base version must have local: *.
	if !strings.Contains(output, "  local:") {
		t.Error("base version missing local: *")
	}
}

func TestWriteVersionScriptTo_MultipleVersions(t *testing.T) {
	versions := []string{"AWS_LC_0.0", "AWS_LC_1.0"}
	versionSymbols := map[string][]symbolInfo{
		"AWS_LC_0.0": {
			{name: "AES_encrypt", visibility: "PUBLIC"},
		},
		"AWS_LC_1.0": {
			{name: "new_func", visibility: "PUBLIC"},
		},
	}

	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, versions, versionSymbols, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()

	// Base version has local: *.
	if !strings.Contains(output, "  local:\n    *;\n};") {
		t.Error("base version missing local: *;")
	}
	// Derived version inherits from base.
	if !strings.Contains(output, "} AWS_LC_0.0;") {
		t.Error("derived version missing inheritance from AWS_LC_0.0")
	}
	// Derived version should NOT have local: *.
	// Count occurrences of "local:" — should be exactly 1.
	if strings.Count(output, "local:") != 1 {
		t.Error("only base version should have local:")
	}
}

func TestWriteVersionScriptTo_CxxSymbols(t *testing.T) {
	versions := []string{"AWS_LC_0.0"}
	versionSymbols := map[string][]symbolInfo{
		"AWS_LC_0.0": {
			{name: "AES_encrypt", visibility: "PUBLIC"},
			{name: "bssl::func1", visibility: "PRIVATE_CXX"},
			{name: "bssl::SSLKeyShare", visibility: "PRIVATE_CXX_CLASS"},
		},
	}

	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, versions, versionSymbols, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()

	// C symbol in global section.
	if !strings.Contains(output, "    AES_encrypt;") {
		t.Error("missing C symbol")
	}
	// C++ block.
	if !strings.Contains(output, `    extern "C++" {`) {
		t.Error("missing extern C++ block")
	}
	// C++ function glob pattern.
	if !strings.Contains(output, "      bssl::func1*;") {
		t.Error("missing C++ function glob pattern")
	}
	// C++ class glob pattern.
	if !strings.Contains(output, "      bssl::SSLKeyShare::*;") {
		t.Error("missing C++ class glob pattern")
	}
}

func TestWriteVersionScriptTo_Empty(t *testing.T) {
	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, nil, nil, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()
	// Should have just the header comment.
	if !strings.Contains(output, "# GNU ld version script") {
		t.Error("missing header comment in empty output")
	}
	if strings.Contains(output, "global:") {
		t.Error("empty output should not contain version blocks")
	}
}

func TestApplyNamespace(t *testing.T) {
	tests := []struct {
		name         string
		versions     []string
		namespace    string
		wantVersions []string
		wantErr      bool
	}{
		{
			name:         "single node",
			versions:     []string{"AWS_LC_1.0"},
			namespace:    "MYCORP",
			wantVersions: []string{"MYCORP_1.0"},
		},
		{
			name:         "multiple nodes keep order",
			versions:     []string{"AWS_LC_1.0", "AWS_LC_1.1", "AWS_LC_2.0"},
			namespace:    "MYCORP",
			wantVersions: []string{"MYCORP_1.0", "MYCORP_1.1", "MYCORP_2.0"},
		},
		{
			// The namespace is everything before the trailing <major>.<minor>, so an
			// underscore-laden prefix is replaced wholesale rather than in part.
			name:         "namespace with underscores",
			versions:     []string{"AWS_LC_1.0"},
			namespace:    "MY_CORP_LIBCRYPTO",
			wantVersions: []string{"MY_CORP_LIBCRYPTO_1.0"},
		},
		{
			name:         "renaming to the same namespace is a no-op",
			versions:     []string{"AWS_LC_1.0"},
			namespace:    "AWS_LC",
			wantVersions: []string{"AWS_LC_1.0"},
		},
		{
			name:      "malformed node without numeric version",
			versions:  []string{"AWS_LC_ONE"},
			namespace: "MYCORP",
			wantErr:   true,
		},
		{
			name:      "malformed node without a namespace",
			versions:  []string{"1.0"},
			namespace: "MYCORP",
			wantErr:   true,
		},
		{
			// Two namespaces sharing a numeric version would collapse onto one node
			// and silently lose one node's symbols.
			name:      "colliding nodes",
			versions:  []string{"AWS_LC_1.0", "OTHER_1.0"},
			namespace: "MYCORP",
			wantErr:   true,
		},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			versionSymbols := make(map[string][]symbolInfo, len(tt.versions))
			for i, v := range tt.versions {
				versionSymbols[v] = []symbolInfo{
					{name: fmt.Sprintf("sym%d", i), visibility: visPublic},
				}
			}

			gotSymbols, gotVersions, err := applyNamespace(versionSymbols, tt.versions, tt.namespace)
			if tt.wantErr {
				if err == nil {
					t.Fatal("expected error, got nil")
				}
				return
			}
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if len(gotVersions) != len(tt.wantVersions) {
				t.Fatalf("versions = %v, want %v", gotVersions, tt.wantVersions)
			}
			for i, v := range gotVersions {
				if v != tt.wantVersions[i] {
					t.Errorf("version[%d] = %q, want %q", i, v, tt.wantVersions[i])
				}
			}
			// Every renamed node must carry the symbols of the node it came from.
			for i, want := range tt.wantVersions {
				syms := gotSymbols[want]
				if len(syms) != 1 {
					t.Fatalf("node %q has %d symbols, want 1", want, len(syms))
				}
				if expected := fmt.Sprintf("sym%d", i); syms[0].name != expected {
					t.Errorf("node %q has symbol %q, want %q", want, syms[0].name, expected)
				}
			}
		})
	}
}

func TestNamespacePattern(t *testing.T) {
	valid := []string{"AWS_LC", "MYCORP", "_private", "a", "My_Corp_1"}
	for _, ns := range valid {
		if !namespacePattern.MatchString(ns) {
			t.Errorf("namespace %q should be valid", ns)
		}
	}
	// A namespace has to be a bare linker identifier: anything that would make the
	// resulting node name unparseable, or let a metacharacter into a version
	// script, must be rejected.
	invalid := []string{"", "1CORP", "MY CORP", "MY-CORP", "MY.CORP", "MY_CORP;", "MY_CORP*", "MY\nCORP"}
	for _, ns := range invalid {
		if namespacePattern.MatchString(ns) {
			t.Errorf("namespace %q should be invalid", ns)
		}
	}
}

func TestApplyNamespaceEndToEnd(t *testing.T) {
	registry := "AES_encrypt AWS_LC_1.0 PUBLIC\nnew_api AWS_LC_1.1 PUBLIC\n"
	versionSymbols, versions, err := readRegistryFrom(strings.NewReader(registry))
	if err != nil {
		t.Fatal(err)
	}
	versionSymbols, versions, err = applyNamespace(versionSymbols, versions, "MYCORP")
	if err != nil {
		t.Fatal(err)
	}

	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, versions, versionSymbols, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()

	if !strings.Contains(output, "MYCORP_1.0 {") {
		t.Error("missing renamed base node")
	}
	if !strings.Contains(output, "MYCORP_1.1 {") {
		t.Error("missing renamed derived node")
	}
	// Inheritance must reference the renamed predecessor, not the original.
	if !strings.Contains(output, "} MYCORP_1.0;") {
		t.Error("derived node does not inherit from the renamed base node")
	}
	if strings.Contains(output, "AWS_LC_") {
		t.Error("output still references the original namespace")
	}
}

func TestEndToEnd(t *testing.T) {
	registry := `# Symbol registry for testing
AES_encrypt AWS_LC_0.0 PUBLIC
AES_decrypt AWS_LC_0.0 PUBLIC
bssl::ssl_func AWS_LC_0.0 PRIVATE_CXX
new_api AWS_LC_1.0 PUBLIC
bssl::SSLKeyShare AWS_LC_1.0 PRIVATE_CXX_CLASS
`
	versionSymbols, versions, err := readRegistryFrom(strings.NewReader(registry))
	if err != nil {
		t.Fatal(err)
	}

	if len(versions) != 2 {
		t.Fatalf("expected 2 versions, got %d", len(versions))
	}
	if versions[0] != "AWS_LC_0.0" || versions[1] != "AWS_LC_1.0" {
		t.Fatalf("unexpected version order: %v", versions)
	}

	var buf bytes.Buffer
	if err := writeVersionScriptTo(&buf, versions, versionSymbols, "", nil); err != nil {
		t.Fatal(err)
	}
	output := buf.String()

	// Verify structure: header, base version with local:*, derived version with inheritance.
	lines := strings.Split(output, "\n")
	var foundBase, foundDerived, foundLocal, foundInherit bool
	for _, line := range lines {
		if strings.HasPrefix(line, "AWS_LC_0.0 {") {
			foundBase = true
		}
		if strings.HasPrefix(line, "AWS_LC_1.0 {") {
			foundDerived = true
		}
		if strings.TrimSpace(line) == "*;" {
			foundLocal = true
		}
		if strings.TrimSpace(line) == "} AWS_LC_0.0;" {
			foundInherit = true
		}
	}
	if !foundBase {
		t.Error("missing base version block")
	}
	if !foundDerived {
		t.Error("missing derived version block")
	}
	if !foundLocal {
		t.Error("missing local: * in base version")
	}
	if !foundInherit {
		t.Error("derived version missing inheritance from AWS_LC_0.0")
	}
}

func TestSplitPrivate(t *testing.T) {
	registry := `AES_encrypt AWS_LC_1.0 PUBLIC
CRYPTO_once AWS_LC_1.0 PRIVATE
bssl::ssl_func AWS_LC_1.0 PRIVATE_CXX
new_api AWS_LC_1.1 PUBLIC
bssl::SSLKeyShare AWS_LC_1.1 PRIVATE_CXX_CLASS
only_private AWS_LC_2.0 PRIVATE
`
	versionSymbols, versions, err := readRegistryFrom(strings.NewReader(registry))
	if err != nil {
		t.Fatal(err)
	}
	pubSymbols, pubVersions, privSymbols := splitPrivate(versionSymbols, versions)

	// AWS_LC_2.0 holds only a private symbol, so it disappears.
	if strings.Join(pubVersions, ",") != "AWS_LC_1.0,AWS_LC_1.1" {
		t.Errorf("public versions = %v", pubVersions)
	}
	if _, ok := pubSymbols["AWS_LC_2.0"]; ok {
		t.Error("empty public node AWS_LC_2.0 kept")
	}
	for v, syms := range pubSymbols {
		for _, s := range syms {
			if isPrivate(s.visibility) {
				t.Errorf("private symbol %s left in public node %s", s.name, v)
			}
		}
	}
	var names []string
	for _, s := range privSymbols {
		names = append(names, s.name)
	}
	want := "CRYPTO_once,bssl::SSLKeyShare,bssl::ssl_func,only_private"
	if strings.Join(names, ",") != want {
		t.Errorf("private symbols = %v, want %s", names, want)
	}
}

func TestPrivateNodeName(t *testing.T) {
	tests := []struct{ ns, ver, want string }{
		{"AWS_LC", "", "AWS_LC_PRIVATE"},
		{"AWS_LC", "5.18.0", "AWS_LC_PRIVATE_5.18.0"},
		{"MYCORP", "1.2.3", "MYCORP_PRIVATE_1.2.3"},
	}
	for _, tt := range tests {
		if got := privateNodeName(tt.ns, tt.ver); got != tt.want {
			t.Errorf("privateNodeName(%q, %q) = %q, want %q", tt.ns, tt.ver, got, tt.want)
		}
	}
	for _, v := range []string{"5.18.0", "1", "10.2"} {
		if !privateVersionPattern.MatchString(v) {
			t.Errorf("privateVersionPattern rejects %q", v)
		}
	}
	for _, v := range []string{"", "5.18.0-rc1", "v5", "5..1", "5.18.0 "} {
		if privateVersionPattern.MatchString(v) {
			t.Errorf("privateVersionPattern accepts %q", v)
		}
	}
}

func TestWriteVersionScriptTo_PrivateNode(t *testing.T) {
	registry := `AES_encrypt AWS_LC_1.0 PUBLIC
CRYPTO_once AWS_LC_1.0 PRIVATE
new_api AWS_LC_1.1 PUBLIC
bssl::ssl_func AWS_LC_1.1 PRIVATE_CXX
`
	versionSymbols, versions, err := readRegistryFrom(strings.NewReader(registry))
	if err != nil {
		t.Fatal(err)
	}
	pubSymbols, pubVersions, privSymbols := splitPrivate(versionSymbols, versions)

	for _, tt := range []struct{ ns, ver, node string }{
		{"", "", "AWS_LC_PRIVATE"},
		{"", "5.18.0", "AWS_LC_PRIVATE_5.18.0"},
		{"MYCORP", "5.18.0", "MYCORP_PRIVATE_5.18.0"},
	} {
		syms, vers := pubSymbols, pubVersions
		ns := defaultNamespace
		if tt.ns != "" {
			ns = tt.ns
			syms, vers, err = applyNamespace(pubSymbols, pubVersions, tt.ns)
			if err != nil {
				t.Fatal(err)
			}
		}
		var buf bytes.Buffer
		if err := writeVersionScriptTo(&buf, vers, syms, privateNodeName(ns, tt.ver), privSymbols); err != nil {
			t.Fatal(err)
		}
		out := buf.String()

		// The private node comes last and inherits from the newest public node.
		wantTail := tt.node + " {\n  global:\n    CRYPTO_once;\n    extern \"C++\" {\n      bssl::ssl_func*;\n    };\n} " + ns + "_1.1;\n"
		if !strings.HasSuffix(out, wantTail) {
			t.Errorf("%s: output does not end with the private node:\n%s", tt.node, out)
		}
		if strings.Count(out, "CRYPTO_once") != 1 || strings.Count(out, "bssl::ssl_func") != 1 {
			t.Errorf("%s: private symbols must appear only in the private node:\n%s", tt.node, out)
		}
		if strings.Count(out, "local:") != 1 {
			t.Errorf("%s: only the base node should have local:", tt.node)
		}
		if !strings.Contains(out, "# the placeholder AWS_LC_PRIVATE, which CMake renames to\n") {
			t.Errorf("%s: missing private node note", tt.node)
		}
	}
}

func TestWriteVersionScriptTo_OnlyPrivate(t *testing.T) {
	var buf bytes.Buffer
	priv := []symbolInfo{{name: "CRYPTO_once", visibility: visPrivate}}
	if err := writeVersionScriptTo(&buf, nil, nil, "AWS_LC_PRIVATE_1.0.0", priv); err != nil {
		t.Fatal(err)
	}
	// With no public node the private node is the base, so it hides the rest.
	if !strings.Contains(buf.String(), "AWS_LC_PRIVATE_1.0.0 {\n  global:\n    CRYPTO_once;\n  local:\n    *;\n};\n") {
		t.Errorf("private-only script is not a base node:\n%s", buf.String())
	}
}
