// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

package subprocess

import (
	"encoding/json"
	"fmt"
	"strings"
)

// slhDsa implements the ACVP SLH-DSA (FIPS 205) test vectors described in
// https://pages.nist.gov/ACVP/draft-livelsberger-acvp-slh-dsa.html
type slhDsa struct{}

func (*slhDsa) Process(vectorSet []byte, m Transactable) (interface{}, error) {
	var vs struct {
		Mode       string          `json:"mode"`
		TestGroups json.RawMessage `json:"testGroups"`
	}

	if err := json.Unmarshal(vectorSet, &vs); err != nil {
		return nil, err
	}

	switch {
	case strings.EqualFold(vs.Mode, "keyGen"):
		return processSlhDsaKeyGen(vs.TestGroups, m)
	case strings.EqualFold(vs.Mode, "sigGen"):
		return processSlhDsaSigGen(vs.TestGroups, m)
	case strings.EqualFold(vs.Mode, "sigVer"):
		return processSlhDsaSigVer(vs.TestGroups, m)
	}

	return nil, fmt.Errorf("unknown SLH-DSA mode: %v", vs.Mode)
}

type slhDsaKeyGenTestGroup struct {
	ID           uint64 `json:"tgId"`
	Type         string `json:"testType"`
	ParameterSet string `json:"parameterSet"`
	Tests        []struct {
		ID     uint64               `json:"tcId"`
		SkSeed hexEncodedByteString `json:"skSeed"`
		SkPrf  hexEncodedByteString `json:"skPrf"`
		PkSeed hexEncodedByteString `json:"pkSeed"`
	}
}

type slhDsaKeyGenTestGroupResponse struct {
	ID    uint64                         `json:"tgId"`
	Tests []slhDsaKeyGenTestCaseResponse `json:"tests"`
}

type slhDsaKeyGenTestCaseResponse struct {
	ID uint64               `json:"tcId"`
	PK hexEncodedByteString `json:"pk"`
	SK hexEncodedByteString `json:"sk"`
}

func processSlhDsaKeyGen(vectors json.RawMessage, m Transactable) (interface{}, error) {
	var groups []slhDsaKeyGenTestGroup

	if err := json.Unmarshal(vectors, &groups); err != nil {
		return nil, err
	}

	var responses []slhDsaKeyGenTestGroupResponse

	for _, group := range groups {
		if !strings.EqualFold(group.Type, "AFT") {
			return nil, fmt.Errorf("unsupported keyGen test type: %v", group.Type)
		}

		response := slhDsaKeyGenTestGroupResponse{
			ID: group.ID,
		}

		for _, test := range group.Tests {
			results, err := m.Transact("SLH-DSA/"+group.ParameterSet+"/keyGen", 2,
				test.SkSeed, test.SkPrf, test.PkSeed)
			if err != nil {
				return nil, err
			}

			response.Tests = append(response.Tests, slhDsaKeyGenTestCaseResponse{
				ID: test.ID,
				PK: results[0],
				SK: results[1],
			})
		}

		responses = append(responses, response)
	}

	return responses, nil
}

// slhDsaSignatureArgs returns the signature interface and pre-hash function
// arguments passed to the module wrapper. The interface is "internal" or
// "external". The pre-hash function is empty for the internal interface and
// for pure SLH-DSA, and is the ACVP hashAlg name for HashSLH-DSA.
func slhDsaSignatureArgs(signatureInterface, preHash, hashAlg string) ([]byte, []byte, error) {
	switch {
	case strings.EqualFold(signatureInterface, "internal"):
		return []byte("internal"), nil, nil
	case strings.EqualFold(signatureInterface, "external"):
		switch {
		case strings.EqualFold(preHash, "pure"):
			return []byte("external"), nil, nil
		case strings.EqualFold(preHash, "preHash"):
			if len(hashAlg) == 0 {
				return nil, nil, fmt.Errorf("preHash test case without hashAlg")
			}
			return []byte("external"), []byte(hashAlg), nil
		}
		return nil, nil, fmt.Errorf("unsupported preHash: %q", preHash)
	}
	return nil, nil, fmt.Errorf("unsupported signatureInterface: %q", signatureInterface)
}

type slhDsaSigGenTestGroup struct {
	ID                 uint64 `json:"tgId"`
	Type               string `json:"testType"`
	ParameterSet       string `json:"parameterSet"`
	Deterministic      bool   `json:"deterministic"`
	SignatureInterface string `json:"signatureInterface"`
	PreHash            string `json:"preHash"`
	Tests              []struct {
		ID                   uint64               `json:"tcId"`
		SK                   hexEncodedByteString `json:"sk"`
		AdditionalRandomness hexEncodedByteString `json:"additionalRandomness"`
		Message              hexEncodedByteString `json:"message"`
		Context              hexEncodedByteString `json:"context"`
		HashAlg              string               `json:"hashAlg"`
	}
}

type slhDsaSigGenTestGroupResponse struct {
	ID    uint64                         `json:"tgId"`
	Tests []slhDsaSigGenTestCaseResponse `json:"tests"`
}

type slhDsaSigGenTestCaseResponse struct {
	ID        uint64               `json:"tcId"`
	Signature hexEncodedByteString `json:"signature"`
}

func processSlhDsaSigGen(vectors json.RawMessage, m Transactable) (interface{}, error) {
	var groups []slhDsaSigGenTestGroup

	if err := json.Unmarshal(vectors, &groups); err != nil {
		return nil, err
	}

	var responses []slhDsaSigGenTestGroupResponse

	for _, group := range groups {
		if !strings.EqualFold(group.Type, "AFT") {
			return nil, fmt.Errorf("unsupported sigGen test type: %v", group.Type)
		}

		response := slhDsaSigGenTestGroupResponse{
			ID: group.ID,
		}

		for _, test := range group.Tests {
			// An empty additionalRandomness selects the deterministic variant,
			// which uses PK.seed in its place (FIPS 205, Algorithm 22, line 5).
			if group.Deterministic != (len(test.AdditionalRandomness) == 0) {
				return nil, fmt.Errorf("test case %d: deterministic is %t but additionalRandomness is %d bytes", test.ID, group.Deterministic, len(test.AdditionalRandomness))
			}

			sigInterface, hashAlg, err := slhDsaSignatureArgs(group.SignatureInterface, group.PreHash, test.HashAlg)
			if err != nil {
				return nil, fmt.Errorf("test case %d: %s", test.ID, err)
			}

			results, err := m.Transact("SLH-DSA/"+group.ParameterSet+"/sigGen", 1,
				test.SK, test.Message, test.Context, test.AdditionalRandomness, sigInterface, hashAlg)
			if err != nil {
				return nil, err
			}

			response.Tests = append(response.Tests, slhDsaSigGenTestCaseResponse{
				ID:        test.ID,
				Signature: results[0],
			})
		}

		responses = append(responses, response)
	}
	return responses, nil
}

type slhDsaSigVerTestGroup struct {
	ID                 uint64 `json:"tgId"`
	Type               string `json:"testType"`
	ParameterSet       string `json:"parameterSet"`
	SignatureInterface string `json:"signatureInterface"`
	PreHash            string `json:"preHash"`
	Tests              []struct {
		ID        uint64               `json:"tcId"`
		PK        hexEncodedByteString `json:"pk"`
		Message   hexEncodedByteString `json:"message"`
		Context   hexEncodedByteString `json:"context"`
		HashAlg   string               `json:"hashAlg"`
		Signature hexEncodedByteString `json:"signature"`
	}
}

type slhDsaSigVerTestGroupResponse struct {
	ID    uint64                         `json:"tgId"`
	Tests []slhDsaSigVerTestCaseResponse `json:"tests"`
}

type slhDsaSigVerTestCaseResponse struct {
	ID         uint64 `json:"tcId"`
	TestPassed bool   `json:"testPassed"`
}

func processSlhDsaSigVer(vectors json.RawMessage, m Transactable) (interface{}, error) {
	var groups []slhDsaSigVerTestGroup

	if err := json.Unmarshal(vectors, &groups); err != nil {
		return nil, err
	}

	var responses []slhDsaSigVerTestGroupResponse

	for _, group := range groups {
		if !strings.EqualFold(group.Type, "AFT") {
			return nil, fmt.Errorf("unsupported sigVer test type: %v", group.Type)
		}

		response := slhDsaSigVerTestGroupResponse{
			ID: group.ID,
		}

		for _, test := range group.Tests {
			sigInterface, hashAlg, err := slhDsaSignatureArgs(group.SignatureInterface, group.PreHash, test.HashAlg)
			if err != nil {
				return nil, fmt.Errorf("test case %d: %s", test.ID, err)
			}

			results, err := m.Transact("SLH-DSA/"+group.ParameterSet+"/sigVer", 1,
				test.Signature, test.PK, test.Message, test.Context, sigInterface, hashAlg)
			if err != nil {
				return nil, err
			}

			if len(results[0]) != 1 {
				return nil, fmt.Errorf("test case %d: sigVer result is %d bytes, want 1", test.ID, len(results[0]))
			}

			response.Tests = append(response.Tests, slhDsaSigVerTestCaseResponse{
				ID:         test.ID,
				TestPassed: results[0][0] == 1,
			})
		}

		responses = append(responses, response)
	}
	return responses, nil
}
