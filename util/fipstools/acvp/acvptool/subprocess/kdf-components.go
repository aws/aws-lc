// Copyright (c) 2020, Google Inc.
// SPDX-License-Identifier: ISC

package subprocess

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"strconv"
)

type kdfCompVectorSet struct {
	Mode   string             `json:"mode"`
	Groups []kdfCompTestGroup `json:"testGroups"`
}

type kdfCompTestGroup struct {
	ID    uint64        `json:"tgId"`
	Hash  string        `json:"hashAlg"`
	Tests []kdfCompTest `json:"tests"`
	// Below values are unique to TLS Test Groups
	TLSVersion   string `json:"tlsVersion"`
	KeyBlockBits uint64 `json:"keyBlockLength"`
	PMSLength    uint64 `json:"preMasterSecretLength"`
	//Below values are unique to SSH Test Groups
	TestType string `json:"testType"`
	Cipher   string `json:"cipher"`
	// Below values are unique to SRTP Test Groups
	AESKeyBits uint32 `json:"aesKeyLength"`
	KDRHex     string `json:"kdr"`
}

type kdfCompTest struct {
	ID uint64 `json:"tcId"`
	// Below values are unique to TLS Test Groups
	PMSHex string `json:"preMasterSecret"`
	// ClientHelloRandomHex and ServerHelloRandomHex are used for deriving the
	// master secret. ClientRandomHex and ServerRandomHex are used for deriving the
	// key block. Having different values for these is not possible in a TLS
	// handshake unless you squint at a resumption handshake and somehow rederive
	// the master secret from the session information during resumption.
	ClientHelloRandomHex string `json:"clientHelloRandom"`
	ServerHelloRandomHex string `json:"serverHelloRandom"`
	ClientRandomHex      string `json:"clientRandom"`
	ServerRandomHex      string `json:"serverRandom"`
	SessionHashHex       string `json:"sessionHash"`
	// Below values are unique to SSH Test Groups
	SecretValHex string `json:"k"`
	HashValHex   string `json:"h"`
	SessionIdHex string `json:"sessionId"`
	// Below values are unique to SRTP Test Groups
	MasterKeyHex  string `json:"masterKey"`
	MasterSaltHex string `json:"masterSalt"`
	IndexHex      string `json:"index"`
	SRTCPIndexHex string `json:"srtcpIndex"`
}

type kdfCompTestGroupResponse struct {
	ID    uint64                `json:"tgId"`
	Tests []kdfCompTestResponse `json:"tests"`
}

type kdfCompTestResponse struct {
	ID uint64 `json:"tcId"`
	// Below values are unique to TLS Test Groups
	MasterSecretHex string `json:"masterSecret,omitempty"`
	KeyBlockHex     string `json:"keyBlock,omitempty"`
	// Below values are unique to SSH Test Groups
	InitialIvClientHex     string `json:"initialIvClient,omitempty"`
	InitialIvServerHex     string `json:"initialIvServer,omitempty"`
	EncryptionKeyClientHex string `json:"encryptionKeyClient,omitempty"`
	EncryptionKeyServerHex string `json:"encryptionKeyServer,omitempty"`
	IntegrityKeyClientHex  string `json:"integrityKeyClient,omitempty"`
	IntegritykeyServerHex  string `json:"integrityKeyServer,omitempty"`
	// Below values are unique to SRTP Test Groups
	SRTPKeHex  string `json:"srtpKe,omitempty"`
	SRTPKaHex  string `json:"srtpKa,omitempty"`
	SRTPKsHex  string `json:"srtpKs,omitempty"`
	SRTCPKeHex string `json:"srtcpKe,omitempty"`
	SRTCPKaHex string `json:"srtcpKa,omitempty"`
	SRTCPKsHex string `json:"srtcpKs,omitempty"`
}

type kdfComp struct {
	algo string
}

var ivLenMap = map[string]uint32{
	"AES-128": 16,
	"AES-192": 16,
	"AES-256": 16,
	"TDES":    8,
}

var encyrptionKeyLenMap = map[string]uint32{
	"AES-128": 16,
	"AES-192": 24,
	"AES-256": 32,
	"TDES":    24,
}

var integrityKeyLenMap = map[string]uint32{
	"SHA-1":    20,
	"SHA2-224": 28,
	"SHA2-256": 32,
	"SHA2-384": 48,
	"SHA2-512": 64,
}

func ProcessHeader(mode string, k *kdfComp, group kdfCompTestGroup) (string, error) {
	var method string
	var err error

	if mode == "ssh" {
		method = "SSHKDF/" + group.Hash
		err = nil
	} else if mode == "srtp" {
		method = "SRTPKDF"
	} else if mode == "tls" || mode == "KDF" {
		method, err = ProcessTLSHeader(k, group)
	}

	return method, err
}

func ProcessTLSHeader(k *kdfComp, group kdfCompTestGroup) (string, error) {
	var tlsVer string
	// See https://pages.nist.gov/ACVP/draft-celi-acvp-kdf-tls.html#name-supported-kdfs for differences between
	// kdf-components and TLS-v1.2
	switch k.algo {
	case "kdf-components":
		// kdf-components supports TLS 1.0, 1.1, and 1.2 tests
		switch group.TLSVersion {
		case "v1.0/1.1":
			tlsVer = "1.0"
		case "v1.2":
			tlsVer = "1.2"
		default:
			return "", fmt.Errorf("unknown TLS version %q", group.TLSVersion)
		}
	case "TLS-v1.2":
		// The new extended master secret (RFC7627) tests only support TLS 1.2 as the name implies
		tlsVer = "1.2"
	default:
		return "", fmt.Errorf("unknown algorithm %q", k.algo)
	}

	hashIsTLS10 := false
	switch group.Hash {
	case "SHA-1":
		hashIsTLS10 = true
	case "SHA2-256", "SHA2-384", "SHA2-512":
		break
	default:
		return "", fmt.Errorf("unknown hash %q", group.Hash)
	}

	if (tlsVer == "1.0") != hashIsTLS10 {
		return "", fmt.Errorf("hash %q not permitted with TLS version %q", group.Hash, group.TLSVersion)
	}

	if group.KeyBlockBits%8 != 0 {
		return "", fmt.Errorf("requested key-block length (%d bits) is not a whole number of bytes", group.KeyBlockBits)
	}

	method := "TLSKDF/" + tlsVer + "/" + group.Hash

	return method, nil
}

func HandleTLS(test kdfCompTest, k *kdfComp, m Transactable, method string, group kdfCompTestGroup, response *kdfCompTestGroupResponse) error {
	// See https://pages.nist.gov/ACVP/draft-celi-acvp-kdf-tls.html
	pms, err := hex.DecodeString(test.PMSHex)
	if err != nil {
		return err
	}

	clientHelloRandom, err := hex.DecodeString(test.ClientHelloRandomHex)
	if err != nil {
		return err
	}

	serverHelloRandom, err := hex.DecodeString(test.ServerHelloRandomHex)
	if err != nil {
		return err
	}

	clientRandom, err := hex.DecodeString(test.ClientRandomHex)
	if err != nil {
		return err
	}

	serverRandom, err := hex.DecodeString(test.ServerRandomHex)
	if err != nil {
		return err
	}

	sessionHash, err := hex.DecodeString(test.SessionHashHex)
	if err != nil {
		return err
	}

	const (
		masterSecretLength = 48
		masterSecretLabel  = "master secret"
		extendedLabel      = "extended master secret"
		keyBlockLabel      = "key expansion"
	)

	var outLenBytes [4]byte
	NativeEndian.PutUint32(outLenBytes[:], uint32(masterSecretLength))
	var result [][]byte
	switch k.algo {
	case "kdf-components":
		result, err = m.Transact(method, 1, outLenBytes[:], pms, []byte(masterSecretLabel), clientHelloRandom, serverHelloRandom)
	case "TLS-v1.2":
		result, err = m.Transact(method, 1, outLenBytes[:], pms, []byte(extendedLabel), sessionHash, nil)
	default:
		return fmt.Errorf("unknown algorithm %q", k.algo)
	}
	if err != nil {
		return err
	}
	NativeEndian.PutUint32(outLenBytes[:], uint32(group.KeyBlockBits/8))
	// TLS 1.0, 1.1, and 1.2 use a different order for the client and server
	// randoms when computing the key block.
	result2, err := m.Transact(method, 1, outLenBytes[:], result[0], []byte(keyBlockLabel), serverRandom, clientRandom)
	if err != nil {
		return err
	}

	response.Tests = append(response.Tests, kdfCompTestResponse{
		ID:              test.ID,
		MasterSecretHex: hex.EncodeToString(result[0]),
		KeyBlockHex:     hex.EncodeToString(result2[0]),
	})

	return nil
}

func HandleSSH(test kdfCompTest, k *kdfComp, m Transactable, method string, group kdfCompTestGroup, response *kdfCompTestGroupResponse) error {
	// See https://pages.nist.gov/ACVP/draft-celi-acvp-kdf-ssh.html
	secretVal, err := hex.DecodeString(test.SecretValHex)
	if err != nil {
		return err
	}

	hashVal, err := hex.DecodeString(test.HashValHex)
	if err != nil {
		return err
	}

	sessionId, err := hex.DecodeString(test.SessionIdHex)
	if err != nil {
		return err
	}

	// NIST SP 800-135 says that the lengths of the IVs and encryption keys are determined by the supported block ciphers
	// We can look at https://github.com/usnistgov/ACVP-Server/blob/master/gen-val/json-files/kdf-components-ssh-1.0/internalProjection.json
	// to determine what these lengths are
	ivLen := ivLenMap[group.Cipher]
	encyrptionKeyLen := encyrptionKeyLenMap[group.Cipher]
	integrityKeyLen := integrityKeyLenMap[group.Hash]

	initialIvClient, err := m.Transact(method+"/ivCli", 1,
		secretVal, hashVal, sessionId, uint32le(ivLen))
	if err != nil {
		return err
	}

	initialIvServer, err := m.Transact(method+"/ivServ", 1,
		secretVal, hashVal, sessionId, uint32le(ivLen))
	if err != nil {
		return err
	}

	encryptionKeyClient, err := m.Transact(method+"/encryptCli", 1,
		secretVal, hashVal, sessionId, uint32le(encyrptionKeyLen))
	if err != nil {
		return err
	}

	encryptionKeyServer, err := m.Transact(method+"/encryptServ", 1,
		secretVal, hashVal, sessionId, uint32le(encyrptionKeyLen))
	if err != nil {
		return err
	}

	integrityKeyClient, err := m.Transact(method+"/integCli", 1,
		secretVal, hashVal, sessionId, uint32le(integrityKeyLen))
	if err != nil {
		return err
	}

	integrityKeyServer, err := m.Transact(method+"/integServ", 1,
		secretVal, hashVal, sessionId, uint32le(integrityKeyLen))
	if err != nil {
		return err
	}

	response.Tests = append(response.Tests, kdfCompTestResponse{
		ID:                     test.ID,
		InitialIvClientHex:     hex.EncodeToString(initialIvClient[0]),
		InitialIvServerHex:     hex.EncodeToString(initialIvServer[0]),
		EncryptionKeyClientHex: hex.EncodeToString(encryptionKeyClient[0]),
		EncryptionKeyServerHex: hex.EncodeToString(encryptionKeyServer[0]),
		IntegrityKeyClientHex:  hex.EncodeToString(integrityKeyClient[0]),
		IntegritykeyServerHex:  hex.EncodeToString(integrityKeyServer[0]),
	})

	return nil
}

func HandleSRTP(test kdfCompTest, m Transactable, method string, group kdfCompTestGroup, response *kdfCompTestGroupResponse) error {
	// See https://pages.nist.gov/ACVP/draft-celi-acvp-kdf-srtp.html
	masterKey, err := hex.DecodeString(test.MasterKeyHex)
	if err != nil {
		return err
	}

	masterSalt, err := hex.DecodeString(test.MasterSaltHex)
	if err != nil {
		return err
	}

	srtpIndex, err := strconv.ParseUint(test.IndexHex, 16, 48)
	if err != nil {
		return err
	}

	srtcpIndex, err := strconv.ParseUint(test.SRTCPIndexHex, 16, 48)
	if err != nil {
		return err
	}

	// An empty KDR means a rate of zero.
	var kdr uint64
	if len(group.KDRHex) != 0 {
		kdr, err = strconv.ParseUint(group.KDRHex, 16, 32)
		if err != nil {
			return err
		}
	}

	const (
		authKeyLen = 20
		saltLen    = 14
	)
	encryptionKeyLen := group.AESKeyBits / 8

	resp := kdfCompTestResponse{ID: test.ID}
	for _, key := range []struct {
		label  byte
		index  uint64
		outLen uint32
		out    *string
	}{
		{0, srtpIndex, encryptionKeyLen, &resp.SRTPKeHex},
		{1, srtpIndex, authKeyLen, &resp.SRTPKaHex},
		{2, srtpIndex, saltLen, &resp.SRTPKsHex},
		{3, srtcpIndex, encryptionKeyLen, &resp.SRTCPKeHex},
		{4, srtcpIndex, authKeyLen, &resp.SRTCPKaHex},
		{5, srtcpIndex, saltLen, &resp.SRTCPKsHex},
	} {
		var index [8]byte
		NativeEndian.PutUint64(index[:], key.index)
		result, err := m.Transact(method, 1, masterKey, masterSalt, []byte{key.label}, index[:], uint32le(uint32(kdr)), uint32le(key.outLen))
		if err != nil {
			return err
		}
		*key.out = hex.EncodeToString(result[0])
	}

	response.Tests = append(response.Tests, resp)
	return nil
}

func (k *kdfComp) Process(vectorSet []byte, m Transactable) (interface{}, error) {
	var parsed kdfCompVectorSet
	if err := json.Unmarshal(vectorSet, &parsed); err != nil {
		return nil, err
	}

	// See https://pages.nist.gov/ACVP/draft-celi-acvp-kdf-tls.html
	var ret []kdfCompTestGroupResponse
	for _, group := range parsed.Groups {
		response := kdfCompTestGroupResponse{
			ID: group.ID,
		}

		method, err := ProcessHeader(parsed.Mode, k, group)
		if err != nil {
			return nil, err
		}

		for _, test := range group.Tests {
			if parsed.Mode == "ssh" {
				err = HandleSSH(test, k, m, method, group, &response)
			} else if parsed.Mode == "srtp" {
				err = HandleSRTP(test, m, method, group, &response)
			} else if parsed.Mode == "tls" || parsed.Mode == "KDF" {
				err = HandleTLS(test, k, m, method, group, &response)
			} else {
				err = fmt.Errorf("unsupported vector mode %s in group %d", parsed.Mode, group.ID)
			}

			if err != nil {
				return nil, err
			}
		}

		ret = append(ret, response)
	}

	return ret, nil
}
