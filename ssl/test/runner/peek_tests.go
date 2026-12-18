// Copyright (c) 2016, Google Inc.
// SPDX-License-Identifier: ISC

package runner

import (
	"os"
	"strconv"
)

func addPeekTests() {
	// Test SSL_peek works, including on empty records.
	testCases = append(testCases, testCase{
		name:             "Peek-Basic",
		sendEmptyRecords: 1,
		flags:            []string{"-peek-then-read"},
	})

	// Test SSL_peek can drive the initial handshake.
	testCases = append(testCases, testCase{
		name: "Peek-ImplicitHandshake",
		flags: []string{
			"-peek-then-read",
			"-implicit-handshake",
		},
	})

	// Test SSL_peek can discover and drive a renegotiation.
	testCases = append(testCases, testCase{
		name: "Peek-Renegotiate",
		config: Config{
			MaxVersion: VersionTLS12,
		},
		renegotiate: 1,
		flags: []string{
			"-peek-then-read",
			"-renegotiate-freely",
			"-expect-total-renegotiations", "1",
		},
	})

	// Test SSL_peek can discover a close_notify.
	testCases = append(testCases, testCase{
		name: "Peek-Shutdown",
		config: Config{
			Bugs: ProtocolBugs{
				ExpectCloseNotify: true,
			},
		},
		flags: []string{
			"-peek-then-read",
			"-check-close-notify",
		},
	})

	// Test SSL_peek can discover an alert.
	testCases = append(testCases, testCase{
		name: "Peek-Alert",
		config: Config{
			Bugs: ProtocolBugs{
				SendSpuriousAlert: alertRecordOverflow,
			},
		},
		flags:         []string{"-peek-then-read"},
		shouldFail:    true,
		expectedError: ":TLSV1_ALERT_RECORD_OVERFLOW:",
	})

	// Test SSL_peek can handle KeyUpdate.
	testCases = append(testCases, testCase{
		name: "Peek-KeyUpdate",
		config: Config{
			MaxVersion: VersionTLS13,
		},
		sendKeyUpdates:   1,
		keyUpdateRequest: keyUpdateNotRequested,
		flags:            []string{"-peek-then-read"},
	})
}

// addServerPeekTests is created based on |addPeekTests| to test |SSL_peek|.
// For SSL transfer(encode/decode), this tests are converted to test the serialization of
// |ssl->s3->read_buffer| and |ssl->s3->pending_app_data|.
// Below is the difference between |addPeekTests| and |addServerPeekTests|.
//  1. addServerPeekTests uses bssl_shim as server.
//  2. The MaxVersion is set to TLS 1.2. The default one seems TLS 1.3.
//  3. Let Golang TLS client sends messages(len: |maxPlaintext * peek_rounds + 1|) to repeatedly test |SSL_peek|
//     and |SSL_read|.
//     Here, the peek_rounds is just a magic number used to test SSL_peek with more rounds.
//     100 was used but it caused tcp i/o timeouts on macOS and OpenBSD, so it was reduced to 50.
//     50 still caused timeouts on FreeBSD, Windows, NetBSD, and OpenBSD (see github.com/aws/aws-lc/issues/3141),
//     so the default was lowered to 10, then further to 5. The env var override remains for stress testing.
//     CryptoAlg-850?selectedConversation=8749cd07-dcec-44f1-8405-c22aad9fb306.
func addServerPeekTests() {
	const DEFAULT_PEEK_ROUNDS int = 5

	peek_rounds := DEFAULT_PEEK_ROUNDS
	if v := os.Getenv("AWS_LC_SSL_TEST_RUNNER_PEEK_ROUNDS"); len(v) != 0 {
		parsed, err := strconv.ParseInt(v, 10, 32)
		if err != nil {
			panic("AWS_LC_SSL_TEST_RUNNER_PEEK_ROUNDS environment variable value is not a valid base-10 32-bit integer")
		}
		peek_rounds = int(parsed)
	}

	// Test SSL_peek works, including on empty records.
	testCases = append(testCases, testCase{
		testType: serverTest,
		name:     "Peek-Basic-Server",
		config: Config{
			MaxVersion: VersionTLS12,
		},
		messageLen:       maxPlaintext*peek_rounds + 1,
		sendEmptyRecords: 1,
		flags:            []string{"-peek-then-read"},
	})

	// Test SSL_peek can drive the initial handshake.
	testCases = append(testCases, testCase{
		testType: serverTest,
		name:     "Peek-ImplicitHandshake-Server",
		config: Config{
			MinVersion: VersionTLS11,
			MaxVersion: VersionTLS12,
		},
		messageLen: maxPlaintext*peek_rounds + 1,
		flags: []string{
			"-peek-then-read",
			"-implicit-handshake",
		},
	})

	// Test SSL_peek can discover a close_notify.
	testCases = append(testCases, testCase{
		testType: serverTest,
		name:     "Peek-Shutdown-Server",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				ExpectCloseNotify: true,
			},
		},
		messageLen: maxPlaintext*peek_rounds + 1,
		flags: []string{
			"-peek-then-read",
			"-check-close-notify",
		},
	})
}
