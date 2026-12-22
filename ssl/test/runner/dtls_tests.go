// Copyright (c) 2016, Google Inc.
// SPDX-License-Identifier: ISC

package runner

import (
	"time"
)

func addDTLSReplayTests() {
	for _, vers := range allVersions(dtls) {
		// Test that sequence number replays are detected.
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "DTLS-Replay-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
			},
			messageCount: 200,
			replayWrites: true,
		})

		// Test the incoming sequence number skipping by values larger
		// than the retransmit window.
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "DTLS-Replay-LargeGaps-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
				Bugs: ProtocolBugs{
					SequenceNumberMapping: func(in uint64) uint64 {
						return in * 1023
					},
				},
			},
			messageCount: 200,
			replayWrites: true,
		})

		// Test the incoming sequence number changing non-monotonically.
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "DTLS-Replay-NonMonotonic-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
				Bugs: ProtocolBugs{
					SequenceNumberMapping: func(in uint64) uint64 {
						// This mapping has numbers counting backwards in groups
						// of 256, and then jumping forwards 511 numbers.
						return in ^ 255
					},
				},
			},
			// This messageCount is large enough to make sure that the SequenceNumberMapping
			// will reach the point where it jumps forwards after stepping backwards.
			messageCount: 500,
			replayWrites: true,
		})
	}
}

// timeouts is the retransmit schedule for BoringSSL. It doubles and
// caps at 60 seconds. On the 13th timeout, it gives up.
var timeouts = []time.Duration{
	1 * time.Second,
	2 * time.Second,
	4 * time.Second,
	8 * time.Second,
	16 * time.Second,
	32 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
}

// shortTimeouts is an alternate set of timeouts which would occur if the
// initial timeout duration was set to 250ms.
var shortTimeouts = []time.Duration{
	250 * time.Millisecond,
	500 * time.Millisecond,
	1 * time.Second,
	2 * time.Second,
	4 * time.Second,
	8 * time.Second,
	16 * time.Second,
	32 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
	60 * time.Second,
}

func addDTLSRetransmitTests() {
	// Test that this is indeed the timeout schedule. Stress all
	// four patterns of handshake.
	//
	// TODO(crbug.com/42290594): Add DTLS 1.3 versions of these tests.
	for _, shortTimeout := range []bool{false, true} {
		for _, partialProgress := range []bool{false, true} {
			partialProgress := partialProgress // Go 1.20: loop variables are shared across iterations.
			var suffix string
			var flags []string
			useTimeouts := timeouts
			if shortTimeout {
				suffix = "-Short"
				flags = []string{"-initial-timeout-duration-ms", "250"}
				useTimeouts = shortTimeouts
			}
			if partialProgress {
				suffix += "-PartialProgress"
			}

			writeFlight := func(c *DTLSController, prev, received, next []DTLSMessage) {
				if len(received) > 0 {
					// Exercise every timeout but the last one (which would fail the
					// connection).
					for _, t := range useTimeouts[:len(useTimeouts)-1] {
						c.AdvanceClock(t)
						c.ReadRetransmit()
						// Release part of the first message to the shim.
						if partialProgress {
							tot := len(next[0].Data)
							c.WriteFragments([]DTLSFragment{next[0].Fragment(tot/3, 2*tot/3)})
						}
					}
				}
				// Finally release the whole flight to the shim.
				c.WriteFlight(next)
			}
			ackFlight := func(c *DTLSController, prev, received []DTLSMessage) {
				// The final flight is retransmitted on receipt of the previous
				// flight. Test the peer is willing to retransmit it several times.
				for i := 0; i < 5; i++ {
					c.WriteFlight(prev)
					c.ReadRetransmit()
				}
			}

			testCases = append(testCases, testCase{
				protocol: dtls,
				name:     "DTLS-Retransmit-Client-TLS12" + suffix,
				config: Config{
					MaxVersion: VersionTLS12,
					Bugs: ProtocolBugs{
						WriteFlightDTLS: writeFlight,
						ACKFlightDTLS:   ackFlight,
					},
				},
				resumeSession: true,
				flags:         append(append([]string(nil), flags...), "-async"),
			})
			testCases = append(testCases, testCase{
				protocol: dtls,
				testType: serverTest,
				name:     "DTLS-Retransmit-Server-TLS12" + suffix,
				config: Config{
					MaxVersion: VersionTLS12,
					Bugs: ProtocolBugs{
						WriteFlightDTLS: writeFlight,
						ACKFlightDTLS:   ackFlight,
					},
				},
				resumeSession: true,
				flags:         append(append([]string(nil), flags...), "-async"),
			})
		}
	}

	// Test that exceeding the timeout schedule hits a read
	// timeout.
	testCases = append(testCases, testCase{
		protocol: dtls,
		name:     "DTLS-Retransmit-Timeout",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				WriteFlightDTLS: func(c *DTLSController, prev, received, next []DTLSMessage) {
					for _, t := range timeouts[:len(timeouts)-1] {
						c.AdvanceClock(t)
						c.ReadRetransmit()
					}
					c.AdvanceClock(timeouts[len(timeouts)-1])
					// The shim should give up at this point.
				},
			},
		},
		resumeSession: true,
		flags:         []string{"-async"},
		shouldFail:    true,
		expectedError: ":READ_TIMEOUT_EXPIRED:",
	})

	// Test that timeout handling has a fudge factor, due to API
	// problems.
	testCases = append(testCases, testCase{
		protocol: dtls,
		name:     "DTLS-Retransmit-Fudge",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				WriteFlightDTLS: func(c *DTLSController, prev, received, next []DTLSMessage) {
					c.AdvanceClock(timeouts[0] - 10*time.Millisecond)
					c.ReadRetransmit()
					c.WriteFlight(next)
				},
			},
		},
		resumeSession: true,
		flags:         []string{"-async"},
	})

	// Test that the final Finished retransmitting isn't
	// duplicated if the peer badly fragments everything.
	testCases = append(testCases, testCase{
		testType: serverTest,
		protocol: dtls,
		name:     "DTLS-Retransmit-Fragmented",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				MaxHandshakeRecordLength: 2,
				ACKFlightDTLS: func(c *DTLSController, prev, received []DTLSMessage) {
					c.WriteFlight(prev)
					c.ReadRetransmit()
				},
			},
		},
		flags: []string{"-async"},
	})

	// Test that the shim can retransmit at different MTUs.
	testCases = append(testCases, testCase{
		protocol: dtls,
		name:     "DTLS-Retransmit-ChangeMTU",
		config: Config{
			MaxVersion: VersionTLS12,
			// Request a client certificate, so the shim has more to send.
			ClientAuth: RequireAnyClientCert,
			Bugs: ProtocolBugs{
				WriteFlightDTLS: func(c *DTLSController, prev, received, next []DTLSMessage) {
					for i, mtu := range []int{300, 301, 302, 303, 299, 298, 297} {
						c.SetMTU(mtu)
						c.AdvanceClock(timeouts[i])
						c.ReadRetransmit()
					}
					c.WriteFlight(next)
				},
			},
		},
		shimCertificate: &rsaChainCertificate,
		flags:           []string{"-async"},
	})

	// If the shim sends the last Finished (server full or client resume
	// handshakes), it must retransmit that Finished when it sees a
	// post-handshake penultimate Finished from the runner. The above tests
	// cover this. Conversely, if the shim sends the penultimate Finished
	// (client full or server resume), test that it does not retransmit.
	testCases = append(testCases, testCase{
		protocol: dtls,
		testType: clientTest,
		name:     "DTLS-StrayRetransmitFinished-ClientFull",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				RetransmitFinished: true,
			},
		},
	})
	testCases = append(testCases, testCase{
		protocol: dtls,
		testType: serverTest,
		name:     "DTLS-StrayRetransmitFinished-ServerResume",
		config: Config{
			MaxVersion: VersionTLS12,
		},
		resumeConfig: &Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				RetransmitFinished: true,
			},
		},
		resumeSession: true,
	})

	// DTLS 1.3 ACK/retransmit tests
	testCases = append(testCases, testCase{
		protocol: dtls,
		name:     "DTLS13-ImmediateACKs",
		config: Config{
			MinVersion: VersionTLS13,
			Bugs: ProtocolBugs{
				ACKEveryRecord: true,
			},
		},
	})
	testCases = append(testCases, testCase{
		protocol: dtls,
		name:     "DTLS12-RejectACKs",
		config: Config{
			MaxVersion: VersionTLS12,
			Bugs: ProtocolBugs{
				ACKEveryRecord: true,
			},
		},
		shouldFail:    true,
		expectedError: ":UNEXPECTED_RECORD:",
	})
}

func addDTLSReorderTests() {
	for _, vers := range allVersions(dtls) {
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "ReorderHandshakeFragments-Small-DTLS-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
				Bugs: ProtocolBugs{
					ReorderHandshakeFragments: true,
					// Small enough that every handshake message is
					// fragmented.
					MaxHandshakeRecordLength: 2,
				},
			},
		})
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "ReorderHandshakeFragments-Large-DTLS-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
				Bugs: ProtocolBugs{
					ReorderHandshakeFragments: true,
					// Large enough that no handshake message is
					// fragmented.
					MaxHandshakeRecordLength: 2048,
				},
			},
		})
		testCases = append(testCases, testCase{
			protocol: dtls,
			name:     "MixCompleteMessageWithFragments-DTLS-" + vers.name,
			config: Config{
				MaxVersion: vers.version,
				Bugs: ProtocolBugs{
					ReorderHandshakeFragments:       true,
					MixCompleteMessageWithFragments: true,
					MaxHandshakeRecordLength:        2,
				},
			},
		})
	}
}
