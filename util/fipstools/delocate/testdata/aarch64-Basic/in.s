	.type foo, %function
	.globl foo
foo:
	// GOT load
	adrp x1, :got:stderr
	ldr x0, [x1, :got_lo12:stderr]

	// GOT load to x0
	adrp x0, :got:stderr
	ldr x1, [x0, :got_lo12:stderr]

	// GOT load with no register move
	adrp x0, :got:stderr
	ldr x0, [x0, :got_lo12:stderr]

	// Address load
	adrp x0, .Llocal_data
	add x1, x0, :lo12:.Llocal_data

	// Address of local symbol with offset
	adrp x10, .Llocal_data2+16
	add x11, x10, :lo12:.Llocal_data2+16

	// Address load with no-op add instruction
	adrp x0, .Llocal_data
	add x0, x0, :lo12:.Llocal_data

	// armcap
	adrp x1, OPENSSL_armcap_P
	ldr w2, [x1, :lo12:OPENSSL_armcap_P]

	// armcap to x30
	adrp x30, OPENSSL_armcap_P
	ldr w2, [x30, :lo12:OPENSSL_armcap_P]

	// armcap to w0
	adrp x0, OPENSSL_armcap_P
	ldr w1, [x1, :lo12:OPENSSL_armcap_P]

	// Load from local symbol
	adrp x10, .Llocal_data2
	ldr q0, [x10, :lo12:.Llocal_data2]

	// Load from local symbol with sign extension
	adrp x10, .Llocal_data2
	ldrsw x0, [x10, :lo12:.Llocal_data2]

	bl local_function

	bl remote_function

	bl bss_symbol_bss_get

	// Regression test for a two-digit index.
	ld1 { v1.b }[10], [x9]

	// Ensure that registers aren't interpreted as symbols.
	add x0, x0
	add x12, x12
	add w0, x0
	add w12, x12
	add d0, d0
	add d12, d12
	add q0, q0
	add q12, q12
	add s0, s0
	add s12, s12
	add h0, h0
	add h12, h12
	add b0, b0
	add b12, b12

	// But 'y' is not a register prefix so far, so these should be
	// processed as symbols.
	add y0, y0
	add y12, y12

	// Make sure that the magic extension constants are recognised rather
	// than being interpreted as symbols.
	add w0, w1, b2, uxtb
	add w0, w1, b2, uxth
	add w0, w1, b2, uxtw
	add w0, w1, b2, uxtx
	add w0, w1, b2, sxtb
	add w0, w1, b2, sxth
	add w0, w1, b2, sxtw
	add w0, w1, b2, sxtx

	// Test other shifts
	add x0, x1, x2, lsl #2
	add x0, x1, x2, lsr #2
	ldr x0, [x1, x2, asl #3]
	add x0, x1, x2, asr #2
	add x0, x1, x2, ror #2
	add x0, x1, x2, rol #2

	// Make sure we can parse different immediates
	add x22, sp, #(13*32)
	add x22, sp, #(13*32)+96
	add x22, sp, #(13*32)+96*32

	// Ensure BORINGSSL_bcm_text_[end,start] are loaded through helper functions
	adrp x4, :got:BORINGSSL_bcm_text_start
	adrp x5, :got:BORINGSSL_bcm_text_end

	// Aarch64 SVE2 added these forms:
	ld1d { z1.d }, p0/z, [x13, x11, lsl #3]
	ld1b { z11.b }, p15/z, [x10, #1, mul vl]

	// Test msl special argument handling
	movi v0.2d, #0xff, msl #8
	movi v1.2d, #0x42, msl #16
	movi v2.2d, #0x1, msl #0

	// Floating-point immediate moves must not be misinterpreted as
	// symbol references (regression test for GCC 15 -O3 on aarch64).
	fmov v8.4s, #2.0e+0
	fmov v4.4s, #2.0
	fmov v0.4s, #-1.0e+0
	fmov v1.4s, #0.5
	fmov d0, #2.0e+0
	fmov d1, x0

	// s2n-bignum's AES-XTS stack adjustment after preprocessing: a
	// parenthesized sum inside the immediate, and the same sum as a CFI
	// directive argument, on one line.
	sub sp, sp, #((32 + 64)+0) ; .cfi_adjust_cfa_offset (32 + 64)
	add sp, sp, #((32 + 64)+0) ; .cfi_adjust_cfa_offset -(32 + 64)

local_function:

// BSS data
.type bss_symbol,@object
.section .bss.bss_symbol,"aw",@nobits
bss_symbol:
.word 0
.size bss_symbol, 4
