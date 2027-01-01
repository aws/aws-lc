#!/usr/bin/env perl
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Montgomery multiplication and squaring modulo the order n of the NIST P-521
# group, R = 2^576. n < 2^521 leaves 55 spare bits in the top word, so each
# CIOS round keeps T < a + n < 2n < R and needs no overflow word: the
# "no-carry" Montgomery multiplication of G. Botrel and Y. El Housni, "Faster
# Montgomery multiplication and Multi-Scalar-Multiplication for SNARKs",
# TCHES 2023(3), 504-521, https://doi.org/10.46586/tches.v2023.i3.504-521.

use strict;
use warnings;
use FindBin;
my ($flavour, $output) = @ARGV;
die "usage: $0 flavour output\n" unless defined $output;
open STDOUT, "|-", $^X, "$FindBin::Bin/../../../perlasm/arm-xlate.pl",
    $flavour, $output or die "arm-xlate: $!";
print "#include <openssl/arm_arch.h>\n";

# Canonical inputs, canonical output; all input/output aliases allowed. No
# secret-dependent branches or addresses. x18 and x30 are never modified.
my $n_neg_inv = "1d2f5ccd79a995c7";  # -1/n mod 2^64
my @n = ("bb6fb71e91386409", "3bb5c9b8899c47ae", "7fcc0148f709a5d0",
         "51868783bf2f966b", "fffffffffffffffa", "ffffffffffffffff",
         "ffffffffffffffff", "ffffffffffffffff", "00000000000001ff");

sub constant {
    my ($reg, $hex) = @_;
    # Hex strings avoid dependence on the generator host's integer width.
    print "    mov $reg,#0x", substr($hex,12,4), "\n";
    for my $part (1..3) {
        my $word = substr($hex,12-4*$part,4);
        print "    movk $reg,#0x$word,lsl#",16*$part,"\n" if $word ne "0000";
    }
}

# Common frame for the kernels. Neither needs stack scratch.
sub save_n521_regs {
    print "    stp x19,x20,[sp,#-80]!\n.cfi_def_cfa_offset 80\n.cfi_offset x19,-80\n.cfi_offset x20,-72\n";
    for my $i (1..4) {
        my ($r,$offset) = (19+2*$i,16*$i);
        print "    stp x$r,x",$r+1,",[sp,#$offset]\n.cfi_offset x$r,",$offset-80,"\n.cfi_offset x",$r+1,",",$offset-72,"\n";
    }
}

sub restore_n521_regs {
    for my $i (1..4) {
        my ($r,$offset) = (19+2*$i,16*$i);
        print "    ldp x$r,x",$r+1,",[sp,#$offset]\n.cfi_restore x$r\n.cfi_restore x",$r+1,"\n";
    }
    print "    ldp x19,x20,[sp],#80\n.cfi_restore x19\n.cfi_restore x20\n";
}

{
    my $name = "ec_mul_montgomery_n521";
    my $k = 9;
    my @a = map {"x$_"} (3..11);
    my @t = map {"x$_"} (12..17,19..22);
    my ($tmp,$m,$bi,$qptr,$qtmp) = ("x23","x24","x25","x26","x27");
    my $q_at = sub {
        my ($j) = @_;
        # The upper order words are small constants or all ones. Keep
        # all-ones in x28; load only the four irregular words from rodata.
        return "x28" if $j >= 5 && $j <= 7;
        if ($j == 4) { print "    mov $qtmp,#-6\n"; }
        elsif ($j == 8) { print "    mov $qtmp,#511\n"; }
        else { print "    ldr $qtmp,[$qptr,#",8*$j,"]\n"; }
        return $qtmp;
    };
    print ".text\n.globl $name\n.type $name,%function\n.align 4\n$name:\n.cfi_startproc\n    AARCH64_VALID_CALL_TARGET\n";
    save_n521_regs();
    for (my $j=0; $j+1<$k; $j+=2) {
        print "    ldp $a[$j],$a[$j+1],[x1,#",8*$j,"]\n";
    }
    print "    ldr $a[$k-1],[x1,#",8*($k-1),"]\n";
    constant("x1",$n_neg_inv);
    print "    adrp $qptr,:pg_hi21:.Ln521_nocarry\n    add $qptr,$qptr,:lo12:.Ln521_nocarry\n    mov x28,#-1\n";
    for my $i (0..$k-1) {
        print "    // Product row $i.\n    ldr $bi,[x2,#",8*$i,"]\n";
        for my $j (0..$k-1) {
            if ($i == 0) { print "    mul $t[$j],$a[$j],$bi\n"; }
            else {
                my $add = $j == 0 ? "adds" : "adcs";
                print "    mul $tmp,$a[$j],$bi\n    $add $t[$j],$t[$j],$tmp\n";
            }
            # Later high products cannot affect the low word.
            print "    mul $m,$t[0],x1\n" if $j == 0;
        }
        print "    adc $t[$k],xzr,xzr\n" if $i != 0;
        for my $j (0..$k-1) {
            my $add = $j == 0 ? "adds" : $j == $k-1 ? "adc" : "adcs";
            my $acc = $j == $k-1 && $i == 0 ? "xzr" : $t[$j+1];
            print "    umulh $tmp,$a[$j],$bi\n    $add $t[$j+1],$acc,$tmp\n";
        }
        # Low word cancels with carry iff it was nonzero. Discard it.
        print "    cmp $t[0],#1\n";
        for my $j (1..$k-1) {
            my $qj = $q_at->($j);
            print "    mul $tmp,$m,$qj\n    adcs $t[$j],$t[$j],$tmp\n";
        }
        print "    adc $t[$k],$t[$k],xzr\n";
        for my $j (0..$k-1) {
            my $qj = $q_at->($j);
            my $add = $j == 0 ? "adds" : $j == $k-1 ? "adc" : "adcs";
            print "    umulh $tmp,$m,$qj\n    $add $t[$j],$t[$j+1],$tmp\n";
        }
    }
    # T < 2*n. Reuse dead input registers for a trial subtraction.
    for my $j (0..$k-1) {
        my $qj = $q_at->($j);
        my $sub = $j == 0 ? "subs" : "sbcs";
        print "    $sub $a[$j],$t[$j],$qj\n";
    }
    for my $j (0..$k-1) { print "    csel $t[$j],$a[$j],$t[$j],cs\n"; }
    for (my $j=0; $j+1<$k; $j+=2) {
        print "    stp $t[$j],$t[$j+1],[x0,#",8*$j,"]\n";
    }
    print "    str $t[$k-1],[x0,#",8*($k-1),"]\n";
    restore_n521_regs();
    print ".cfi_def_cfa_offset 0\n    ret\n.cfi_endproc\n.size $name,.-$name\n";
}

print ".section .rodata\n.align 3\n.Ln521_nocarry:\n";
print "    .quad 0x$_\n" for @n[0..3];
close STDOUT or die "arm-xlate failed: $!";
