// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point addition on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jadd_alt(uint64_t p3[static 18],
//                              const uint64_t p1[static 18],
//                              const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1, RDX = p2
// Microsoft x64 ABI:   RCX = p3, RDX = p1, R8 = p2
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jadd_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jadd_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jadd_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Pointer-offset pairs for inputs and outputs
// These assume rdi = p3, rsi = p1 and rcx = p2,
// which needs to be set up explicitly before use.
// The rdi value never changes, however.

#define x_1 rsi+0
#define y_1 rsi+NUMSIZE
#define z_1 rsi+(2*NUMSIZE)

#define x_2 rcx+0
#define y_2 rcx+NUMSIZE
#define z_2 rcx+(2*NUMSIZE)

#define x_3 rdi+0
#define y_3 rdi+NUMSIZE
#define z_3 rdi+(2*NUMSIZE)

// In one place it's convenient to use another register
// since the squaring function overwrites rcx

#define z_2_alt rsi+(2*NUMSIZE)

// Pointer-offset pairs for temporaries, with some aliasing
// NSPACE is the total stack needed for these temporaries

#define z2sq rsp+(NUMSIZE*0)
#define xd rsp+(NUMSIZE*0)
#define resz rsp+(NUMSIZE*0)

#define y1a rsp+(NUMSIZE*1)

#define y2a rsp+(NUMSIZE*2)
#define yd rsp+(NUMSIZE*2)

#define z1sq rsp+(NUMSIZE*3)
#define zz rsp+(NUMSIZE*3)
#define zzx2 rsp+(NUMSIZE*3)

#define x1a rsp+(NUMSIZE*4)
#define zzx1 rsp+(NUMSIZE*4)
#define t2 rsp+(NUMSIZE*4)
#define resy rsp+(NUMSIZE*4)

#define x2a rsp+(NUMSIZE*5)
#define t1 rsp+(NUMSIZE*5)

#define ww rsp+(NUMSIZE*6)
#define resx rsp+(NUMSIZE*6)

// Temporaries for the actual input pointers

#define input_x [rsp+(NUMSIZE*7)]
#define input_y [rsp+(NUMSIZE*7+8)]

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// rsp+352 for the low half of the product

#define NSPACE 400

// Corresponds to bignum_mul_p384_alt, without its initial "mov rcx, rdx",
// with the low half of the product stored at rsp+352

#define mul_p384(P0,P1,P2)                      \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2];                  \
        mov    [rsp+352],rax;                   \
        mov    rbx,rdx;                         \
        xor    ebp,ebp;                         \
        xor    r14d,r14d;                       \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2+0x8];              \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r14,r14;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2];                  \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r14,0;                           \
        mov    [rsp+360],rbx;               \
        xor    ebx,ebx;                         \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2+0x10];             \
        add    rbp,rax;                         \
        adc    r14,rdx;                         \
        adc    rbx,rbx;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2+0x8];              \
        add    rbp,rax;                         \
        adc    r14,rdx;                         \
        adc    rbx,0;                           \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2];                  \
        add    rbp,rax;                         \
        adc    r14,rdx;                         \
        adc    rbx,0;                           \
        mov    [rsp+368],rbp;              \
        xor    ebp,ebp;                         \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2+0x18];             \
        add    r14,rax;                         \
        adc    rbx,rdx;                         \
        adc    rbp,rbp;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2+0x10];             \
        add    r14,rax;                         \
        adc    rbx,rdx;                         \
        adc    rbp,0;                           \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2+0x8];              \
        add    r14,rax;                         \
        adc    rbx,rdx;                         \
        adc    rbp,0;                           \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2];                  \
        add    r14,rax;                         \
        adc    rbx,rdx;                         \
        adc    rbp,0;                           \
        mov    [rsp+376],r14;              \
        xor    r8d,r8d;                         \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2+0x20];             \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,r8;                           \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2+0x18];             \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,0;                            \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2+0x10];             \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,0;                            \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2+0x8];              \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,0;                            \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2];                  \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,0;                            \
        mov    [rsp+384],rbx;              \
        xor    r9d,r9d;                         \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P2+0x28];             \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,r9;                           \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2+0x20];             \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,0;                            \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2+0x18];             \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,0;                            \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2+0x10];             \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,0;                            \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2+0x8];              \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,0;                            \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2];                  \
        add    rbp,rax;                         \
        adc    r8,rdx;                          \
        adc    r9,0;                            \
        mov    [rsp+392],rbp;              \
        xor    r10d,r10d;                       \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P2+0x28];             \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,r10;                         \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2+0x20];             \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,0;                           \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2+0x18];             \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,0;                           \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2+0x10];             \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,0;                           \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2+0x8];              \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,0;                           \
        xor    r11d,r11d;                       \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P2+0x28];             \
        add    r9,rax;                          \
        adc    r10,rdx;                         \
        adc    r11,r11;                         \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2+0x20];             \
        add    r9,rax;                          \
        adc    r10,rdx;                         \
        adc    r11,0;                           \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2+0x18];             \
        add    r9,rax;                          \
        adc    r10,rdx;                         \
        adc    r11,0;                           \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2+0x10];             \
        add    r9,rax;                          \
        adc    r10,rdx;                         \
        adc    r11,0;                           \
        xor    r12d,r12d;                       \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P2+0x28];             \
        add    r10,rax;                         \
        adc    r11,rdx;                         \
        adc    r12,r12;                         \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2+0x20];             \
        add    r10,rax;                         \
        adc    r11,rdx;                         \
        adc    r12,0;                           \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2+0x18];             \
        add    r10,rax;                         \
        adc    r11,rdx;                         \
        adc    r12,0;                           \
        xor    r13d,r13d;                       \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P2+0x28];             \
        add    r11,rax;                         \
        adc    r12,rdx;                         \
        adc    r13,r13;                         \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2+0x20];             \
        add    r11,rax;                         \
        adc    r12,rdx;                         \
        adc    r13,0;                           \
        mov    rax,[P1+0x28];                   \
        mul    QWORD PTR [P2+0x28];             \
        add    r12,rax;                         \
        adc    r13,rdx;                         \
        mov    rax,r8;                          \
        shl    rax,32;                          \
        mov    rbx,r9;                          \
        shld   rbx,r8,32;                       \
        mov    rcx,r10;                         \
        shld   rcx,r9,32;                       \
        mov    rdx,r11;                         \
        shld   rdx,r10,32;                      \
        mov    rbp,r12;                         \
        shld   rbp,r11,32;                      \
        mov    rsi,r13;                         \
        shld   rsi,r12,32;                      \
        mov    r14,r13;                         \
        shr    r14,32;                          \
        xor    r15d,r15d;                       \
        sub    r15,rax;                         \
        sbb    rax,rbx;                         \
        sbb    rbx,rcx;                         \
        sbb    rcx,rdx;                         \
        sbb    rdx,rbp;                         \
        sbb    rbp,rsi;                         \
        sbb    rsi,r14;                         \
        sbb    r14,0;                           \
        add    r15,[rsp+352];                   \
        adc    rax,[rsp+360];               \
        adc    rbx,[rsp+368];              \
        adc    rcx,[rsp+376];              \
        adc    rdx,[rsp+384];              \
        adc    rbp,[rsp+392];              \
        adc    rsi,0;                           \
        adc    r14,0;                           \
        add    r15,r8;                          \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r12;                         \
        adc    rbp,r13;                         \
        adc    rsi,0;                           \
        adc    r14,0;                           \
        add    rbx,r8;                          \
        adc    rcx,r9;                          \
        adc    rdx,r10;                         \
        adc    rbp,r11;                         \
        adc    rsi,r12;                         \
        adc    r14,r13;                         \
        mov    r8d,0;                           \
        adc    r8,r8;                           \
        mov    r9,rsi;                          \
        shl    r9,32;                           \
        mov    r10,r14;                         \
        shld   r10,rsi,32;                      \
        mov    r11,r8;                          \
        shld   r11,r14,32;                      \
        xor    r12d,r12d;                       \
        sub    r12,r9;                          \
        sbb    r9,r10;                          \
        sbb    r10,r11;                         \
        sbb    r11,0;                           \
        add    r12,rsi;                         \
        adc    r9,r14;                          \
        adc    r10,r8;                          \
        adc    r11,0;                           \
        add    r10,rsi;                         \
        adc    r11,r14;                         \
        adc    r8,0;                            \
        add    r15,r12;                         \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r8;                          \
        adc    rbp,0;                           \
        mov    r13d,0;                          \
        adc    r13,r13;                         \
        mov    r9,0xffffffff00000001;           \
        add    r9,r15;                          \
        mov    r10d,0x00000000ffffffff;         \
        adc    r10,rax;                         \
        mov    r11d,1;                          \
        adc    r11,rbx;                         \
        mov    r12,rcx;                         \
        adc    r12,0;                           \
        mov    rsi,rdx;                         \
        adc    rsi,0;                           \
        mov    r14,rbp;                         \
        adc    r14,0;                           \
        adc    r13,-1;                          \
        cmovc  r15,r9;                          \
        cmovc  rax,r10;                         \
        cmovc  rbx,r11;                         \
        cmovc  rcx,r12;                         \
        cmovc  rdx,rsi;                         \
        cmovc  rbp,r14;                         \
        mov    [P0],r15;                        \
        mov    [P0+0x8],rax;                    \
        mov    [P0+0x10],rbx;                   \
        mov    [P0+0x18],rcx;                   \
        mov    [P0+0x20],rdx;                   \
        mov    [P0+0x28],rbp

// Corresponds to bignum_sqr_p384_alt,
// with the low half of the product stored at rsp+352

#define sqr_p384(P0,P1)                         \
        mov    rax,[P1];                        \
        mul    rax;                             \
        mov    [rsp+352],rax;                   \
        mov    rbx,rdx;                         \
        xor    ebp,ebp;                         \
        xor    r14d,r14d;                       \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P1+0x8];              \
        add    rax,rax;                         \
        adc    rdx,rdx;                         \
        adc    r14,0;                           \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r14,0;                           \
        mov    [rsp+360],rbx;               \
        xor    ebx,ebx;                         \
        mov    rax,[P1+0x8];                    \
        mul    rax;                             \
        add    rbp,rax;                         \
        adc    r14,rdx;                         \
        adc    rbx,0;                           \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P1+0x10];             \
        add    rax,rax;                         \
        adc    rdx,rdx;                         \
        adc    rbx,0;                           \
        add    rbp,rax;                         \
        adc    r14,rdx;                         \
        adc    rbx,0;                           \
        mov    [rsp+368],rbp;              \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P1+0x18];             \
        xor    ebp,ebp;                         \
        mov    rcx,rax;                         \
        mov    r15,rdx;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P1+0x10];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    rbp,0;                           \
        add    rcx,rcx;                         \
        adc    r15,r15;                         \
        adc    rbp,rbp;                         \
        add    r14,rcx;                         \
        adc    rbx,r15;                         \
        adc    rbp,0;                           \
        mov    [rsp+376],r14;              \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P1+0x20];             \
        xor    r8d,r8d;                         \
        mov    rcx,rax;                         \
        mov    r15,rdx;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P1+0x18];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    r8,0;                            \
        add    rcx,rcx;                         \
        adc    r15,r15;                         \
        adc    r8,r8;                           \
        add    rbx,rcx;                         \
        adc    rbp,r15;                         \
        adc    r8,0;                            \
        mov    rax,[P1+0x10];                   \
        mul    rax;                             \
        add    rbx,rax;                         \
        adc    rbp,rdx;                         \
        adc    r8,0;                            \
        mov    [rsp+384],rbx;              \
        mov    rax,[P1];                        \
        mul    QWORD PTR [P1+0x28];             \
        xor    r9d,r9d;                         \
        mov    rcx,rax;                         \
        mov    r15,rdx;                         \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P1+0x20];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    r9,0;                            \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P1+0x18];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    r9,0;                            \
        add    rcx,rcx;                         \
        adc    r15,r15;                         \
        adc    r9,r9;                           \
        add    rbp,rcx;                         \
        adc    r8,r15;                          \
        adc    r9,0;                            \
        mov    [rsp+392],rbp;              \
        mov    rax,[P1+0x8];                    \
        mul    QWORD PTR [P1+0x28];             \
        xor    r10d,r10d;                       \
        mov    rcx,rax;                         \
        mov    r15,rdx;                         \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P1+0x20];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    r10,0;                           \
        add    rcx,rcx;                         \
        adc    r15,r15;                         \
        adc    r10,r10;                         \
        add    r8,rcx;                          \
        adc    r9,r15;                          \
        adc    r10,0;                           \
        mov    rax,[P1+0x18];                   \
        mul    rax;                             \
        add    r8,rax;                          \
        adc    r9,rdx;                          \
        adc    r10,0;                           \
        mov    rax,[P1+0x10];                   \
        mul    QWORD PTR [P1+0x28];             \
        xor    r11d,r11d;                       \
        mov    rcx,rax;                         \
        mov    r15,rdx;                         \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P1+0x20];             \
        add    rcx,rax;                         \
        adc    r15,rdx;                         \
        adc    r11,0;                           \
        add    rcx,rcx;                         \
        adc    r15,r15;                         \
        adc    r11,r11;                         \
        add    r9,rcx;                          \
        adc    r10,r15;                         \
        adc    r11,0;                           \
        xor    r12d,r12d;                       \
        mov    rax,[P1+0x18];                   \
        mul    QWORD PTR [P1+0x28];             \
        add    rax,rax;                         \
        adc    rdx,rdx;                         \
        adc    r12,0;                           \
        add    r10,rax;                         \
        adc    r11,rdx;                         \
        adc    r12,0;                           \
        mov    rax,[P1+0x20];                   \
        mul    rax;                             \
        add    r10,rax;                         \
        adc    r11,rdx;                         \
        adc    r12,0;                           \
        xor    r13d,r13d;                       \
        mov    rax,[P1+0x20];                   \
        mul    QWORD PTR [P1+0x28];             \
        add    rax,rax;                         \
        adc    rdx,rdx;                         \
        adc    r13,0;                           \
        add    r11,rax;                         \
        adc    r12,rdx;                         \
        adc    r13,0;                           \
        mov    rax,[P1+0x28];                   \
        mul    rax;                             \
        add    r12,rax;                         \
        adc    r13,rdx;                         \
        mov    rax,r8;                          \
        shl    rax,32;                          \
        mov    rbx,r9;                          \
        shld   rbx,r8,32;                       \
        mov    rcx,r10;                         \
        shld   rcx,r9,32;                       \
        mov    rdx,r11;                         \
        shld   rdx,r10,32;                      \
        mov    rbp,r12;                         \
        shld   rbp,r11,32;                      \
        mov    rsi,r13;                         \
        shld   rsi,r12,32;                      \
        mov    r14,r13;                         \
        shr    r14,32;                          \
        xor    r15d,r15d;                       \
        sub    r15,rax;                         \
        sbb    rax,rbx;                         \
        sbb    rbx,rcx;                         \
        sbb    rcx,rdx;                         \
        sbb    rdx,rbp;                         \
        sbb    rbp,rsi;                         \
        sbb    rsi,r14;                         \
        sbb    r14,0;                           \
        add    r15,[rsp+352];                   \
        adc    rax,[rsp+360];               \
        adc    rbx,[rsp+368];              \
        adc    rcx,[rsp+376];              \
        adc    rdx,[rsp+384];              \
        adc    rbp,[rsp+392];              \
        adc    rsi,0;                           \
        adc    r14,0;                           \
        add    r15,r8;                          \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r12;                         \
        adc    rbp,r13;                         \
        adc    rsi,0;                           \
        adc    r14,0;                           \
        add    rbx,r8;                          \
        adc    rcx,r9;                          \
        adc    rdx,r10;                         \
        adc    rbp,r11;                         \
        adc    rsi,r12;                         \
        adc    r14,r13;                         \
        mov    r8d,0;                           \
        adc    r8,r8;                           \
        mov    r9,rsi;                          \
        shl    r9,32;                           \
        mov    r10,r14;                         \
        shld   r10,rsi,32;                      \
        mov    r11,r8;                          \
        shld   r11,r14,32;                      \
        xor    r12d,r12d;                       \
        sub    r12,r9;                          \
        sbb    r9,r10;                          \
        sbb    r10,r11;                         \
        sbb    r11,0;                           \
        add    r12,rsi;                         \
        adc    r9,r14;                          \
        adc    r10,r8;                          \
        adc    r11,0;                           \
        add    r10,rsi;                         \
        adc    r11,r14;                         \
        adc    r8,0;                            \
        add    r15,r12;                         \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r8;                          \
        adc    rbp,0;                           \
        mov    r13d,0;                          \
        adc    r13,r13;                         \
        mov    r9,0xffffffff00000001;           \
        add    r9,r15;                          \
        mov    r10d,0x00000000ffffffff;         \
        adc    r10,rax;                         \
        mov    r11d,1;                          \
        adc    r11,rbx;                         \
        mov    r12,rcx;                         \
        adc    r12,0;                           \
        mov    rsi,rdx;                         \
        adc    rsi,0;                           \
        mov    r14,rbp;                         \
        adc    r14,0;                           \
        adc    r13,-1;                          \
        cmovc  r15,r9;                          \
        cmovc  rax,r10;                         \
        cmovc  rbx,r11;                         \
        cmovc  rcx,r12;                         \
        cmovc  rdx,rsi;                         \
        cmovc  rbp,r14;                         \
        mov    [P0],r15;                        \
        mov    [P0+0x8],rax;                    \
        mov    [P0+0x10],rbx;                   \
        mov    [P0+0x18],rcx;                   \
        mov    [P0+0x20],rdx;                   \
        mov    [P0+0x28],rbp

// Corresponds exactly to bignum_sub_p384

#define sub_p384(P0,P1,P2)                      \
        mov    rax,[P1];                        \
        sub    rax,[P2];                        \
        mov    rdx,[P1+0x8];                    \
        sbb    rdx,[P2+0x8];                    \
        mov    r8,[P1+0x10];                    \
        sbb    r8,[P2+0x10];                    \
        mov    r9,[P1+0x18];                    \
        sbb    r9,[P2+0x18];                    \
        mov    r10,[P1+0x20];                   \
        sbb    r10,[P2+0x20];                   \
        mov    r11,[P1+0x28];                   \
        sbb    r11,[P2+0x28];                   \
        sbb    rcx,rcx;                         \
        mov    esi,0xffffffff;                  \
        and    rcx,rsi;                         \
        xor    rsi,rsi;                         \
        sub    rsi,rcx;                         \
        sub    rax,rsi;                         \
        mov    [P0],rax;                        \
        sbb    rdx,rcx;                         \
        mov    [P0+0x8],rdx;                    \
        sbb    rax,rax;                         \
        and    rcx,rsi;                         \
        neg    rax;                             \
        sbb    r8,rcx;                          \
        mov    [P0+0x10],r8;                    \
        sbb    r9,0x0;                          \
        mov    [P0+0x18],r9;                    \
        sbb    r10,0x0;                         \
        mov    [P0+0x20],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x28],r11

// Additional macros to help with final multiplexing

#define load6(r0,r1,r2,r3,r4,r5,P)              \
        mov     r0, [P];                        \
        mov     r1, [P+8];                      \
        mov     r2, [P+16];                     \
        mov     r3, [P+24];                     \
        mov     r4, [P+32];                     \
        mov     r5, [P+40]

#define store6(P,r0,r1,r2,r3,r4,r5)             \
        mov     [P], r0;                        \
        mov     [P+8], r1;                      \
        mov     [P+16], r2;                     \
        mov     [P+24], r3;                     \
        mov     [P+32], r4;                     \
        mov     [P+40], r5;                     \

#define czload6(r0,r1,r2,r3,r4,r5,P)            \
        cmovz   r0, [P];                        \
        cmovz   r1, [P+8];                      \
        cmovz   r2, [P+16];                     \
        cmovz   r3, [P+24];                     \
        cmovz   r4, [P+32];                     \
        cmovz   r5, [P+40]

#define muxload6(r0,r1,r2,r3,r4,r5,P0,P1,P2)    \
        mov     r0, [P0];                       \
        cmovb   r0, [P1];                       \
        cmovnbe r0, [P2];                       \
        mov     r1, [P0+8];                     \
        cmovb   r1, [P1+8];                     \
        cmovnbe r1, [P2+8];                     \
        mov     r2, [P0+16];                    \
        cmovb   r2, [P1+16];                    \
        cmovnbe r2, [P2+16];                    \
        mov     r3, [P0+24];                    \
        cmovb   r3, [P1+24];                    \
        cmovnbe r3, [P2+24];                    \
        mov     r4, [P0+32];                    \
        cmovb   r4, [P1+32];                    \
        cmovnbe r4, [P2+32];                    \
        mov     r5, [P0+40];                    \
        cmovb   r5, [P1+40];                    \
        cmovnbe r5, [P2+40]

S2N_BN_SYMBOL(p384_jadd_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save registers and make room on stack for temporary variables
// Put the input arguments in non-volatile places on the stack

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)

        CFI_DEC_RSP(NSPACE)

        mov     input_x, rsi
        mov     input_y, rdx

// Main code, just a sequence of basic field operations
// 8 * multiply + 3 * square + 7 * subtract
        mov     rsi, input_y
        sqr_p384(z2sq,z_2_alt)
        mov     rsi, input_x
        mov     rcx, input_y
        mul_p384(y1a,z_2,y_1)
        mov     rsi, input_x
        mov     rcx, input_y
        mul_p384(y2a,z_1,y_2)
        mov     rsi, input_x
        sqr_p384(z1sq,z_1)
        mov     rsi, input_x
        mul_p384(x1a,z2sq,x_1)
        mov     rcx, input_y
        mul_p384(x2a,z1sq,x_2)
        mul_p384(y1a,z2sq,y1a)
        sub_p384(xd,x2a,x1a)
        mul_p384(y2a,z1sq,y2a)
        sub_p384(yd,y2a,y1a)
        sqr_p384(zz,xd)
        sqr_p384(ww,yd)
        mul_p384(zzx1,zz,x1a)
        mul_p384(zzx2,zz,x2a)
        sub_p384(resx,ww,zzx1)
        sub_p384(t1,zzx2,zzx1)
        sub_p384(resx,resx,zzx2)
        mov     rsi, input_x
        mul_p384(xd,xd,z_1)
        mul_p384(t1,t1,y1a)
        sub_p384(t2,zzx1,resx)
        mov     rcx, input_y
        mul_p384(resz,xd,z_2)
        mul_p384(t2,yd,t2)
        sub_p384(resy,t2,t1)

// Load in the z coordinates of the inputs to check for P1 = 0 and P2 = 0
// The condition codes get set by a comparison (P2 != 0) - (P1 != 0)
// So "NBE" <=> ~(CF \/ ZF) <=> P1 = 0 /\ ~(P2 = 0)
// and "B"  <=> CF          <=> ~(P1 = 0) /\ P2 = 0
// and "Z"  <=> ZF          <=> (P1 = 0 <=> P2 = 0)
// Multiplex the z outputs accordingly and re-store in resz

        mov     rcx, input_y
        load6(r8,r9,r10,r11,rbx,rbp,z_2)
        mov     rax, r8
        mov     rdx, r9
        or      rax, r10
        or      rdx, r11
        or      rax, rbx
        or      rdx, rbp
        or      rax, rdx
        neg     rax
        sbb     rax, rax

        mov     rsi, input_x
        load6(r12,r13,r14,r15,rdx,rcx,z_1)
        cmovz   r8, r12
        cmovz   r9, r13
        cmovz   r10, r14
        cmovz   r11, r15
        cmovz   rbx, rdx
        cmovz   rbp, rcx
        or      r12, r13
        or      r14, r15
        or      rdx, rcx
        or      r12, r14
        or      rdx, r12
        neg     rdx
        sbb     rdx, rdx

        cmp     rax, rdx

        czload6(r8,r9,r10,r11,rbx,rbp,resz)
        store6(resz,r8,r9,r10,r11,rbx,rbp)

// Multiplex the x and y outputs too, keeping the results in registers

        mov     rcx, input_y
        mov     rsi, input_x
        muxload6(r8,r9,r10,r11,rbx,rbp,resx,x_1,x_2)
        muxload6(r12,r13,r14,r15,rdx,rax,resy,y_1,y_2)

// Finally store back the multiplexed values

        store6(x_3,r8,r9,r10,r11,rbx,rbp)
        load6(r8,r9,r10,r11,rbx,rbp,resz)
        store6(y_3,r12,r13,r14,r15,rdx,rax)
        store6(z_3,r8,r9,r10,r11,rbx,rbp)

// Restore stack and registers

        CFI_INC_RSP(NSPACE)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jadd_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
