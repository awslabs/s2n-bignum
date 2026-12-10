// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point addition on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jadd(uint64_t p3[static 18], const uint64_t p1[static 18],
//                          const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1, RDX = p2
// Microsoft x64 ABI:   RCX = p3, RDX = p1, R8 = p2
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jadd)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jadd)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jadd)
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

#define y2a rsp+(NUMSIZE*0)
#define yd rsp+(NUMSIZE*0)

#define z1sq rsp+(NUMSIZE*1)
#define zz rsp+(NUMSIZE*1)
#define zzx2 rsp+(NUMSIZE*1)

#define y1a rsp+(NUMSIZE*2)

#define z2sq rsp+(NUMSIZE*3)
#define xd rsp+(NUMSIZE*3)
#define resz rsp+(NUMSIZE*3)

#define x2a rsp+(NUMSIZE*4)
#define t1 rsp+(NUMSIZE*4)

#define x1a rsp+(NUMSIZE*5)
#define zzx1 rsp+(NUMSIZE*5)
#define t2 rsp+(NUMSIZE*5)
#define resy rsp+(NUMSIZE*5)

#define ww rsp+(NUMSIZE*6)
#define resx rsp+(NUMSIZE*6)

// Temporaries for the actual input pointers

#define input_x [rsp+(NUMSIZE*7)]
#define input_y [rsp+(NUMSIZE*7+8)]

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// rsp+352 for the low half of the product

#define NSPACE 400

// Corresponds to bignum_mul_p384, without its initial "mov rcx, rdx",
// with the low half of the product stored at rsp+352

#define mul_p384(P0,P1,P2)                      \
        mov    rdx,[P2];                        \
        xor    ebp,ebp;                         \
        mulx   r9,r8,[P1];                      \
        mov    [rsp+352],r8;                    \
        mulx   r10,rbx,[P1+0x8];                \
        adcx   r9,rbx;                          \
        mulx   r11,rbx,[P1+0x10];               \
        adcx   r10,rbx;                         \
        mulx   r12,rbx,[P1+0x18];               \
        adcx   r11,rbx;                         \
        mulx   r13,rbx,[P1+0x20];               \
        adcx   r12,rbx;                         \
        mulx   r8,rbx,[P1+0x28];                \
        adcx   r13,rbx;                         \
        adcx   r8,rbp;                          \
        mov    rdx,[P2+0x8];                    \
        xor    ebp,ebp;                         \
        mulx   rbx,rax,[P1];                    \
        adcx   r9,rax;                          \
        adox   r10,rbx;                         \
        mov    [rsp+360],r9;                \
        mulx   rbx,rax,[P1+0x8];                \
        adcx   r10,rax;                         \
        adox   r11,rbx;                         \
        mulx   rbx,rax,[P1+0x10];               \
        adcx   r11,rax;                         \
        adox   r12,rbx;                         \
        mulx   rbx,rax,[P1+0x18];               \
        adcx   r12,rax;                         \
        adox   r13,rbx;                         \
        mulx   rbx,rax,[P1+0x20];               \
        adcx   r13,rax;                         \
        adox   r8,rbx;                          \
        mulx   r9,rax,[P1+0x28];                \
        adcx   r8,rax;                          \
        adox   r9,rbp;                          \
        adcx   r9,rbp;                          \
        mov    rdx,[P2+0x10];                   \
        xor    ebp,ebp;                         \
        mulx   rbx,rax,[P1];                    \
        adcx   r10,rax;                         \
        adox   r11,rbx;                         \
        mov    [rsp+368],r10;              \
        mulx   rbx,rax,[P1+0x8];                \
        adcx   r11,rax;                         \
        adox   r12,rbx;                         \
        mulx   rbx,rax,[P1+0x10];               \
        adcx   r12,rax;                         \
        adox   r13,rbx;                         \
        mulx   rbx,rax,[P1+0x18];               \
        adcx   r13,rax;                         \
        adox   r8,rbx;                          \
        mulx   rbx,rax,[P1+0x20];               \
        adcx   r8,rax;                          \
        adox   r9,rbx;                          \
        mulx   r10,rax,[P1+0x28];               \
        adcx   r9,rax;                          \
        adox   r10,rbp;                         \
        adcx   r10,rbp;                         \
        mov    rdx,[P2+0x18];                   \
        xor    ebp,ebp;                         \
        mulx   rbx,rax,[P1];                    \
        adcx   r11,rax;                         \
        adox   r12,rbx;                         \
        mov    [rsp+376],r11;              \
        mulx   rbx,rax,[P1+0x8];                \
        adcx   r12,rax;                         \
        adox   r13,rbx;                         \
        mulx   rbx,rax,[P1+0x10];               \
        adcx   r13,rax;                         \
        adox   r8,rbx;                          \
        mulx   rbx,rax,[P1+0x18];               \
        adcx   r8,rax;                          \
        adox   r9,rbx;                          \
        mulx   rbx,rax,[P1+0x20];               \
        adcx   r9,rax;                          \
        adox   r10,rbx;                         \
        mulx   r11,rax,[P1+0x28];               \
        adcx   r10,rax;                         \
        adox   r11,rbp;                         \
        adcx   r11,rbp;                         \
        mov    rdx,[P2+0x20];                   \
        xor    ebp,ebp;                         \
        mulx   rbx,rax,[P1];                    \
        adcx   r12,rax;                         \
        adox   r13,rbx;                         \
        mov    [rsp+384],r12;              \
        mulx   rbx,rax,[P1+0x8];                \
        adcx   r13,rax;                         \
        adox   r8,rbx;                          \
        mulx   rbx,rax,[P1+0x10];               \
        adcx   r8,rax;                          \
        adox   r9,rbx;                          \
        mulx   rbx,rax,[P1+0x18];               \
        adcx   r9,rax;                          \
        adox   r10,rbx;                         \
        mulx   rbx,rax,[P1+0x20];               \
        adcx   r10,rax;                         \
        adox   r11,rbx;                         \
        mulx   r12,rax,[P1+0x28];               \
        adcx   r11,rax;                         \
        adox   r12,rbp;                         \
        adcx   r12,rbp;                         \
        mov    rdx,[P2+0x28];                   \
        xor    ebp,ebp;                         \
        mulx   rbx,rax,[P1];                    \
        adcx   r13,rax;                         \
        adox   r8,rbx;                          \
        mov    [rsp+392],r13;              \
        mulx   rbx,rax,[P1+0x8];                \
        adcx   r8,rax;                          \
        adox   r9,rbx;                          \
        mulx   rbx,rax,[P1+0x10];               \
        adcx   r9,rax;                          \
        adox   r10,rbx;                         \
        mulx   rbx,rax,[P1+0x18];               \
        adcx   r10,rax;                         \
        adox   r11,rbx;                         \
        mulx   rbx,rax,[P1+0x20];               \
        adcx   r11,rax;                         \
        adox   r12,rbx;                         \
        mulx   r13,rax,[P1+0x28];               \
        adcx   r12,rax;                         \
        adox   r13,rbp;                         \
        adcx   r13,rbp;                         \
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

// Corresponds to bignum_sqr_p384,
// with the low half of the product stored at rsp+352

#define sqr_p384(P0,P1)                         \
        mov    rdx,[P1];                        \
        mulx   rbp,rbx,[P1+0x8];                \
        mulx   r15,r14,[P1+0x18];               \
        mulx   r8,r13,[P1+0x28];                \
        mov    rdx,[P1+0x18];                   \
        mulx   r10,r9,[P1+0x20];                \
        xor    r12d,r12d;                       \
        mov    rdx,[P1+0x10];                   \
        mulx   rcx,rax,[P1];                    \
        adcx   rbp,rax;                         \
        adox   r14,rcx;                         \
        mulx   rcx,rax,[P1+0x8];                \
        adcx   r14,rax;                         \
        adox   r15,rcx;                         \
        mov    rdx,[P1+0x8];                    \
        mulx   rcx,rax,[P1+0x18];               \
        adcx   r15,rax;                         \
        adox   r13,rcx;                         \
        mulx   rcx,rax,[P1+0x20];               \
        adcx   r13,rax;                         \
        adox   r8,rcx;                          \
        mulx   rcx,rax,[P1+0x28];               \
        adcx   r8,rax;                          \
        adox   r9,rcx;                          \
        adcx   r9,r12;                          \
        adox   r10,r12;                         \
        adcx   r10,r12;                         \
        xor    r12d,r12d;                       \
        mov    rdx,[P1+0x20];                   \
        mulx   rcx,rax,[P1];                    \
        adcx   r15,rax;                         \
        adox   r13,rcx;                         \
        mov    rdx,[P1+0x10];                   \
        mulx   rcx,rax,[P1+0x18];               \
        adcx   r13,rax;                         \
        adox   r8,rcx;                          \
        mulx   rcx,rax,[P1+0x20];               \
        adcx   r8,rax;                          \
        adox   r9,rcx;                          \
        mulx   rcx,rax,[P1+0x28];               \
        adcx   r9,rax;                          \
        adox   r10,rcx;                         \
        mov    rdx,[P1+0x18];                   \
        mulx   r11,rax,[P1+0x28];               \
        adcx   r10,rax;                         \
        adox   r11,r12;                         \
        mov    rdx,[P1+0x20];                   \
        mulx   r12,rax,[P1+0x28];               \
        adcx   r11,rax;                         \
        mov    eax,0;                           \
        adox   r12,rax;                         \
        adcx   r12,rax;                         \
        xor    eax,eax;                         \
        mov    rdx,[P1];                        \
        mulx   rdx,rax,rdx;                     \
        mov    [rsp+352],rax;                   \
        adcx   rbx,rbx;                         \
        adox   rbx,rdx;                         \
        mov    rdx,[P1+0x8];                    \
        mov    [rsp+360],rbx;               \
        mulx   rdx,rax,rdx;                     \
        adcx   rbp,rbp;                         \
        adox   rbp,rax;                         \
        adcx   r14,r14;                         \
        adox   r14,rdx;                         \
        mov    rdx,[P1+0x10];                   \
        mov    [rsp+368],rbp;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r15,r15;                         \
        adox   r15,rax;                         \
        adcx   r13,r13;                         \
        adox   r13,rdx;                         \
        mov    rdx,[P1+0x18];                   \
        mov    [rsp+376],r14;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r8,r8;                           \
        adox   r8,rax;                          \
        adcx   r9,r9;                           \
        adox   r9,rdx;                          \
        mov    rdx,[P1+0x20];                   \
        mov    [rsp+384],r15;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r10,r10;                         \
        adox   r10,rax;                         \
        adcx   r11,r11;                         \
        adox   r11,rdx;                         \
        mov    rdx,[P1+0x28];                   \
        mov    [rsp+392],r13;              \
        mulx   r13,rax,rdx;                     \
        adcx   r12,r12;                         \
        adox   r12,rax;                         \
        mov    eax,0;                           \
        adcx   r13,rax;                         \
        adox   r13,rax;                         \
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

S2N_BN_SYMBOL(p384_jadd):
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
        mov     rcx, input_y
        mul_p384(y2a,z_1,y_2)
        mov     rsi, input_x
        sqr_p384(z1sq,z_1)
        mov     rsi, input_x
        mov     rcx, input_y
        mul_p384(y1a,z_2,y_1)
        mov     rsi, input_y
        sqr_p384(z2sq,z_2_alt)
        mov     rcx, input_y
        mul_p384(x2a,z1sq,x_2)
        mov     rsi, input_x
        mul_p384(x1a,z2sq,x_1)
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
        sub_p384(t2,zzx1,resx)
        mul_p384(t1,t1,y1a)
        mul_p384(t2,yd,t2)
        mov     rcx, input_y
        mul_p384(resz,xd,z_2)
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

S2N_BN_SIZE_DIRECTIVE(p384_jadd)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
