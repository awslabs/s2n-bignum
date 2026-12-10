// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Point doubling on NIST curve P-384 in Jacobian coordinates
//
//    extern void p384_jdouble(uint64_t p3[static 18],
//                             const uint64_t p1[static 18]);
//
// Does p3 := 2 * p1 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
//
// Standard x86-64 ABI: RDI = p3, RSI = p1
// Microsoft x64 ABI:   RCX = p3, RDX = p1
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jdouble)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jdouble)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jdouble)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 48

// Pointer-offset pairs for inputs and outputs
// These assume rdi = p3, rsi = p1. The latter stays true
// but mul_p384 and sqr_p384 below modify rdi. Thus, we need
// to save rdi and restore it before the writes to outputs.

#define x_1 rsi+0
#define y_1 rsi+NUMSIZE
#define z_1 rsi+(2*NUMSIZE)

#define x_3 rdi+0
#define y_3 rdi+NUMSIZE
#define z_3 rdi+(2*NUMSIZE)

// Pointer-offset pairs for temporaries, with some aliasing
// NSPACE is the total stack needed for these temporaries

#define t1b rsp+(NUMSIZE*0)
#define t2b rsp+(NUMSIZE*0)
#define t1c rsp+(NUMSIZE*0)

#define z2 rsp+(NUMSIZE*1)
#define y4 rsp+(NUMSIZE*1)

#define t1a rsp+(NUMSIZE*2)
#define x2p rsp+(NUMSIZE*2)
#define dx2 rsp+(NUMSIZE*2)

#define t2a rsp+(NUMSIZE*3)
#define xy2 rsp+(NUMSIZE*3)

#define y2 rsp+(NUMSIZE*4)

#define x4p rsp+(NUMSIZE*5)
#define d rsp+(NUMSIZE*5)

// Temporaries for the actual input pointers

#define input_z [rsp+(NUMSIZE*6)]

// The macros mul_p384 and sqr_p384 below use a 48-byte scratch area at
// rsp+296 for the low half of the product

#define NSPACE 344

// Corresponds to bignum_mul_p384 except for using rdi in place of rsi, without its initial "mov rcx, rdx",
// with the low half of the product stored at rsp+296

#define mul_p384(P0,P1,P2)                      \
        mov    rdx,[P2];                        \
        xor    ebp,ebp;                         \
        mulx   r9,r8,[P1];                      \
        mov    [rsp+296],r8;                    \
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
        mov    [rsp+304],r9;                \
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
        mov    [rsp+312],r10;              \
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
        mov    [rsp+320],r11;              \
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
        mov    [rsp+328],r12;              \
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
        mov    [rsp+336],r13;              \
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
        mov    rdi,r13;                         \
        shld   rdi,r12,32;                      \
        mov    r14,r13;                         \
        shr    r14,32;                          \
        xor    r15d,r15d;                       \
        sub    r15,rax;                         \
        sbb    rax,rbx;                         \
        sbb    rbx,rcx;                         \
        sbb    rcx,rdx;                         \
        sbb    rdx,rbp;                         \
        sbb    rbp,rdi;                         \
        sbb    rdi,r14;                         \
        sbb    r14,0;                           \
        add    r15,[rsp+296];                   \
        adc    rax,[rsp+304];               \
        adc    rbx,[rsp+312];              \
        adc    rcx,[rsp+320];              \
        adc    rdx,[rsp+328];              \
        adc    rbp,[rsp+336];              \
        adc    rdi,0;                           \
        adc    r14,0;                           \
        add    r15,r8;                          \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r12;                         \
        adc    rbp,r13;                         \
        adc    rdi,0;                           \
        adc    r14,0;                           \
        add    rbx,r8;                          \
        adc    rcx,r9;                          \
        adc    rdx,r10;                         \
        adc    rbp,r11;                         \
        adc    rdi,r12;                         \
        adc    r14,r13;                         \
        mov    r8d,0;                           \
        adc    r8,r8;                           \
        mov    r9,rdi;                          \
        shl    r9,32;                           \
        mov    r10,r14;                         \
        shld   r10,rdi,32;                      \
        mov    r11,r8;                          \
        shld   r11,r14,32;                      \
        xor    r12d,r12d;                       \
        sub    r12,r9;                          \
        sbb    r9,r10;                          \
        sbb    r10,r11;                         \
        sbb    r11,0;                           \
        add    r12,rdi;                         \
        adc    r9,r14;                          \
        adc    r10,r8;                          \
        adc    r11,0;                           \
        add    r10,rdi;                         \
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
        mov    rdi,rdx;                         \
        adc    rdi,0;                           \
        mov    r14,rbp;                         \
        adc    r14,0;                           \
        adc    r13,-1;                          \
        cmovc  r15,r9;                          \
        cmovc  rax,r10;                         \
        cmovc  rbx,r11;                         \
        cmovc  rcx,r12;                         \
        cmovc  rdx,rdi;                         \
        cmovc  rbp,r14;                         \
        mov    [P0],r15;                        \
        mov    [P0+0x8],rax;                    \
        mov    [P0+0x10],rbx;                   \
        mov    [P0+0x18],rcx;                   \
        mov    [P0+0x20],rdx;                   \
        mov    [P0+0x28],rbp

// Corresponds to bignum_sqr_p384 except for using rdi in place of rsi,
// with the low half of the product stored at rsp+296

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
        mov    [rsp+296],rax;                   \
        adcx   rbx,rbx;                         \
        adox   rbx,rdx;                         \
        mov    rdx,[P1+0x8];                    \
        mov    [rsp+304],rbx;               \
        mulx   rdx,rax,rdx;                     \
        adcx   rbp,rbp;                         \
        adox   rbp,rax;                         \
        adcx   r14,r14;                         \
        adox   r14,rdx;                         \
        mov    rdx,[P1+0x10];                   \
        mov    [rsp+312],rbp;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r15,r15;                         \
        adox   r15,rax;                         \
        adcx   r13,r13;                         \
        adox   r13,rdx;                         \
        mov    rdx,[P1+0x18];                   \
        mov    [rsp+320],r14;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r8,r8;                           \
        adox   r8,rax;                          \
        adcx   r9,r9;                           \
        adox   r9,rdx;                          \
        mov    rdx,[P1+0x20];                   \
        mov    [rsp+328],r15;              \
        mulx   rdx,rax,rdx;                     \
        adcx   r10,r10;                         \
        adox   r10,rax;                         \
        adcx   r11,r11;                         \
        adox   r11,rdx;                         \
        mov    rdx,[P1+0x28];                   \
        mov    [rsp+336],r13;              \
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
        mov    rdi,r13;                         \
        shld   rdi,r12,32;                      \
        mov    r14,r13;                         \
        shr    r14,32;                          \
        xor    r15d,r15d;                       \
        sub    r15,rax;                         \
        sbb    rax,rbx;                         \
        sbb    rbx,rcx;                         \
        sbb    rcx,rdx;                         \
        sbb    rdx,rbp;                         \
        sbb    rbp,rdi;                         \
        sbb    rdi,r14;                         \
        sbb    r14,0;                           \
        add    r15,[rsp+296];                   \
        adc    rax,[rsp+304];               \
        adc    rbx,[rsp+312];              \
        adc    rcx,[rsp+320];              \
        adc    rdx,[rsp+328];              \
        adc    rbp,[rsp+336];              \
        adc    rdi,0;                           \
        adc    r14,0;                           \
        add    r15,r8;                          \
        adc    rax,r9;                          \
        adc    rbx,r10;                         \
        adc    rcx,r11;                         \
        adc    rdx,r12;                         \
        adc    rbp,r13;                         \
        adc    rdi,0;                           \
        adc    r14,0;                           \
        add    rbx,r8;                          \
        adc    rcx,r9;                          \
        adc    rdx,r10;                         \
        adc    rbp,r11;                         \
        adc    rdi,r12;                         \
        adc    r14,r13;                         \
        mov    r8d,0;                           \
        adc    r8,r8;                           \
        mov    r9,rdi;                          \
        shl    r9,32;                           \
        mov    r10,r14;                         \
        shld   r10,rdi,32;                      \
        mov    r11,r8;                          \
        shld   r11,r14,32;                      \
        xor    r12d,r12d;                       \
        sub    r12,r9;                          \
        sbb    r9,r10;                          \
        sbb    r10,r11;                         \
        sbb    r11,0;                           \
        add    r12,rdi;                         \
        adc    r9,r14;                          \
        adc    r10,r8;                          \
        adc    r11,0;                           \
        add    r10,rdi;                         \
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
        mov    rdi,rdx;                         \
        adc    rdi,0;                           \
        mov    r14,rbp;                         \
        adc    r14,0;                           \
        adc    r13,-1;                          \
        cmovc  r15,r9;                          \
        cmovc  rax,r10;                         \
        cmovc  rbx,r11;                         \
        cmovc  rcx,r12;                         \
        cmovc  rdx,rdi;                         \
        cmovc  rbp,r14;                         \
        mov    [P0],r15;                        \
        mov    [P0+0x8],rax;                    \
        mov    [P0+0x10],rbx;                   \
        mov    [P0+0x18],rcx;                   \
        mov    [P0+0x20],rdx;                   \
        mov    [P0+0x28],rbp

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
        mov    ebx,0xffffffff;                  \
        and    rcx,rbx;                         \
        xor    rbx,rbx;                         \
        sub    rbx,rcx;                         \
        sub    rax,rbx;                         \
        mov    [P0],rax;                        \
        sbb    rdx,rcx;                         \
        mov    [P0+0x8],rdx;                    \
        sbb    rax,rax;                         \
        and    rcx,rbx;                         \
        neg    rax;                             \
        sbb    r8,rcx;                          \
        mov    [P0+0x10],r8;                    \
        sbb    r9,0x0;                          \
        mov    [P0+0x18],r9;                    \
        sbb    r10,0x0;                         \
        mov    [P0+0x20],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x28],r11

// Simplified bignum_add_p384, without carry chain suspension

#define add_p384(P0,P1,P2)                      \
        mov    rax,[P1];                        \
        add    rax,[P2];                        \
        mov    rcx,[P1+0x8];                    \
        adc    rcx,[P2+0x8];                    \
        mov    r8,[P1+0x10];                    \
        adc    r8,[P2+0x10];                    \
        mov    r9,[P1+0x18];                    \
        adc    r9,[P2+0x18];                    \
        mov    r10,[P1+0x20];                   \
        adc    r10,[P2+0x20];                   \
        mov    r11,[P1+0x28];                   \
        adc    r11,[P2+0x28];                   \
        mov    edx,0x0;                         \
        adc    rdx,rdx;                         \
        mov    rbp,0xffffffff00000001;          \
        add    rax,rbp;                         \
        mov    ebp,0xffffffff;                  \
        adc    rcx,rbp;                         \
        adc    r8,0x1;                          \
        adc    r9,0x0;                          \
        adc    r10,0x0;                         \
        adc    r11,0x0;                         \
        adc    rdx,0xffffffffffffffff;          \
        mov    ebx,1;                           \
        and    rbx,rdx;                         \
        and    rdx,rbp;                         \
        xor    rbp,rbp;                         \
        sub    rbp,rdx;                         \
        sub    rax,rbp;                         \
        mov    [P0],rax;                        \
        sbb    rcx,rdx;                         \
        mov    [P0+0x8],rcx;                    \
        sbb    r8,rbx;                          \
        mov    [P0+0x10],r8;                    \
        sbb    r9,0x0;                          \
        mov    [P0+0x18],r9;                    \
        sbb    r10,0x0;                         \
        mov    [P0+0x20],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x28],r11

// P0 = 4 * P1 - P2

#define cmsub41_p384(P0,P1,P2)                  \
        mov     rdx, [P1+40];                   \
        mov     r13, rdx;                       \
        shr     rdx, 62;                        \
        mov     r12, [P1+32];                   \
        shld    r13, r12, 2;                    \
        mov     r11, [P1+24];                   \
        shld    r12, r11, 2;                    \
        mov     r10, [P1+16];                   \
        shld    r11, r10, 2;                    \
        mov     r9, [P1+8];                     \
        shld    r10, r9, 2;                     \
        mov     r8, [P1];                       \
        shld    r9, r8, 2;                      \
        shl     r8, 2;                          \
        add     rdx, 1;                         \
        sub    r8, [P2];                        \
        sbb    r9, [P2+0x8];                    \
        sbb    r10, [P2+0x10];                  \
        sbb    r11, [P2+0x18];                  \
        sbb    r12, [P2+0x20];                  \
        sbb    r13, [P2+0x28];                  \
        sbb    rdx,0;                           \
        xor    rcx,rcx;                         \
        mov    rax,0xffffffff00000001;          \
        mulx   rcx,rax,rax;                     \
        adcx   r8,rax;                          \
        adox   r9,rcx;                          \
        mov    eax,0xffffffff;                  \
        mulx   rcx,rax,rax;                     \
        adcx   r9,rax;                          \
        adox   r10,rcx;                         \
        adcx   r10,rdx;                         \
        mov    eax,0x0;                         \
        mov    ecx,0x0;                         \
        adox   rax,rax;                         \
        adc    r11,rax;                         \
        adc    r12,rcx;                         \
        adc    r13,rcx;                         \
        adc    rcx,rcx;                         \
        sub    rcx,0x1;                         \
        mov    edx,0xffffffff;                  \
        xor    rax,rax;                         \
        and    rdx,rcx;                         \
        sub    rax,rdx;                         \
        and    rcx,0x1;                         \
        sub    r8,rax;                          \
        mov    [P0],r8;                         \
        sbb    r9,rdx;                          \
        mov    [P0+0x8],r9;                     \
        sbb    r10,rcx;                         \
        mov    [P0+0x10],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x18],r11;                   \
        sbb    r12,0x0;                         \
        mov    [P0+0x20],r12;                   \
        sbb    r13,0x0;                         \
        mov    [P0+0x28],r13

// P0 = C * P1 - D * P2

#define cmsub_p384(P0,C,P1,D,P2)                \
        mov     r8, 0x00000000ffffffff;         \
        sub     r8, [P2];                       \
        mov     r9, 0xffffffff00000000;         \
        sbb     r9, [P2+8];                     \
        mov     r10, 0xfffffffffffffffe;        \
        sbb     r10, [P2+16];                   \
        mov     r11, 0xffffffffffffffff;        \
        sbb     r11, [P2+24];                   \
        mov     r12, 0xffffffffffffffff;        \
        sbb     r12, [P2+32];                   \
        mov     r13, 0xffffffffffffffff;        \
        sbb     r13, [P2+40];                   \
        mov     rdx, D;                         \
        mulx    rax, r8,r8;                     \
        mulx    rcx, r9,r9;                     \
        add     r9, rax;                        \
        mulx    rax, r10,r10;                   \
        adc     r10, rcx;                       \
        mulx    rcx, r11,r11;                   \
        adc     r11, rax;                       \
        mulx    rax, r12,r12;                   \
        adc     r12, rcx;                       \
        mulx    r14, r13,r13;                   \
        adc     r13, rax;                       \
        adc     r14, 1;                         \
        xor     ecx, ecx;                       \
        mov     rdx, C;                         \
        mulx    rbx, rax, [P1];                 \
        adcx    r8, rax;                        \
        adox    r9, rbx;                        \
        mulx    rbx, rax, [P1+8];               \
        adcx    r9, rax;                        \
        adox    r10, rbx;                       \
        mulx    rbx, rax, [P1+16];              \
        adcx    r10, rax;                       \
        adox    r11, rbx;                       \
        mulx    rbx, rax, [P1+24];              \
        adcx    r11, rax;                       \
        adox    r12, rbx;                       \
        mulx    rbx, rax, [P1+32];              \
        adcx    r12, rax;                       \
        adox    r13, rbx;                       \
        mulx    rdx, rax, [P1+40];              \
        adcx    r13, rax;                       \
        adox    rdx, r14;                       \
        adcx    rdx, rcx;                       \
        xor    rcx,rcx;                         \
        mov    rax,0xffffffff00000001;          \
        mulx   rcx,rax,rax;                     \
        adcx   r8,rax;                          \
        adox   r9,rcx;                          \
        mov    eax,0xffffffff;                  \
        mulx   rcx,rax,rax;                     \
        adcx   r9,rax;                          \
        adox   r10,rcx;                         \
        adcx   r10,rdx;                         \
        mov    eax,0x0;                         \
        mov    ecx,0x0;                         \
        adox   rax,rax;                         \
        adc    r11,rax;                         \
        adc    r12,rcx;                         \
        adc    r13,rcx;                         \
        adc    rcx,rcx;                         \
        sub    rcx,0x1;                         \
        mov    edx,0xffffffff;                  \
        xor    rax,rax;                         \
        and    rdx,rcx;                         \
        sub    rax,rdx;                         \
        and    rcx,0x1;                         \
        sub    r8,rax;                          \
        mov    [P0],r8;                         \
        sbb    r9,rdx;                          \
        mov    [P0+0x8],r9;                     \
        sbb    r10,rcx;                         \
        mov    [P0+0x10],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x18],r11;                   \
        sbb    r12,0x0;                         \
        mov    [P0+0x20],r12;                   \
        sbb    r13,0x0;                         \
        mov    [P0+0x28],r13

// A weak version of add that only guarantees sum in 6 digits

#define weakadd_p384(P0,P1,P2)                  \
        mov    rax,[P1];                        \
        add    rax,[P2];                        \
        mov    rcx,[P1+0x8];                    \
        adc    rcx,[P2+0x8];                    \
        mov    r8,[P1+0x10];                    \
        adc    r8,[P2+0x10];                    \
        mov    r9,[P1+0x18];                    \
        adc    r9,[P2+0x18];                    \
        mov    r10,[P1+0x20];                   \
        adc    r10,[P2+0x20];                   \
        mov    r11,[P1+0x28];                   \
        adc    r11,[P2+0x28];                   \
        sbb    rdx,rdx;                         \
        mov    ebx,1;                           \
        and    rbx,rdx;                         \
        mov    ebp,0xffffffff;                  \
        and    rdx,rbp;                         \
        xor    rbp,rbp;                         \
        sub    rbp,rdx;                         \
        add    rax,rbp;                         \
        mov    [P0],rax;                        \
        adc    rcx,rdx;                         \
        mov    [P0+0x8],rcx;                    \
        adc    r8,rbx;                          \
        mov    [P0+0x10],r8;                    \
        adc    r9,0x0;                          \
        mov    [P0+0x18],r9;                    \
        adc    r10,0x0;                         \
        mov    [P0+0x20],r10;                   \
        adc    r11,0x0;                         \
        mov    [P0+0x28],r11

// P0 = 3 * P1 - 8 * P2

#define cmsub38_p384(P0,P1,P2)                  \
        mov     r8, 0x00000000ffffffff;         \
        sub     r8, [P2];                       \
        mov     r9, 0xffffffff00000000;         \
        sbb     r9, [P2+8];                     \
        mov     r10, 0xfffffffffffffffe;        \
        sbb     r10, [P2+16];                   \
        mov     r11, 0xffffffffffffffff;        \
        sbb     r11, [P2+24];                   \
        mov     r12, 0xffffffffffffffff;        \
        sbb     r12, [P2+32];                   \
        mov     r13, 0xffffffffffffffff;        \
        sbb     r13, [P2+40];                   \
        mov     r14, r13;                       \
        shr     r14, 61;                        \
        shld    r13, r12, 3;                    \
        shld    r12, r11, 3;                    \
        shld    r11, r10, 3;                    \
        shld    r10, r9, 3;                     \
        shld    r9, r8, 3;                      \
        shl     r8, 3;                          \
        add     r14, 1;                         \
        xor     ecx, ecx;                       \
        mov     rdx, 3;                         \
        mulx    rbx, rax, [P1];                 \
        adcx    r8, rax;                        \
        adox    r9, rbx;                        \
        mulx    rbx, rax, [P1+8];               \
        adcx    r9, rax;                        \
        adox    r10, rbx;                       \
        mulx    rbx, rax, [P1+16];              \
        adcx    r10, rax;                       \
        adox    r11, rbx;                       \
        mulx    rbx, rax, [P1+24];              \
        adcx    r11, rax;                       \
        adox    r12, rbx;                       \
        mulx    rbx, rax, [P1+32];              \
        adcx    r12, rax;                       \
        adox    r13, rbx;                       \
        mulx    rdx, rax, [P1+40];              \
        adcx    r13, rax;                       \
        adox    rdx, r14;                       \
        adcx    rdx, rcx;                       \
        xor    rcx,rcx;                         \
        mov    rax,0xffffffff00000001;          \
        mulx   rcx,rax,rax;                     \
        adcx   r8,rax;                          \
        adox   r9,rcx;                          \
        mov    eax,0xffffffff;                  \
        mulx   rcx,rax,rax;                     \
        adcx   r9,rax;                          \
        adox   r10,rcx;                         \
        adcx   r10,rdx;                         \
        mov    eax,0x0;                         \
        mov    ecx,0x0;                         \
        adox   rax,rax;                         \
        adc    r11,rax;                         \
        adc    r12,rcx;                         \
        adc    r13,rcx;                         \
        adc    rcx,rcx;                         \
        sub    rcx,0x1;                         \
        mov    edx,0xffffffff;                  \
        xor    rax,rax;                         \
        and    rdx,rcx;                         \
        sub    rax,rdx;                         \
        and    rcx,0x1;                         \
        sub    r8,rax;                          \
        mov    [P0],r8;                         \
        sbb    r9,rdx;                          \
        mov    [P0+0x8],r9;                     \
        sbb    r10,rcx;                         \
        mov    [P0+0x10],r10;                   \
        sbb    r11,0x0;                         \
        mov    [P0+0x18],r11;                   \
        sbb    r12,0x0;                         \
        mov    [P0+0x20],r12;                   \
        sbb    r13,0x0;                         \
        mov    [P0+0x28],r13

S2N_BN_SYMBOL(p384_jdouble):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Save registers and make room on stack for temporary variables
// Save the output pointer rdi which gets overwritten in earlier
// operations before it is used.

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)

        CFI_DEC_RSP(NSPACE)

        mov     input_z, rdi

// Main code, just a sequence of basic field operations

// t1b = y + z

        add_p384(t1b,y_1,z_1)

// z2 = z^2

        sqr_p384(z2,z_1)

// t1a = x + z^2

        weakadd_p384(t1a,x_1,z2)

// t2a = x - z^2

        sub_p384(t2a,x_1,z2)

// y2 = y^2

        sqr_p384(y2,y_1)

// x2p = x^2 - z^4 = (x + z^2) * (x - z^2)

        mul_p384(x2p,t1a,t2a)

// xy2 = x * y^2

        mul_p384(xy2,x_1,y2)

// x4p = x2p^2

        sqr_p384(x4p,x2p)

// t2b = (y + z)^2

        sqr_p384(t2b,t1b)

// d = 12 * xy2 - 9 * x4p

        cmsub_p384(d,12,xy2,9,x4p)

// t1c = y^2 + 2 * y * z

        sub_p384(t1c,t2b,z2)

// y4 = y^4

        sqr_p384(y4,y2)

// dx2 = d * x2p

        mul_p384(dx2,d,x2p)

// x' = 4 * xy2 - d

        mov     rdi, input_z
        cmsub41_p384(x_3,xy2,d)

// z_3' = 2 * y * z

        sub_p384(z_3,t1c,y2)

// y' = 3 * dx2 - 8 * y4

        cmsub38_p384(y_3,dx2,y4)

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

S2N_BN_SIZE_DIRECTIVE(p384_jdouble)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
