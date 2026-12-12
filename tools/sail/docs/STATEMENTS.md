# Theorem statements

One file per proof suite, `statements/<suite>.txt`, records every theorem that
`ci/check.py proofs` requires from that suite: its name, its statement as
HOL Light prints it (the `|- ` line and the indented lines that continue
it), and a blank line. CI compares each printed statement with this
record byte for byte, so a weakened statement, or one form's theorem
printed under another form's name, fails. Changing a statement means
changing these files. HOL Light prints no types;
[the log audit](CI.md#checking-the-proof-logs) says what the
comparison does not establish.

## Counts

| Files | Source model | Theorems | Kinds |
| --- | --- | ---: | --- |
| `arm-*.txt` (75 files) | sail-arm | 1,751 | 1,229 `_EQ`; 522 `_SAFE_EQ`, one per memory form |
| `rv32.txt` | sail-riscv | 50 | 40 `_EQ`; 8 `_SAFE_EQ`, for branches/jumps; 2 `_DIFF`, for ECALL/EBREAK |
| `x86-arithmetic.txt` | shina | 89 | 89 `_EQ` |
| `x86-shift.txt` | shina | 41 | 41 `_EQ` |
| `x86-vector.txt` | shina | 82 | 82 `_EQ` |
| `x86-avx2.txt` | shina | 55 | 55 `_EQ` |
| `x86-move.txt` | shina | 18 | 18 `_EQ` |
| `x86-select.txt` | shina | 95 | 95 `_EQ` |
| `x86-bit.txt` | shina | 16 | 8 `_EXACT` and 8 `_DIFF`, for BT, BTS, BTR and BTC |
| `x86-count.txt` | shina | 21 | 9 `_EQ`, for TZCNT, LZCNT and POPCNT; 6 `_EXACT` and 6 `_DIFF`, for BSF and BSR |
| `x86-pext.txt` | shina | 2 | 2 `_EQ`, for PEXT |
| `x86-sse.txt` | shina | 54 | 54 `_EQ` |
| `x86-stack.txt` | shina | 23 | 23 `_EQ`, for LEAVE, PUSH, POP, CALL and RET under the flat memory interpretations |
| `x86-string.txt` | shina | 2 | 2 `_EQ`, for plain MOVSQ and STOSQ at canonical addresses |
| `x86-control.txt` | shina | 2 | 2 `_EQ`, for near indirect JMP through a register or canonical memory address |
| `x86-aes.txt` | shina | 5 | 5 `_EQ` |
| `x86-avx512.txt` | shina | 54 | 54 `_EQ`: 32 with a writemask, 19 unmasked EVEX and 3 opmask forms |
| `x86-memory.txt` | shina | 7 | 3 `_EQ`, for LEA; 2 `_EXACT` and 2 `_DIFF`, for MOVSB and VMOVHPD |
| `x86-rems-arithmetic.txt` | REMS | 78 | 78 `_EQ` |
| `x86-rems-shift.txt` | REMS | 41 | 22 `_EQ`; 19 `_DIFF` |
| 94 files | | 2,486 | 1,903 `_EQ`, 530 `_SAFE_EQ`, 16 `_EXACT`, 37 `_DIFF` |

Every theorem compares a generated relation with s2n-bignum's. REMS and
shina are not compared with each other.

Which instructions each x86 file holds (the forms are in
[x86_forms.py](../scripts/x86_forms.py)):

- `x86-arithmetic.txt`: ADD, ADC, ADCX, ADOX, SUB, SBB, CMP, INC, DEC,
  NEG, MUL, one-operand IMUL, three-operand IMUL, MULX, AND, OR, XOR,
  NOT and TEST. Theorem names use `MUL`, `IMUL1`, `IMUL` and `MULX` for
  s2n-bignum's `MUL2`, `IMUL2`, `IMUL3` and `MULX4`. The two-operand
  IMUL roots have a second theorem, `SAIL_HL_X86_IMUL64_RR_IMUL_EQ` and
  the 32- and 16-bit ones, against `x86_IMUL`, which is
  `x86_IMUL3 dest (dest,src)`. The 16-bit 69 and 6B forms take an
  independent source register and a 16- or 8-bit immediate.
- `x86-move.txt`: CLC, STC, CMC, CLD, STD, NOP, ENDBR64, NOP_N, MOV and
  XCHG (register forms).
- `x86-select.txt`: CMOV (one root per condition code and width), SET
  (one per condition code, REX and legacy byte), MOVZX, MOVSX (with
  MOVSXD, CBW, CWDE and CDQE, against `x86_MOVSX`) and BSWAP (one root per register number in
  the opcode and width).
- `x86-bit.txt`: BT, BTS, BTR and BTC on registers.
- `x86-count.txt`: BSF, BSR, TZCNT, LZCNT and POPCNT on registers. The
  POPCNT statements compare through `sail_hl_without_events`.
- `x86-shift.txt`: SHL, SHR, SAR, SHLD, SHRD, ROL, ROR, RCL and RCR.
- `x86-vector.txt`: the 41 AVX2 integer instructions that
  `x86_forms.py` lists as `VECTOR` (VPADDB, VPSUBQ, VPMULLW, VPAND and
  so on), at 128 and 256 bits.
- `x86-avx2.txt`: the 30 AVX2 instructions that `x86_forms.py` lists as
  `AVX2`: VPSHUFB, VPUNPCKLQDQ, VPUNPCKHQDQ, VPBROADCASTD/Q/W, VPBLENDD,
  VPBLENDW, VPBLENDVB, VPERMQ, VPERMD, VPERM2I128, VINSERTI128,
  VEXTRACTI128, VMOVSLDUP, VMOVSHDUP, VMOVDQA, VMOVDQU, VMOVD, VMOVQ,
  VPEXTRW, VPINSRW, VPINSRD, VPINSRQ, VPCLMULQDQ, VPSHUFD, VPCMPEQW,
  VMOVMSKPS, VPMOVMSKB
  and the legacy-encoded PMOVMSKB, in register forms. A theorem name ends
  in a variant where
  one s2n-bignum definition has several encodings: `_STORE` has the
  general or destination register in ModR/M.r/m (VMOVDQA, VMOVDQU, VMOVD,
  VMOVQ), `_F3` and `_D6` are the vector-to-vector VMOVQ encodings.
- `x86-pext.txt`: PEXT on registers at 32 and 64 bits. The statements
  compare through `sail_hl_without_events`.
- `x86-sse.txt`: the legacy SSE definitions that `x86_forms.py`
  lists as `SSE` (including PADDD, PADDQ, PAND, PXOR, PCMPGTW, PCMPGTD, PSHUFB,
  PSHUFD, PBLENDW, PCLMULQDQ, PINSRD, PINSRQ, PSRLW, PSRAD, PSLLDQ,
  PSRLDQ, MOVAPS, MOVUPS, MOVDQA,
  MOVDQU, MOVD and MOVQ), and VZEROUPPER, in register forms at 128 bits, and
  the VEX-encoded VPEXTRD and VPEXTRQ, whose bodies read the raw
  register. Legacy forms use `SIMD128_SSE`, which keeps bits 128 to 511.
  The variants are as for `x86-avx2.txt`.
- `x86-aes.txt`: AESENC, AESENCLAST, AESDEC, AESDECLAST and
  AESKEYGENASSIST, in register forms at 128 bits, with `SIMD128_SSE`.
- `x86-avx512.txt`: the 14 AVX-512 definitions that `x86_forms.py`
  lists as `AVX512` (VPTERNLOGD, VPTERNLOGQ, VPXORQ, VPROLQ, VPROLVQ,
  VPERMQV, VPBLENDMQ, VMOVDQ64, VSHUFI64X2, VINSERTI32X4, VEXTRACTI32X4,
  KXNORW, KSHIFTRW and KSHIFTLW), and the EVEX forms of VPUNPCKLQDQ,
  VPUNPCKHQDQ, VPBROADCASTQ, VMOVQ, VPINSRQ and VPEXTRQ, whose
  s2n-bignum definitions are already compared in their VEX forms: the
  avx2 suite has all of these but VPEXTRQ, which the sse suite has.
  Theorem names end in `_EVEX` for those, and in `_STORE` where the
  destination is the ModR/M.r/m operand. The 32 forms with a writemask
  take the opmask register `a` (3 bits) and the zeroing bit `z` (1 bit)
  and state the decoder's choice of masking: `if a = word 0 then
  Unmasked else if z = word 1 then Zero_mask a else Merge_mask a`. The 19
  unmasked EVEX forms fix aaa and z to 0, because s2n-bignum's decoder
  rejects a writemask on them. Vector operands are `SIMD512`, `SIMD256`
  or `SIMD128` of a 5-bit register, so every register of the file is
  reachable. The theorems compare complete states over the 32 512-bit
  `simdregisters` and the `maskregisters`.
- `x86-stack.txt`: LEAVE, PUSH and POP of each 64-bit register, PUSH
  of an imm32 or imm8, CALL rel32 and RET, in long mode with no
  operand-size override; the original bodies under the total
  little-endian `read_mem_data`, `read_mem_linear` and
  `write_mem_linear` interpretations. The register forms take REX.B as a
  1-bit argument, one root per low register bits. The statements compare
  through `sail_hl_without_events`.
- `x86-memory.txt`: LEA at 64, 32 and 16 bits and the VEX store VMOVHPD
  m64, xmm, both with the effective address `ea` as a supplied argument,
  and non-REP MOVSB. LEA agrees. MOVSB and VMOVHPD differ: shina's
  `seg_linear` throws #GP for a non-canonical address, which leaves no
  final state, while s2n-bignum has one. The `_EXACT` theorems state
  Sail's relation as canonical addresses (`x86_sail_canonical`, at 57
  or 48 bits as CR4.LA57 says) and the s2n-bignum relation; the `_DIFF`
  theorems give a non-canonical address with an s2n-bignum final state
  and none in Sail.
- `x86-rems-arithmetic.txt` and `x86-rems-shift.txt`: the 119 exported
  forms from the original 205-form `GPR` and `VECTOR` comparison scope.
  REMS has no body for ADCX, ADOX, MULX or the vector forms at its pin.
  Later shina-only forms are outside the REMS comparison.
- `rv32.txt`: all 48 RV32IM definitions in main, as 50 forms from `rv32.ml`
  and `rv32-control.ml`. The `arm-*.txt` files are listed by suite and
  definition in the
  [coverage map](ARM-COVERAGE-MAP.md#which-suite-holds-a-definition).

## Kinds

In the shapes below, `R` is a generated relation applied to its
parameters and `H` is s2n-bignum's relation applied to the operands. Both
hold of an initial state `s` and a final state `t` when the instruction
permits `t` from `s`.

- `_EQ`: `|- forall fields s t. R s t <=> H s t`. The two relations
  permit exactly the same final states, for every field and every initial
  state. For REMS the left side is
  `sail_hl_x86_core (R (rflags :> bottom_32) RIP fields) s t`.
  For a form whose s2n-bignum relation writes `events`, both sides are
  wrapped: `sail_hl_without_events events R s t <=>
  sail_hl_without_events events H s t`. The wrapper empties the event
  list of the final states and compares everything else
  ([what is not proved](CLAIMS.md#what-is-not-proved)). The RV32 loads and stores of halfwords and words (LH, LHU, LW,
  SH and SW) are `_EQ` although s2n-bignum guards them with alignment:
  the interpretation of `vmem_read` and `vmem_write` copies Sail's
  `is_aligned_addr` test by hand and permits every final state when it
  fails, in place of Sail's platform-chosen outcome. So these theorems do
  not check the guard against Sail's code
  ([interpretations](BACKEND.md#interpretations)).
- `_SAFE_EQ`: `|- (exists fields s. G) /\
  (forall fields s t. G ==> (R s t <=> H s t)) /\
  (forall fields s. ~G ==> H s = ASSIGNS entirety s)`. This is the one
  full description of the shape; other pages link here.
  `ASSIGNS entirety s` is s2n-bignum's relation that holds between `s`
  and every state `t`, so `H s = ASSIGNS entirety s` says that `H`
  permits every final state from `s`. `G` is
  s2n-bignum's safety guard, a condition on the fields and the initial
  state, read from its definition in the kernel: SP alignment, writeback
  overlap and distinct destinations for Arm memory, and the alignment of
  the target for RV32 branches and jumps. The first conjunct shows that
  the guard can hold, so the second is not vacuous. The third states the
  boundary: from an initial state outside the guard, s2n-bignum permits
  every final state. Together, every final state that the generated
  relation permits, s2n-bignum permits too. What Sail does outside the
  guard is not compared. For forms that write events, the second
  conjunct wraps both sides in `sail_hl_without_events events`.
- `_EXACT`, for the 16 shina forms that differ from s2n-bignum: BT, BTS,
  BTR and BTC at 32 and 64 bits, BSF and BSR at 16, 32 and 64 bits (see
  [X86-DIVERGENCES.md](X86-DIVERGENCES.md)), and MOVSB and VMOVHPD.
  Instead of agreement, the theorem states exactly which final states
  shina permits, in terms of s2n-bignum's relation. The bit-test theorems
  additionally require ZF to be unchanged. The bit-scan theorems require
  the destination's low operand-width bits to be unchanged for a zero
  source; at 32 bits the upper half remains undefined.
  The MOVSB and VMOVHPD theorems have another shape, shown below.

  For MOVSB and VMOVHPD, shina's relation holds exactly when the
  linear address is canonical (`x86_sail_canonical`, defined in
  [x86-memory.ml](../proofs/x86-memory.ml)) and s2n-bignum's relation
  holds. MOVSB tests RSI and RDI in `s` and compares through
  `sail_hl_without_events`; VMOVHPD's statement has no wrapper. For
  MOVSB:

  ```text
  |- forall cr4 pos disp s t.
         sail_hl_without_events events
           (sail_hl_X86_5fMOVSB cr4 pos disp sail_hl_x86_rip_rel_inactive) s t <=>
         x86_sail_canonical cr4 (read RSI s) s /\
         x86_sail_canonical cr4 (read RDI s) s /\
         sail_hl_without_events events
           (x86_MOVSB false RDI RSI (rvalue (word 1))) s t
  ```

- `_DIFF`: a closed counterexample to `_EQ`. For shina it follows from
  `_EXACT`. For MOVSB and VMOVHPD it is
  `|- forall ... s. ~x86_sail_canonical cr4 a s ==> (exists t. H s t) /\
  forall t. ~R s t`: from a state with a non-canonical address
  s2n-bignum has a final state and shina has none. For RV32 ECALL and
  EBREAK it is `|- forall s t. H s t /\ ~R s t` (ECALL also quantifies
  `reg_cur_5fprivilege`): s2n-bignum permits every final state and
  Sail's relation permits none. For REMS it is
  `|- forall s. C1 /\ ... /\ Cn`, one conjunct per finding,
  each of the form `A i f /\ ~B i f`: one relation permits final state `f`
  from initial state `i` and the other does not. The register values and
  counts are fixed, and `i` and `f` are built from `s` with
  `sail_hl_x86_rems_diff_initial`. A `_DIFF` theorem shows that at least
  these differences exist. It does not say what the other relation
  permits instead, and no exact relation is proved for the 19 REMS forms
  that differ.

CI also requires each statement to mention exactly the generated roots
that its name refers to.

## Names

Theorems are named `SAIL_HL_<ARM|RV32|X86>_<form>_<kind>`, and REMS
names start `SAIL_HL_X86_REMS_`. `ci/check.py` derives the required names
from [coverage.py](../scripts/coverage.py) (`arm_instruction_variants`,
`RV32`) and [x86_forms.py](../scripts/x86_forms.py), not from the proof
files. The part of a name after the instruction gives the form:

| Part | Meaning |
| --- | --- |
| `32`, `64`, `128`; `8`, `16` for x86 | register or operand width |
| `VEC128E16` | a 128-bit vector of 16-bit lanes; `VEC64E64` is the one-lane scalar form |
| `_LO`, `_HI` | the lower or upper half of a source (the `2` forms), or of an index range |
| `_IMM`, `_SHIFT`, `_EXT_UXTB_<n>` | immediate, shifted-register and extended-register operands; `<n>` is the extended operand's left shift |
| `_GPR_`, `_SIMD_` | general or SIMD&FP transfer registers |
| `_POST`, `_PRE`, `_OFFSET` | post-indexed, pre-indexed and signed-offset immediate addressing |
| `_UIMM`, `_UNSCALED` | unsigned scaled immediate (LDR/STR), signed unscaled immediate (LDUR/STUR) |
| `_REG0`, `_REGS` | register offset, unshifted or shifted by the access size |
| `_SIMD_LD1_E8_NO`, `_POSTI`, `_POSTR` | the LD1 (or LD2, LD3, LD1R) structure encoding with 8-bit lanes, without writeback, or post-incremented by an immediate or a register |
| `_RR`, `_R`, `_RI`, `_RRI`, `_RRR` | x86 register operands and an immediate count |
| `_LEGACY` | an x86 byte form without REX, whose registers include AH to BH |

Store roots that use a structure encoding keep `LD` in their name: for
example `arm_STP128_SIMD_LD1_E16_POSTR` is s2n-bignum's two-register STP
through the ST1 encoding.

The constants on the left, such as `sail_hl_ARM_5fADC64`, are the
generated relations in [generated/](../generated/). The plugin
writes every character other than a letter or digit as `_` and two hex
digits, so `_5f` is `_` and `_2d` is `-`
([names](BACKEND.md#names)). The carry, logical,
AES, SHA2 and crypto-bitwise families name their roots `ARM_...`, the
others `arm_...`; theorem names use `ARM_` for both.

## Variables and constants

A statement's variables are named after the fields of the instruction
encoding, as the table entry names them, and the generated root takes
them by position. Before each root, the model's "Selected Sail call"
gives the correspondence: "v0 is d, v1 is n, v2 is m" in
`generated/arm-carry.ml` means that the statement's `d n m` are the
entry's `d n m`. The width of an immediate field, and so the range a
theorem covers, is in the same comment: for
`SAIL_HL_ARM_SRI_VEC128E16_EQ`, `amount : bitvector(4)`, passed as
`unsigned(amount) + 1`, covers shifts 1 to 16.

A variable named `reg_<R>` is a state component standing for a Sail
register, or register-valued call, that the exporter gives no fixed
meaning. The theorem holds for every such component. In the Arm
statements they are `reg_PSTATE`, `reg_FPCR`, `reg_FPSR`,
`reg_SCTLR_5fread_5f_5f1` (the SCTLR value that decides SP alignment
checks), `reg_FlatAccDescGPR` and `reg_FlatAccDescASIMD` (the memory
access descriptors) and `reg_FlatHaveLSE2` (LSE2 availability).
RV32 FENCE quantifies the I/O-configuration component
`reg_is_5ffiom_5factive`; ECALL quantifies the source privilege component
`reg_cur_5fprivilege`. No concrete values are assumed for these components.

Some root parameters are instantiated instead:

- Sail's `_PC`, in the 33 statements of arm-address, arm-branch-basic,
  arm-branch-absolute-execute and arm-branch-conditional, is
  `PC :> evaluate (\pc. word_sub pc (word 4))`, because s2n-bignum runs
  an instruction after PC has advanced by 4.
- REMS's `rflags` and `rip` are `rflags :> bottom_32` and `RIP`.

s2n-bignum's RV32 model has the same PC convention:
`riscv_instruction_pc s` is `read PC s` minus 4, so BNE's not-taken
target is `read PC s`.

These constants are defined in proof files and change what a statement
means:

| Constant | Meaning | Defined in |
| --- | --- | --- |
| `sail_hl_without_events c R s t` | some final state `u` of `R` from `s` equals `t` once the event component `c` of both is set to the empty list; it drops events from the comparison and compares every other component | [without-events.ml](../proofs/without-events.ml) |
| `sail_hl_x86_core R s t` | some final state of `R` from `s`, with RIP reset to its value in `s`, is `t` | [x86-rems-lemmas.ml](../proofs/x86-rems-lemmas.ml) |
| `sail_hl_x86_rems_diff_initial x s` | `s` with register 0 set to `x` and CF and OF clear | [x86-rems-shift.ml](../proofs/x86-rems-shift.ml) |
| `sail_hl_arm_logical_kind` | maps Sail's shift-type constructors to s2n-bignum's LSL, LSR, ASR and ROR | [arm-logical-lemmas.ml](../proofs/arm-logical-lemmas.ml) |
| `sail_hl_x86_next_rip` | a stub for shina's `next_rip` register in the CALL and RET statements: it reads `None`, and a write of `Some a` sets RIP to `a`. The statements fix this component instead of quantifying over it, which is weaker; the fetch loop is taken to behave this way | [x86-stack.ml](../proofs/x86-stack.ml) |
| `sail_hl_x86_rip_rel_inactive` | a component for shina's `rip_rel_pending` register in statements with a supplied or implicit address; it reads false and leaves the state unchanged on writes | [x86-address-lemmas.ml](../proofs/x86-address-lemmas.ml) |
| `x86_sail_canonical cr4 a s` | `a` is a canonical linear address in `s`: it equals the sign extension of its low 57 bits if bit 12 (LA57) of `cr4` is set, else of its low 48 bits. The address passes shina's `seg_linear` canonical-address check | [x86-address-lemmas.ml](../proofs/x86-address-lemmas.ml) |

s2n-bignum's own notation, as the statements use it:

| Notation | Meaning |
| --- | --- |
| `XREG' d`, `WREG' d` | the 64-bit or low 32-bit general register that the 5-bit field `d` names; register 31 reads zero and ignores writes; a write to `WREG'` clears the upper half. Defined in [arm/proofs/decode.ml](../../../arm/proofs/decode.ml) |
| `XREG_SP n` | register `n` of `registers`, where 31 is the stack pointer instead of zero |
| `QREG' d`, `DREG' d` | the 128-bit or low 64-bit vector register that `d` names |
| `GPR8 (Gpr d Lower_8)` | the low byte of x86 register `d`; `Gpr` pairs a register number with the part of it (`Lower_8`, `Upper_8`, `Lower_16`, `Lower_32`, `Full_64`) that an instruction uses. `GPR16` and `GPR32` name the wider parts. Defined in [x86/proofs/x86.ml](../../../x86/proofs/x86.ml) |
| `riscv_gpr rd` | RV32 register `rd`; register 0 reads zero and ignores writes |
| `ASSIGNS entirety s` | holds between `s` and every state |

HOL Light does not print binder types. The definitions on each side fix
them; a register field, for example, is a `5 word`.

To find a theorem's proof, open `proofs/<suite>.ml`
([PROOFS.md](PROOFS.md)). Larger suites build the names
and statements from tables, so these files are the only place where the
statements appear in full.

## Updating

Record changed statements only from an audited proof run, with
`check.py refresh-statements`. The procedure, with the commands, is in
[CI.md](CI.md#refreshing-the-checked-in-files).
