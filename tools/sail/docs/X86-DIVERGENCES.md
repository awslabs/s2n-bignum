# x86 model differences

This page records every known difference between a Sail x86 model and
s2n-bignum's relations in `x86/proofs/x86.ml`, for the forms in
[x86_forms.py](../scripts/x86_forms.py). Each Sail model, shina or REMS
([X86.md](X86.md)), is compared with s2n-bignum only. Sail sources are
cited at the commits pinned in [ci/versions.env](../ci/versions.env); Intel
references are to the Software Developer's Manual, Volume 2B, order
253667-093US (September 2026).

Each difference is proved by a closed `_DIFF` theorem: an initial and a
final state that one relation permits and the other rejects
([STATEMENTS.md](STATEMENTS.md#kinds)). A `_DIFF`
theorem does not say what the other relation permits instead. The REMS
witnesses compare the REMS root under `sail_hl_x86_core`, which resets
RIP. Their states are `sail_hl_x86_rems_diff_initial x s`, which sets
register 0 to `x` and clears CF and OF in an arbitrary state `s`, and
explicit writes over it.

"Permits more" below says which relation permits a superset of the
other's final states. This matters for s2n-bignum: a proof about
s2n-bignum code holds for every behaviour its relation permits, so where
s2n-bignum permits more, the difference cannot invalidate such a proof.
Where a Sail model permits a state that s2n-bignum rejects, a proof could
rely on behaviour that this model does not guarantee.

| Entry | Forms | Permits more | Evidence |
| --- | --- | --- | --- |
| [BT family ZF](#bt-bts-btr-and-btc-leave-zf-unchanged) | shina BT, BTS, BTR and BTC at 32 and 64 bits | s2n-bignum (proved) | `_EXACT` and `_DIFF` |
| [BSF and BSR zero source](#bsf-and-bsr-keep-the-destination-for-a-zero-source) | shina BSF and BSR at 16, 32 and 64 bits | s2n-bignum (proved) | `_EXACT` and `_DIFF` |
| [MOVSB and VMOVHPD addresses](#movsb-and-vmovhpd-non-canonical-addresses) | shina MOVSB and VMOVHPD | s2n-bignum (proved) | `_EXACT` and `_DIFF` |
| [REMS ROR carry](#rems-ror-sets-cf-from-the-least-significant-bit) | REMS ROR at every width | neither (source); s2n-bignum permits a state REMS rejects (proved) | a conjunct of each `_DIFF` |
| [REMS SAR carry](#rems-sar-leaves-cf-undefined-at-counts-of-the-width-or-more) | REMS SAR at 8, 8 legacy and 16 bits | REMS (source); REMS permits a state s2n-bignum rejects (proved) | `_DIFF` |
| [REMS zero-count rotate OF](#rems-rol-and-ror-leave-of-undefined-at-count-zero) | REMS ROL and ROR at every width | REMS (source); REMS permits a state s2n-bignum rejects (proved) | a conjunct of each `_DIFF` |
| [REMS wide rotate counts](#rems-rotates-at-counts-above-the-rotated-width) | REMS ROL, ROR, RCL and RCR at 8, 8 legacy and 16 bits | REMS permits states s2n-bignum rejects (proved); the converse is not proved | a conjunct of each `_DIFF` |

A REMS form with several findings has one `_DIFF` theorem with one
conjunct per finding, so the rows overlap.
No native x86 hardware measurement has been made for any entry.

## BT, BTS, BTR and BTC leave ZF unchanged

The bit-test instructions copy one bit of the operand to CF, and BTS,
BTR and BTC also set, clear or flip it. Sail's bodies (`model/insn_baseline.sail`,
0F A3, AB, B3 and BB) make OF, SF, AF and PF undefined and do not write
ZF.

```text
initial:  RAX = 0, RCX = 3, ZF = 1
BT RAX,RCX
shina:    CF = 0, ZF = 1                  (ZF kept)
s2n:      CF = 0, ZF = 0 or 1             (ZF undefined)
```

s2n-bignum's `x86_BT`, `x86_BTS`, `x86_BTR` and `x86_BTC` make ZF
undefined as well (`x86/proofs/x86.ml`, the comment above `x86_BT`: ZF is
unaffected according to Intel but undefined according to AMD).

Permits more: s2n-bignum. The `_EXACT` theorems in
[x86-bit.ml](../proofs/x86-bit.ml) state, for every pair of registers
(equal or not) and every state, that shina's relation is s2n-bignum's with
ZF also kept. Each `_DIFF` gives the state in which ZF is flipped and all
other flags are kept: s2n-bignum permits it and shina does not. A proof
about s2n-bignum code is unaffected, as it holds for every ZF. The memory
and immediate forms are not compared.

## BSF and BSR keep the destination for a zero source

BSF writes the index of the lowest set bit of the source to the
destination, and BSR the index of the highest set bit. For a zero source
they set ZF and write no index. Sail's bodies (`model/insn_baseline.sail`,
0F BC and 0F BD without the F3 prefix; BSR's comment refers to BSF's) then
leave the destination register as it was, except that bits 63:32 are
undefined after a 32-bit scan. The comment in BSF's body cites the AMD
manual (the destination is not changed) and the Intel manual's footnote
that on some older processors a 32-bit scan clears bits 63:32.

```text
initial:  RAX = 7, RCX = 0
BSF RAX,RCX
shina:    RAX = 7, ZF = 1                (RAX kept)
s2n:      RAX = any value, ZF = 1        (RAX undefined)
```

s2n-bignum's `x86_BSF` and `x86_BSR` make the destination undefined for a
zero source (`UNDEFINED_VALUES[destx]` in `x86/proofs/x86.ml`, where destx
is the whole 64-bit register for a 32-bit scan, because some
implementations leave the upper half alone and others clear it). It also makes CF, OF, SF, PF and AF
undefined, as Sail does. For a nonzero source the two models agree: both
write the index and leave the five flags undefined.

Permits more: s2n-bignum, for BSF and for BSR alike. The `_EXACT` theorems
in [x86-count.ml](../proofs/x86-count.ml) state, for every pair of registers
(equal or not) and every state, that shina's relation is s2n-bignum's with
one more condition: for a zero source, the destination (its low 16, 32 or
64 bits) is unchanged. Each `_DIFF` gives a zero source and a final state
in which the destination is changed and everything else is as it should
be: s2n-bignum permits it and shina does not. A proof about s2n-bignum code
is unaffected, as it holds for every destination value. Memory operands are
not compared. TZCNT and LZCNT are not affected: for a zero source they
write the operand size.

## MOVSB and VMOVHPD non-canonical addresses

MOVSB copies a byte from DS:RSI to ES:RDI, and VMOVHPD m64, xmm stores
bits 127..64 of an XMM register. In long mode shina forms each linear
address with `seg_linear` (`model/mem.sail`), which throws #GP(0) if
the address is not canonical: with CR4.LA57 clear, bits 63 to 47 must be
equal, and with it set, bits 63 to 56. s2n-bignum has no CR4 and no such
check.

```text
initial:  CR4.LA57 = 0, RSI = 0x0001000000000000, RDI canonical
MOVSB
shina:    no final state                 (#GP(0) from seg_linear)
s2n:      the byte at RSI is copied to RDI; RSI and RDI step by one
```

The translator encodes a shina throw as no final state, so a fault and
an unreachable path look the same
([interpretations](BACKEND.md#interpretations)).

Permits more: s2n-bignum. The `_EXACT` theorems in
[x86-memory.ml](../proofs/x86-memory.ml) state that shina's relation is
s2n-bignum's with every address canonical (`x86_sail_canonical`), for
every CR4. Each `_DIFF` gives a state with a non-canonical
address, in which s2n-bignum has a final state and shina has none. For
canonical addresses the two agree. This is not an error in s2n-bignum,
whose x86 relations do not model this fault. The statements fix
`rip_rel_pending` to false and take the effective address of VMOVHPD as
a parameter, as [X86.md](X86.md#memory) says.

## REMS ROR sets CF from the least significant bit

REMS's ROR sets CF from the result's least significant bit for masked
counts above one, at every width (`ror_spec_8` at
`model/rotates_spec.sail:425` and the other widths after it, with
`rotate_right` in `model/prelude.sail:528`). Intel defines CF as the
result's most significant bit (page 4-536), as s2n-bignum does.

```text
initial:  AL = 0x04, CF = 0
ROR AL,2
REMS:     AL = 0x01, CF = 1
Intel:    AL = 0x01, CF = 0
s2n:      AL = 0x01, CF = 0               (bit 7 of the result)
```

Permits more: neither, by the source reading; REMS and s2n-bignum choose
different values of CF. The theorems prove one direction: one conjunct of
each `SAIL_HL_X86_REMS_ROR*_RI_DIFF` in
[x86-rems-shift.ml](../proofs/x86-rems-shift.ml) takes register 0 equal
to 4 and count 2, where s2n-bignum permits the final state with register
0 equal to 1 and CF and OF clear, and REMS rejects it.

## REMS SAR leaves CF undefined at counts of the width or more

REMS's 8- and 16-bit SAR mark CF undefined when the masked count is at
least the operand width (`model/shifts_spec.sail:431,480`). Intel fixes CF
to the last bit shifted out, which is then the sign bit (pages
4-605/606), as s2n-bignum does.

```text
initial:  AL = 0xff
SAR AL,8
REMS:     AL = 0xff, CF = 0 or 1
Intel:    AL = 0xff, CF = 1
s2n:      AL = 0xff, CF = 1
```

Permits more: REMS, by the source reading. The `_DIFF` theorems
take register 0 equal to 0xff (0xffff at 16 bits) and the count equal to
the width: REMS permits the final state with CF clear, PF and SF set and
ZF clear, and s2n-bignum rejects it because it sets CF. 32- and 64-bit
SAR cannot reach these counts after masking, and their REMS theorems are
`_EQ`.

## REMS ROL and ROR leave OF undefined at count zero

At masked count zero, REMS's ROL and ROR put OF in their undefined-flag
mask, so `write_user_rflags` writes an unknown OF. s2n-bignum preserves
OF.

```text
initial:  EAX = 0, OF = 0
ROL EAX,0
REMS:     EAX = 0, OF = 0 or 1
s2n:      EAX = 0, OF = 0
```

REMS follows Intel's Operation pseudocode, which defines OF only for a
masked count of one; Intel's Flags Affected paragraph says that a masked
count of zero affects no flags. The two texts disagree, so this entry
makes no classification.

Permits more: REMS, by the source reading. One conjunct of each
`SAIL_HL_X86_REMS_ROL*_RI_DIFF` and `SAIL_HL_X86_REMS_ROR*_RI_DIFF` takes
register 0 equal to 0 and count 0: REMS permits the final state with OF
set, and s2n-bignum rejects it.

## REMS rotates at counts above the rotated width

REMS's 8- and 16-bit rotates pass the masked count to the rotate helper
without reducing it modulo the rotated width: 8 or 16 bits for ROL and
ROR, 9 or 17 bits for RCL and RCR (`model/rotates_spec.sail:7,34,145,172,
288,315,426,453`). Byte and word counts are masked to 0 to 31, so the
count can exceed the width. `rotate_left_bits` and `rotate_right_bits`
(`model/prelude.sail:510-532`) then shift by `width - count`, a negative
amount.

```text
ROR AL,9
Intel:    rotate right by (9 AND 1FH) MOD 8 = 1
REMS:     (AL >> 9) | (AL << (8 - 9))
```

Sail's shift primitives give negative amounts no single meaning. In the
pinned Sail, the OCaml library's `shiftl` returns an empty bitvector and
its `shiftr` returns the input unchanged (`src/lib/sail_lib.ml:741-757`);
the C runtime shifts by the amount's magnitude (`lib/sail.c:1273-1284`),
so ROR AL,9 computes `AL << 1`; the SMT backend gives zero. None is the
architectural rotate. The exporter therefore makes the result an unknown
word ([X86.md](X86.md#rems)). 32- and 64-bit rotates mask the count below
the width and never reach this.

```text
initial:  AL = 1, CF = 0, OF = 0
ROL AL,9
REMS:     AL = u for any u; CF = bit 0 of u; OF = 0 or 1
s2n:      AL = 2, CF = 0, OF = 0 or 1     (rotate by 9 MOD 8 = 1)
```

Permits more: REMS permits final states that s2n-bignum rejects; the
theorems do not show the converse, and for ROR the carry entry above also
applies. One conjunct of each of these theorems takes register 0 equal to
1 and a count one above the rotated width (9 or 17 for ROL and ROR, 10 or
18 for RCL and RCR): REMS permits the final state that keeps register 0
equal to 1, and s2n-bignum rejects it because it rotates by one bit. This
entry rests on the exporter's unknown value for a negative shift; under
the OCaml runtime's `shiftr`, ROL and RCL would also keep the value 1.
