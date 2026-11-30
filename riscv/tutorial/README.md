# Tutorials for s2n-bignum

This directory includes examples for verifying RISC-V (RV32IM) programs using
s2n-bignum and HOL Light.
To verify programs in Arm or x86, see `arm/tutorial` or `x86/tutorial`.

The tutorials use HOL Light's newer notation: `forall`, `exists`, `true` and
`false` instead of `!`, `?`, `T` and `F`.
Other proofs in this repository may still use the older symbols, which mean the same thing.
For details, see the [HOL Light tutorial](https://hol-light.github.io/tutorial/HTML/tutorial.html).

### Unary reasoning

1. `simple.ml`: Verifying simple properties of straight-line arithmetic.
2. `branch.ml`: Verifying programs that have conditional, direct, and indirect control flow.
3. `memory.ml`: Verifying programs that swap two 32-bit words in memory and copy a byte, and showing that FENCE changes only the PC.
4. `subroutine.ml`: Promoting core correctness theorems to subroutine theorems that follow the psABI calling convention.
