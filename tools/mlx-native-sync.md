---
name: mlx-native-sync
description: Bring s2n-bignum's ML-KEM / ML-DSA assembly and proofs in step with mlkem-native and mldsa-native using tools/mlx-native-sync.py, and finish by hand whatever the script reports as needing a human.
---

# Syncing ML-KEM / ML-DSA with mlkem-native and mldsa-native

`tools/mlx-native-sync.py` does the mechanical part of a port: it moves the
pins in `tools/mlx-native-sync.json`, ports each drifted function's assembly
and proof, and proves the result. This document covers the rest: what to do
with functions it reports as needing a human, how to add new functions, and
when the port is ready to commit. Run `tools/mlx-native-sync.py --help` for
the commands themselves.

## Routine run

```
tools/mlx-native-sync.py check                  # drift against the current pins
tools/mlx-native-sync.py bump --to mlkem-native=latest --to mldsa-native=latest
tools/mlx-native-sync.py sync --hol-light "$HOLLIGHT_DIR" --jobs 2
tools/mlx-native-sync.py check                  # must end "0 need attention"
```

HOL Light proofs can use well over 10 GB each. `sync` kills a proof whose
process group exceeds `--max-rss-gb` or when free memory drops below
`--min-avail-gb`, and retries it once. Size `--jobs` to the machine. If
other proof jobs share the machine, put a wrapper that enforces a
machine-wide limit in front of the command with `--prove-cmd`.

`sync` can be interrupted and re-run: files installed for a proof that did
not finish are restored at the next start. Re-running skips functions that
already failed with the same candidate unless `--retry-failed` is given, so
use `--only REGEX` to work on one function at a time.

Every function ends in one of three states, listed at the end of the run
and kept in `.mlx-native-sync/state.json`:

- `synced`: assembly, x86_att twin and proof are installed, the proof
  passed, and the manifest entry is updated. Nothing to do.
- `needs-manual`: the script did not install anything. The reason says why.
  Candidates are in `.mlx-native-sync/<arch>__<dir>__<name>/`.
- `proof-failed`: the candidate was installed, the proof failed, and the
  original files were restored. The log is `proof.log` in the same
  directory.

## Finishing a function by hand

Work in the tree, prove the function with
`make -C <arch> <dir>/<name>.correct HOLLIGHT=$HOLLIGHT_DIR/hol.sh` (under a
memory limit), then set the entry's `synced` field in
`tools/mlx-native-sync.json` to the pinned commit. If the source files were
renamed, update the entry's `asm` and `proof` paths to the new names too.
`check` must then show the function as identical.

### "proof merge conflict"

`candidate.proof.conflict` holds the 3-way merge with conflict markers; the
`ours` side is the s2n-bignum proof, `theirs` the source proof at the pin.
`candidate.S` is the ported assembly, already checked to match the pinned
bytes. Copy `candidate.S` into place, resolve the proof and copy it to
`<arch>/proofs/<name>.ml`. Common causes:

- The code length or step count changed (`*_CORE_END`, `*_POSTAMBLE_LENGTH`,
  `X86_STEPS_TAC ... (1--N)` / `ARM_STEPS_TAC ... (1--N)`). Take the source
  numbers; the s2n-bignum-only theorems (for x86, the `NOIBT_`, `WINDOWS_`
  and `NOIBT_WINDOWS_` forms) have their own counts, which must be
  recomputed from the new code.
- A lemma moved into or out of the source's shared spec files. Shared
  lemmas live in `common/mlkem_mldsa.ml`; when the source changes a lemma
  that other s2n-bignum proofs still use (for example a wider input bound),
  add a local variant in the function's proof file and leave the shared
  one alone.
- A spec changed. Copy the new spec into `common/mlkem_mldsa.ml` and
  re-prove every function that uses it.

### "C interface changed in the source"

The function's C signature in the source's `arith_native_*.h` changed. Port
the assembly and proof as for a merge conflict, then update together:

- `include/s2n-bignum.h`. Use one plain name when the AArch64 and x86
  signatures are the same, otherwise `_arm` and `_x86` suffixes.
  Regenerate the C89 header with
  `rm include/s2n-bignum-c89.h && make -C include s2n-bignum-c89.h`.
- `tools/collect-signatures.py` (`onlyInArm` / `onlyInX86`), then run
  `python3 tools/collect-signatures.py` from the repo root to regenerate
  `arm/proofs/subroutine_signatures.ml` and
  `x86/proofs/subroutine_signatures.ml`.
- `tests/test.c` and `benchmarks/benchmark.c`, both the x86 and the
  `__aarch64__` sections. Constant tables that the functions take as
  arguments go in both files.
- The function's preconditions and bounds in its proof and spec. Callers
  (for example AWS-LC) must be told about every change in the commit
  message.

### "Windows wrapper does not save xmmN"

The new x86 body uses a callee-saved register under the Windows ABI. Extend
the `#if WINDOWS_ABI` prologue and epilogue of the s2n-bignum `.S` file to
save and restore it (`CFI_STACKSAVEU`), and update the `WINDOWS_` theorems
for the new stack frame. Then re-run `sync --only` for the function.

### "x86_att twin assembles differently"

`x86_att/attrofy.sed` does not translate some new instruction or operand
form. Add a rule to it and check that `make -C x86_att` passes. That build
compares every twin under both `WINDOWS_ABI` settings.

### "candidate assembly does not reproduce the pinned source bytes", "port by hand"

The automatic splice does not fit this code (for example multiple returns
or PC-relative data). Port the `.S` by hand, keeping the s2n-bignum header,
`CFI_*` annotations and, on x86, the Windows wrapper. If the result reports
"body adjusts the stack", check its CFI annotations.

### `proof-failed`

The merge was clean but the proof does not go through. Read `proof.log`.
A tactic that fails only in s2n-bignum is often an AArch64-only helper used
from an x86 proof: x86 proofs must use `MAP_UNTIL_TARGET_RIP`, not
`MAP_UNTIL_TARGET_PC`.

## New source functions

`check` lists source files with no manifest entry as `UNMAPPED`. To add one:

1. Copy the `.S` into `<arch>/<mlkem|mldsa>/` under its s2n-bignum name, with
   the s2n-bignum header, `CFI_*` annotations and, on x86, a Windows wrapper.
   Add the object to `<arch>/Makefile` and, on x86, to `x86_att/Makefile`,
   then generate the twin with `sed -E -f x86_att/attrofy.sed`.
2. Port the proof to `<arch>/proofs/<name>.ml`. AArch64 needs `CORRECT`,
   `SUBROUTINE_CORRECT` and `SUBROUTINE_SAFE`. x86 needs `CORRECT`,
   `SUBROUTINE_CORRECT`, `NOIBT_`, `WINDOWS_` and `NOIBT_WINDOWS_` forms,
   plus the `SAFE` variants. Add every `*_SUBROUTINE_CORRECT` and
   `*_SUBROUTINE_SAFE` theorem to `<arch>/proofs/specifications.txt`, kept
   in `LC_ALL=C` sort order; CI's `tools/count-proofs.sh` fails on any
   difference. Add any new utility file to the Makefile's proof
   dependencies.
3. Do the header, signature, test and benchmark steps from
   "C interface changed" above.
4. Run `tools/mlx-native-sync.py init`. It adds entries for s2n-bignum files
   whose code matches exactly one source file. Functions that exist only in
   s2n-bignum go in the manifest's `s2n_only` list; source files that should
   not be ported go in `exclude`.

## Acceptable state

- `tools/mlx-native-sync.py check` reports every function in parity.
- Every changed function's proof passes, and so does every proof that
  loads a changed shared file (`common/mlkem_mldsa.ml`, `*/proofs/utils/`).
- `make -C x86`, `make -C x86_att`, `make -C arm`, `make -C tests test` and
  `make -C benchmarks` succeed. `tests/test mlkem_` and `tests/test mldsa_`
  pass on x86, and on AArch64 hardware when available. Otherwise at least
  check that the AArch64 sections compile.
- Every `*_SUBROUTINE_{CORRECT,SAFE}` theorem defined in the proofs is
  listed in `<arch>/proofs/specifications.txt`, and nothing else.
- `git diff --check` is clean, and no `*.prove.log` or
  `.mlx-native-sync/` files are staged.
- The commit message names the new pins and lists every interface,
  precondition and bound change.
