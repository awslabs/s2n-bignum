# Checking proofs with Bazel

Bazel can check the HOL Light proofs that `make fork-proofs` checks. It
reruns only the steps whose inputs changed, and reuses earlier results
from a cache. It's meant for CI only. Make stays the build for
developers, and the definition of every step that Bazel runs, so consumers
of this repository (aws-lc's importer, mlkem-native and mldsa-native) see
no change.

## Run it

With `HOLDIR` set as for `make fork-proofs`:

```bash
bazel test //...                        # every proof, theorem inventory and lint
bazel test //arm:proofs                 # every ARM proof and the theorem inventory
bazel test //arm:generic/bignum_add     # one proof: //<arch>:<Make target>
bazel test //arm:lint                   # BUILD declarations match needs/loadt and object names
bazel test //tests:c                    # C tests and the x86_att check, for this host's arch
bazel test //x86:sematest               # instruction semantics against this host's CPU
bazel test //riscv:proofs               # the RISC-V model checks and tutorial proofs
bazel test //riscv:sematest //riscv:sematest_sail  # RV32IM against QEMU and Sail
bazel test //tools/sail:proofs          # Sail/HOL suites on the checked-in models
python3 tools/bazel/check_targets.py    # BUILD files declare exactly the Make proof targets
```

Proof logs are at `bazel-bin/<arch>/_logs/<target>.correct`. Results go to
the disk cache in `~/.cache/s2n-bignum-bazel` (see `.bazelrc`). If the
linker cannot find `libgmp`, also export `LIBRARY_PATH`.

## How it works

The BUILD files are checked in: `common/`, `arm/`, `x86/` and the root.
Each HOL Light source file is a `hol_library` that lists what its
`needs`/`loadt` lines load (`deps`) and the objects it reads (`objects`).
Libraries pass both on transitively, so each entry lists only direct
dependencies, like an OCaml library. Each Make proof target is one
`s2n_proof`:

```python
s2n_proof("generic/bignum_add")             # base and own object only (about half the proofs)
s2n_proof(
    "curve25519/curve25519_ladderstep",
    deps = ["//common:lib/ecencoding"],        # needs "common/ecencoding.ml"
)
```

To add a proof, add its `s2n_proof` next to its Make target, with a
dependency for each `needs` beyond the base. Objects come from a glob of
`.S` files. A missing dependency fails the proof (see below).
Each package's `:lint` test (`lint.py`) reads every source and fails with
the line to add for a missing dependency or object, or the line to remove
for a stale one, before any proof runs. `check_targets.py` fails CI if the
Makefile has a proof target that the BUILD file lacks.

Each proof expands to four kinds of action:

| Action | Inputs | Runs |
|---|---|---|
| `s2n_object` | `.S`, headers, `Makefile` | `make -C <arch> <object>` |
| `hol_base` | `proofs/base.ml` closure | `compiler.py`: `Proof_base` and `serve.native` |
| `hol_plugin` | the proof's `.ml` closure, base | `compiler.py`: one `.cmxs`, or a standalone `.native` |
| `hol_proof` | plugin, closure, objects | forks the proof from an initialized base |

The `hol_proof` action (`<target>.log`) is a build action so that it can
use the persistent worker, which tests can't. The test `<target>` only
wraps its log, so `bazel test` reports one result per proof.

Two pieces make this as fast as `fork-proofs` and safer than a dependency
scanner:

- **Each action runs in a tree of only its declared inputs**, at their
  repository paths (`tree.py`). Proofs open files by relative path, so an
  input missing from the BUILD file makes the proof fail. It can't be
  silently skipped. An extra dependency only costs reruns.
- **Proof checks run in a persistent multiplex worker** (`proof_worker.py`,
  `serve.ml`). The worker initializes the base once (about 40 s on ARM),
  then forks one child per proof, the same way `worker.ml` does. A new
  base is a new worker key, so Bazel restarts the worker.

## C tests and generated files

`tests/BUILD.bazel` runs the Make steps that the `s2n-bignum-tests` CI
job runs: `make complete` (the C tests and `ctCheck`), the clang and
benchmark builds, and the x86_att regeneration check. Each `make_test`
runs its steps in a tree of copies of its declared inputs
(`make_check.py`), so it reruns only when the library sources, tests or
host tools change: a proof-only change skips them. The host compilers are
fingerprinted (`host_tools.bzl`), not hermetic, as HOL Light is. The
library is assembled natively, so the arm targets are skipped on x86
hosts and the other way round. These targets don't need `HOLDIR`.

## Instruction semantics (sematest)

`make sematest` cosimulates random instructions against the host CPU for
40 minutes on every core, from a random seed. In Bazel, `s2n_sematest`
builds `proofs/simulator.native` through the Makefile, then runs 16 shards
(`sematest/<seed>`) of 375 cases each from seeds 1 to 16: about as many
cases as one CI run of `make sematest`. A shard takes 13 to 15 minutes
on a loaded 16-core host, so shards get the 60-minute (`eternal`) test
timeout. A fixed seed and case count fix the
cases, so a shard's result is cached until the model, the simulator, the
executor or the host compilers change; most proof changes skip it. A
failing shard is reproducible from its seed. Fixed seeds don't find new
cases, so `sematest_explore` runs the random 40-minute campaign and is
never cached, for a scheduled job. Each runs natively, so each arch's
targets are skipped on the other's hosts.

RISC-V proofs are standalone Make targets (`<name>.correct`), so each is a
`make_test` in `riscv/BUILD.bazel`. Its cosimulation runs the same shards
against a monitor under `qemu-system-riscv32` (`:sematest`) and against
the Sail RISC-V model, pinned by `http_archive` in `MODULE.bazel`
(`:sematest_sail`). Both need the bare-metal RISC-V toolchain, so their
targets are manual and run only when named.

## Sail/HOL proofs

`tools/sail/ci/check.py proofs` runs every suite on the checked-in models
in a snapshot of the checkout. `sail_suites` (in `tools/sail/BUILD.bazel`)
splits it so each suite can be cached on its own: `//tools/sail:<suite>`
gets only its driver, its statements, its model, the shared helpers in
`proofs/` and the s2n-bignum base it loads, and runs `check-proof.sh` and
`check.py`'s audit of the log (`tools/bazel/sail_proof.py`). The Arm
suites link one compiled `:arm-base`. `:audit` runs `check.py`'s checks
that need every file: the full model set, and the forbidden-text and
`check_axioms` checks of every proof source. Regenerating one model
reruns one suite; editing a shared helper reruns them all.

## Why this setup is better

**Correctness.** I removed `arm/generic/bignum_add.o` from that proof's
declared inputs. The check failed with
`Sys_error("arm/generic/bignum_add.o: No such file or directory")`, even
though Make had built that file in the working tree. A dependency bug costs
a red build, never a skipped proof. That answers the concern raised on #540.

**Reuse.** Results are cached by content, so unchanged proofs are never
rechecked, on `main` as well, and reverting a change or an edit that leaves
the object code unchanged costs nothing. One mechanism covers what #540
does with bespoke rules: selection, sharding and result reuse.
`bazel query 'rdeps(//arm:proofs, //common:misc.ml)'` answers "what does
this change affect?" The same cache works locally and in CI.

**Measurements** on a busy 16-core host, so read them as relative:

| Scenario | `make fork-proofs` | Bazel |
|---|---|---|
| 20 ARM proofs, cold | 152 s | 154 s |
| The same 20, unchanged, or a fresh checkout with the cache restored | 111 s | 3 s |
| Comment-only edit to one `.S` (same `.o`) | 111 s | 0.9 s |
| One edited proof, `generic/bignum_add` (6 s in CI) | 51 s | 8 s |
| One edited proof, `curve25519/edwards25519_pdouble_alt` (406 s in CI) | 315 s | 272 s |
| A second agent checking content already checked | full run | 2.9 s |

A cold build does the same work as Make, plus 9 s to start Bazel and
per-plugin action overhead. An edit-check loop avoids Make's fixed cost
of compiling and initializing the base, about 40 s per check, so it gains
most on short proofs: about half of all proofs take 30 s or less in CI.

`<arch>/proofs/subroutine_signatures.ml` limits reuse. It's generated from
`include/s2n-bignum.h`, so it changes whenever a routine is added, and
about 230 proofs load it, including the slowest. Each proof reads only its
own entry, so one file per routine would make adding a routine rerun only
the proofs that use it.

## Limitations and next steps

- `HOLDIR` and the OCaml switch aren't hermetic. They're keyed by a
  fingerprint (`hol_light.bzl`): the HOL Light commit, the digests of its
  build products, and the tool versions.
- The trees block undeclared repository-relative reads, not reads by
  absolute path. A proof that loads files from outside the repository
  should be tagged `no-cache` (none does today).
- `inline_load.ml` writes absolute paths. `actions.py` rewrites them to
  `/proc/self/cwd`, so the base matches every proof byte for byte, and
  outputs don't depend on where an action ran.
- `check.py proofs` requires the HOL Light commit pinned in
  `tools/hol-light-version.env`; the Sail targets only key their results
  by the commit in use.
- The arm C checks and sematest shards have only been analyzed, on an x86
  host; the shadow workflow is their first run.
- When a worker pool restarts, Bazel logs `Could not parse json work
  request` at INFO level. Builds succeed. I haven't diagnosed it yet.
