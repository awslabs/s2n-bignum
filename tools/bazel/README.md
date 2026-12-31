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

## Why this setup is better

These were measured on the first 20 `arm/generic` targets with 4 jobs. The
host has 16 cores and was also running about 10 unrelated proofs, so the
times are noisy. Read them as relative, not absolute.

| Scenario | `make fork-proofs` | Bazel |
|---|---|---|
| Cold, nothing built | 111 s | 89–132 s |
| Same commit again | 111 s (no result cache) | 3.4 s |
| Fresh checkout, cache restored (a CI runner) | 111 s | 3.0 s, 62 cache hits |
| Comment added to one proof `.ml` | 111 s | 7.7 s (worker already running), 50 s (new worker) |
| Comment-only edit to one `.S` | 111 s | 0.9 s: reassembled, same `.o`, proof check served from cache |
| Edit to a `base.ml` input (`common/misc.ml`) | 111 s | 99 s: everything reruns, as it must |
| Revert any of the above | 111 s | 0.5–0.7 s |
| Proof checks without the worker (one process per proof) | n/a | 214 s, against 89 s with the worker |

**Correctness.** I removed `arm/generic/bignum_add.o` from that proof's
declared inputs. The check failed with
`Sys_error("arm/generic/bignum_add.o: No such file or directory")`, even
though Make had built that file in the working tree. A dependency bug costs
a red build, never a skipped proof. That answers the concern raised on #540.

**Convenience.**

- One mechanism covers what #540 does with bespoke rules: selection,
  sharding and result reuse. `bazel query 'rdeps(//arm:proofs, //common:misc.ml)'`
  answers "what does this change affect?"
- Results are cached by content, not by changed path. Reverting a change, or
  making an edit that doesn't change the object code, costs nothing.
  Unchanged proofs are never rechecked, on `main` as well.
- The same cache works locally and in CI. A remote cache (S3, or the
  GitHub Actions cache in `.github/workflows/bazel-proofs.yml`) shares
  results across runners. Remote execution could later spread proofs over
  many machines.
- `--keep_going` reports every failure. Interrupted runs resume from the
  cache.

### The edit-check loop of a proof author or agent

I edited one proof (a comment at the top) and checked only that proof.
Make has to compile the base again and initialize it again every time,
which takes about 40 s. Bazel takes the base from its cache and forks the
proof from a worker that is already running.

| Proof (CI time) | `make fork-proofs PROOFS=…` | Bazel, warm worker |
|---|---|---|
| `generic/bignum_add` (6 s) | 50.8 s | 7.7 s |
| `p384/bignum_tomont_p384` (22 s) | 52.7 s | 12.1 s |
| `p384/bignum_montsqr_p384_alt` (106 s) | 91.2 s | 63.0 s |
| `curve25519/edwards25519_pdouble_alt` (406 s) | 315 s | 272 s |

Other parallel agents also benefit:
- **A fresh worktree that shares the disk cache:** 36 s for the same edit.
  The base comes from the cache; the worker still initializes once.
- **A second agent checking identical content:** 2.9 s.
- **Memory:** an idle worker holds about 170 MB (ARM) or 330 MB (x86).

### A year of history

`analysis/history.py` replays the 146 first-parent commits on `main` since
2025-12-30. For each commit it counts the proofs CI would check and their
CPU time, using CI's recorded per-proof times. The schemes are:

- **full:** today's CI.
- **pr540:** #540's rules.
- **bazel:** the actions here.
- **cutoff:** bazel, assuming that Makefile and assembly-header edits leave
  objects byte-identical.
- **splitsig:** cutoff, with `subroutine_signatures.ml` split into one file
  per routine.

Every commit uses today's dependency closures. "Critical path" is the
slowest selected proof, which bounds a run's wall time.

| Scheme | Proofs per commit (median) | CPU vs full | Commits with critical path < 30 min |
|---|---|---|---|
| full | 765 | 100% | 0 of 146 |
| pr540 | 765 | 70% | 16 |
| bazel | 383 | 55% | 28 |
| cutoff | 382 | 51% | 30 |
| splitsig | 382 | 45% | 42 |

Most commits still rerun every proof of one architecture. Those commits
edit the shared base: `x86/proofs/x86.ml` changed in 27 of them, and
`arm/proofs/decode.ml` in 25. Every proof depends on the whole base, so
no file-level scheme can avoid those reruns, and neither can splitting the
base's files (`analysis/base_usage.py`: almost every base file is used by
the base files after it).

Commits that add a proof without touching the base are the work proof
agents do. They show the largest difference:

| Scheme (26 such commits) | Proofs (median) | CPU vs full | Critical path p50 | Under 30 min |
|---|---|---|---|---|
| full | 765 | 100% | 164 min | 0 |
| pr540 | 765 | 98% | 164 min | 0 |
| bazel | 412 | 68% | 164 min | 2 |
| cutoff | 161 | 53% | 164 min | 3 |
| splitsig | 16 | 20% | 26 min | 14 |

The remaining cost is `<arch>/proofs/subroutine_signatures.ml`. It's
generated from `include/s2n-bignum.h`, so it changes whenever a routine
is added (20 commits for ARM, 17 for x86). About 230 proofs load it, including the slowest
ones. Each proof looks up only its own entry
(`assoc "name" subroutine_signatures`), and some proofs already inline
their signature "to avoid touching the shared subroutine_signatures.ml
table". One file per routine would make adding a routine rerun only the
proofs that use it.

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
- Measured so far: 20 ARM proofs, one x86 proof, a tutorial and a
  standalone proof. The full suite and the shadow workflow haven't been run
  yet.
- When a worker pool restarts, Bazel logs `Could not parse json work
  request` at INFO level. Builds succeed. I haven't diagnosed it yet.
