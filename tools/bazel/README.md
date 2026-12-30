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
python3 tools/bazel/gen_build.py --output BUILD.bazel   # about 30 s; BUILD.bazel is not checked in
bazel build //:arm_proofs                               # every ARM proof and the theorem inventory
bazel build //:arm_generic_bignum_add                   # one proof: <arch>_<target with / as _>
```

Proof logs are at `bazel-bin/_logs/<arch>/<target>.correct`. Results go to
the disk cache in `~/.cache/s2n-bignum-bazel` (see `.bazelrc`). If the
linker cannot find `libgmp`, also export `LIBRARY_PATH`.

## How it works

`gen_build.py` declares four kinds of action per architecture. Their
inputs come from `deps.py`, a copy of `tools/ci/deps.py` from #540.

| Action | Inputs | Runs |
|---|---|---|
| `s2n_object` | `.S`, headers, `Makefile` | `make -C <arch> <object>` |
| `hol_base` | `proofs/base.ml` closure | `compiler.py`: `Proof_base` and `serve.native` |
| `hol_plugin` | the proof's `.ml` closure, base | `compiler.py`: one `.cmxs`, or a standalone `.native` |
| `hol_proof` | plugin, closure, objects | forks the proof from an initialized base |

Two pieces make this as fast as `fork-proofs` and safer than a dependency
scanner:

- **Each action runs in a tree of only its declared inputs**, at their
  repository paths (`tree.py`). Proofs open files by relative path, so an
  input that the generator missed makes the proof fail. It can't be
  silently skipped. The generator only has to over-approximate.
- **Proof checks run in a persistent multiplex worker** (`proof_worker.py`,
  `serve.ml`). The worker initializes the base once (about 40 s on ARM),
  then forks one child per proof, the same way `worker.ml` does. A new
  base is a new worker key, so Bazel restarts the worker.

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
  sharding and result reuse. `bazel query 'rdeps(//:arm_proofs, //:common/misc.ml)'`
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

## Limitations and next steps

- `HOLDIR` and the OCaml switch aren't hermetic. They're keyed by a
  fingerprint (`hol_light.bzl`): the HOL Light commit, the digests of its
  build products, and the tool versions.
- The trees block undeclared repository-relative reads, not reads by
  absolute path. Proofs with a load the generator can't place get
  `no-cache` (none today).
- `inline_load.ml` writes absolute paths. `actions.py` rewrites them to
  `/proc/self/cwd`, so the base matches every proof byte for byte, and
  outputs don't depend on where an action ran.
- Measured so far: 20 ARM proofs, one x86 proof, a tutorial and a
  standalone proof. The full suite and the shadow workflow haven't been run
  yet.
- When a worker pool restarts, Bazel logs `Could not parse json work
  request` at INFO level. Builds succeed. I haven't diagnosed it yet.
