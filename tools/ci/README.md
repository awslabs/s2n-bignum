# How CI selects jobs and proofs

The first CI job, `plan`, runs [`plan.py`](plan.py) on the tested merge commit. It compares
the merge with its first parent, the tip of the base branch, and decides which jobs and which
HOL Light proofs the change can affect. The job summary lists every decision and the files that
caused it. `ci-status` passes when every job the plan selected passed. It also fails when the
plan itself failed.

A new push to a pull request cancels the checks still running for the previous push.

## Forcing a full run

| Want | Do |
|---|---|
| Every job and every proof | Add the `full-proofs` label, then **Re-run all jobs** (or push) |
| Every failure in a shard, not only the first | Add the `proofs-no-fail-fast` label, then re-run |

`main` always runs every proof: the [baseline workflow](../../.github/workflows/proof-timing-baseline.yml)
measures each `main` commit that a pull request's run did not already measure in full.

## Rules

A changed file runs **everything** when it is under `.github/`, `include/` or `tools/` (except
`tools/sail/`), or when it is outside the directories below. Documentation (`*.md` in a
subdirectory other than `tools/sail/`, top-level `README.md` and similar, `doc/`) and
`codebuild/` run nothing.

| Change | Runs |
|---|---|
| `arm/` or `x86/` library files (assembly, Makefile, ...) | that architecture's C tests, AWS-LC, Mach-O and cosimulation jobs, and its affected proofs |
| `x86_att/` | x86 C tests, AWS-LC and Mach-O |
| A file in the input closure of `<arch>/proofs/simulator.ml` | that architecture's cosimulation jobs |
| A file in the input closure of a tutorial | that tutorial job |
| `riscv/` | the RISC-V jobs |
| `tools/sail/`, or an input of `tools/sail/proofs/` | the Sail jobs |
| `tests/`, `benchmarks/`, `non_ct_functions.txt` | the C tests |
| Any `.S` under `arm/` or `x86/` | that architecture's C tests, which also assemble every object the proof batch reads |

**Proofs.** [`deps.py`](deps.py) computes each proof target's input closure: its source, every
repository path quoted in it (through `needs`, `loadt`, object files, ...) transitively, and the
assembly source of each object. Quoted paths in comments count too, and `..` is resolved. A
proof whose source loads (`needs`, `loadt`, `loads`) a file that is neither in the repository nor
in the HOL Light library always runs. An architecture runs every proof when a change touches:

- its `proofs/base.ml` closure or `proofs/specifications.txt`;
- any file directly in `<arch>/` (the Makefile, a `GNUmakefile`, a header that would shadow
  `include/` for the assembler, which runs there) or any `.h`, `.inc`, `.i` or `.mk` file below
  it;
- a global file above;
- the set of `*_SUBROUTINE_CORRECT`/`_SAFE` theorems its proof sources define, because only a
  full run checks the theorem inventory.

Otherwise it runs the proofs whose closure contains a changed file. Inputs that proofs read
without naming them, such as headers, generated signatures and the proof tools, are all global
files. The plan job also runs `check-axioms` for both architectures, which every proof batch
runs first.

## Shards

The selected proofs of each architecture are ordered slowest first by the base commit's recorded
timings and split into two shards on separate runners. Proofs that took under 10 minutes go to the
`fast` shard, which reports in about half an hour. Others go to the `slow` shard, which takes as
long as its slowest proof. Proofs without a recorded timing count as slow. On pull requests
each shard stops at its first failed proof. Its annotations appear on the run page as soon as a
proof fails.

The [proof workflow](../../.github/workflows/proofs.yml)'s merge job, named
`s2n-bignum-proofs (<arch>)`, requires every shard to pass. On a full run it also checks the
theorem inventory, and it publishes the combined timings for the
[timing report](../proof_timing/report.py).

## Other workflows

- [HOL Light cache](../../.github/workflows/hol-light-cache.yml) saves HOL Light builds in
  `main`'s cache scope, which pull requests only read.

## Tests

```bash
python3 -m unittest discover -s tools/ci
python3 tools/ci/plan.py --files x86/proofs/p384_jadd_alt.ml --timings
```

The second command shows what CI would run for a change to that file, without timings.
