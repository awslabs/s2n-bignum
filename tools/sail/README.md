# Sail comparison of s2n-bignum's instruction models

s2n-bignum's proofs rest on hand-written HOL Light models of AArch64,
RV32IM and x86 instructions. This directory checks those models against
independent [Sail](https://github.com/rems-project/sail) specifications.
A Sail compiler plugin exports Sail instruction bodies as HOL Light
relations, and HOL Light proofs show, for each instruction form, that
the two relations agree or give a state on which they differ. Two CI
checks keep this current: one regenerates the models, the other reruns
the proofs.

Start with [docs/CLAIMS.md](docs/CLAIMS.md).

```text
tools/sail/
├── README.md            this overview
├── CONTRIBUTING.md      how to cover a new s2n-bignum instruction
├── UPSTREAM-NOTICES.md  notices of the translated Sail sources
├── .gitignore           ignores _build/ and Python caches
├── build.sh             builds the plugin into _build/
├── run.sh               runs Sail with the plugin on one family
├── check-proof.sh       compiles and runs one proof suite
├── backend/             the Sail plugin: translator and instruction tables
├── patches/             patch that makes Sail's frontend deterministic
├── scripts/             lists of the forms that need a theorem
├── generated/           HOL Light models exported from Sail
├── proofs/              HOL Light proofs, one driver per suite
├── statements/          the recorded statement of every theorem
├── ci/                  setup and drivers of the two CI checks
├── docs/                reference documentation
└── tests/               tests of the plugin and the tooling
```
