# Sail comparison of s2n-bignum's instruction models

s2n-bignum's proofs rest on hand-written HOL Light models of AArch64,
RV32IM and x86 instructions. This directory holds a plugin for the
[Sail](https://github.com/rems-project/sail) compiler that exports
instruction bodies from independent Sail specifications as HOL Light
relations, so that they can be compared with those models.

The plugin is described in [docs/BACKEND.md](docs/BACKEND.md).

```text
tools/sail/
├── README.md            this overview
├── UPSTREAM-NOTICES.md  notices of the translated Sail sources
├── .gitignore           ignores _build/ and Python caches
├── build.sh             builds the plugin into _build/
├── run.sh               runs Sail with the plugin on one family
├── backend/             the Sail plugin: translator and instruction tables
├── patches/             patch that makes Sail's frontend deterministic
├── scripts/             lists of the forms that need a theorem
├── ci/                  pinned revisions of Sail and the models
├── docs/                reference documentation
└── tests/               tests of the plugin and the tooling
```
