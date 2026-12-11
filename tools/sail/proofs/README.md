# Proofs

HOL Light proofs relating each generated model to s2n-bignum's
instruction relations. Each suite has one driver, which
`check-proof.sh` runs in a fresh kernel; `ci/check.py proofs` compares
the theorems it prints with [statements/](../statements/). Details:
[docs/PROOFS.md](../docs/PROOFS.md).

```text
proofs/
├── <suite>.ml                       driver of one suite (88 files)
├── *-lemmas.ml, *-support.ml        lemmas and tactics shared by suites
├── *-claims.ml, x86-avx512-*.ml     claim groups loaded by a driver
├── arm-vector-model-parameters.ml   builds claims over model parameters
├── tuple-apply-conv.ml              conversion for paired let bindings
├── report.ml                        prints a closed theorem; the only printer
├── fresh-model.ml                   loads a large model quickly
└── arm-memory-model-loader.ml       records Arm memory model equations
```
