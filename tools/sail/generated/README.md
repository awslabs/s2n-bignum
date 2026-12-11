# Generated HOL models

HOL Light definitions that the plugin in [backend/](../backend/)
exports from the pinned Sail models. Do not edit them by hand:
`ci/check.py refresh` rewrites them, the generation check requires them
byte for byte, and the drivers in [proofs/](../proofs/) load them. How
to read one: [docs/MODELS.md](../docs/MODELS.md).

```text
generated/
├── arm-<family>.ml  AArch64 roots of one family (71 files)
├── rv32.ml          RV32IM roots other than control transfers
├── rv32-control.ml  RV32 branches, jumps, ECALL and EBREAK
├── x86-<family>.ml  shina x86 roots of one family (14 files)
├── x86-rems-*.ml    REMS x86 arithmetic and shift roots
└── <run>.context    configuration and interpretations of one run
                     (arm, rv32, x86-shina, x86-rems)
```
