# Sail plugin

The `hol_light` target for the Sail compiler. `run.sh` loads it into
Sail, which hands it the type-checked model; the plugin translates the
selected instruction forms into the HOL Light models in
[generated/](../generated/). How the translation works and what it
assumes: [docs/BACKEND.md](../docs/BACKEND.md).

```text
backend/
├── sail_plugin_hol_light.ml  the translator: selection, translation, output
├── entry.ml                  entry type: one form and its Sail call
├── hol_term.ml               HOL term type and binding simplification
├── numeric_decision.ml       fixed rules for numeric facts and constants
├── arm.ml                    AArch64 entries, cuts and assumptions
├── rv32.ml                   RV32IM entries and cuts
├── rv32.json                 sail-riscv configuration (RV32, 32 registers)
├── x86.ml                    x86 form names, widths and state bindings
├── x86_shina.ml              shina x86 entries, cuts and assumptions
└── x86_rems.ml               REMS x86 entries, cuts and model checks
```
