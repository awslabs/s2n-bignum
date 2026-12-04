# Theorem statements

One file per proof suite records the name and printed statement of
every theorem the suite must prove. The proof check compares each
printed theorem with this record byte for byte, so a weakened or
renamed theorem fails. Kinds, names and counts:
[docs/STATEMENTS.md](../docs/STATEMENTS.md).

```text
statements/
├── arm-<family>.txt  one AArch64 suite (71 files)
├── rv32.txt          the RV32IM suite
├── x86-<family>.txt  one shina x86 suite (14 files)
└── x86-rems-*.txt    the two REMS x86 suites
```
