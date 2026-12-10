# CI

Setup and drivers of the two Sail checks in
`.github/workflows/ci.yml`. Generation rebuilds every model and
compares it with [generated/](../generated/); the proof check proves
every suite on the checked-in models. Both also run locally. Commands,
logs and the refresh procedure: [docs/CI.md](../docs/CI.md).

```text
ci/
├── check.py      runs either check; refreshes generated/ and statements/
├── setup.sh      builds the generation toolchain
└── versions.env  pinned revisions of Sail, the models and OCaml packages
```
