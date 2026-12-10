# Tests

Tests of the plugin and the tooling. They check the translator and the
checks, not the instruction models. `ci/check.py generate` runs them
all.

```text
tests/
├── test_backend.py           runs the plugin on small Sail programs
├── unit_frontend.ml          Sail driver that test_backend.py uses
├── test_entry_catalogue.py   checks the entry tables against Sail sources
├── test_selection.py         checks which functions a root keeps
├── typed_ast_selection.ml    program that test_selection.py runs
├── test_simplify.py          checks binding simplification on random terms
├── simplify_check.ml         program that test_simplify.py runs
├── test_x86_forms.py         checks the x86 form lists
├── test_coverage.py          checks the Arm and RV32 lists and log audit
├── test_ci.py                checks ci/check.py on fake models and logs
├── test_layout.py            checks file layout, links and proof sources
├── test_upstream_launcher.py checks that run.sh reads the model inputs
└── _project.py               locates tools/sail for the tests
```
