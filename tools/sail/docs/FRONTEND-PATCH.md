# Deterministic Sail frontend

`patches/deterministic-frontend.patch` applies to `SAIL_COMMIT` in
`ci/versions.env`. CI setup applies it before building the compiler and
its library. Local builds need the same patch. Other targets retain their
default behaviour unless they explicitly install the new hooks.

The patch includes upstream Sail compiler code. Its source revision and
BSD-2-Clause notices are preserved in
[UPSTREAM-NOTICES.md](../UPSTREAM-NOTICES.md#sail-library).

The HOL target translates the checked syntax tree, so removing solver-driven
choices from the exporter alone is insufficient. The frontend can also
remove code after assertions, discard impossible match clauses, choose
numeric expressions for `sizeof`, infer bitvector literals, replace
generated numeric variables and insert pattern wildcards.

The patch separates required type checks from optional elaboration:

- `optional_prover` and `optional_unique_solver` let the HOL target use
  `backend/numeric_decision.ml` for optional facts and constants. A selected
  fact has its expected result before z3 is called. Validation failure
  raises an exception outside the ordinary translation fallback path.
- `opt_preserve_patterns` skips completeness-driven wildcard insertion.
  The exporter checks the original patterns and exhaustiveness itself.
- `opt_fail_on_unknown` makes an unresolved required solver check fatal
  instead of allowing it to choose a fallback elaboration. Failed checks
  are remembered and checked again before publishing, so catching their
  exceptions does not permit export. The HOL target also disables
  solver-based exponential constraint linearization.

The ordinary frontend type checks still use z3. The target does not run
Sail's monomorphization or general optimization passes. Its initial
syntactic rewrite and the RV32 instruction split are rechecked under the
same hooks.

The remaining `prove` calls check type compatibility, argument and index
bounds, declared constraints and consistency. They do not return a
simplified expression or a numeric witness. A rejected type candidate may
be followed by another candidate in Sail's fixed search order, but an
unresolved query cannot count as rejection: `ensure_determinate` makes
that failure fatal even if the candidate's error handler caught it.
Optional choices between two acceptable elaborations use the hooks
instead. The only numeric-witness path, `solve_unique`, also uses the
fixed rules; solver-provided witnesses are not consumed by this target.

This is not a proof that Sail elaboration or the numeric rules preserve
semantics. They remain trusted code. The intended contract is that solver
availability, timeouts and unknown answers can affect whether export
succeeds, but not which HOL code a successful export emits. The contract
assumes that the solver's definite answers are correct: a wrong definite
answer to a required check can make Sail try its next candidate, or make
`closed_scalar_value` in `backend/entry.ml` find no constant, and only
the byte comparison with `generated/` catches that.
