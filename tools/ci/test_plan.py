"""Run with python3 -m unittest discover -s tools/ci."""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

import deps
import plan


def runs(result: dict[str, str], family: str) -> object:
    return json.loads(result[family])


def make(changed: list[str] | None, labels: set[str] | None = None) -> dict[str, str]:
    return plan.outputs(plan.make_plan(changed, labels or set(), list(plan.PROOF_ARCHES)),
                        {}, 600.0, False)


def shard_counts(result: dict[str, str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for entry in json.loads(result["proof_shards"]):
        counts[entry["arch"]] = counts.get(entry["arch"], 0) + entry["count"]
    return counts


class References(unittest.TestCase):
    def test_objects_add_their_sources(self) -> None:
        text = 'needs "x86/proofs/base.ml";; define_from_elf "f" "x86/p384/f.o";; "EC/jacobian.ml"'
        self.assertEqual(deps.references(text),
                         {"x86/proofs/base.ml", "x86/p384/f.o", "x86/p384/f.S"})

    def test_closure_is_transitive_and_survives_cycles(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "common").mkdir()
            (root / "common/a.ml").write_text('needs "common/b.ml";;')
            (root / "common/b.ml").write_text('needs "common/a.ml";; loadt "arm/x/y.o";;')
            closure = deps.Closure(root)
            self.assertEqual(closure.of("common/a.ml"),
                             {"common/a.ml", "common/b.ml", "arm/x/y.o", "arm/x/y.S"})
            self.assertEqual(closure.of("common/b.ml"), closure.of("common/a.ml"))

    def test_target_inputs_follow_run_py(self) -> None:
        self.assertEqual(deps.target_inputs("x86", "p384/p384_jadd.correct"),
                         ["x86/proofs/p384_jadd.ml", "x86/p384/p384_jadd.S"])
        self.assertEqual(deps.target_inputs("arm", "tutorial/loop.correct"),
                         ["arm/tutorial/loop.ml", "arm/tutorial/loop.S"])


class RepositoryPlan(unittest.TestCase):
    """Rules applied to this checkout's real proofs."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.targets = {arch: deps.batch_targets(plan.ROOT, arch) for arch in plan.PROOF_ARCHES}

    def test_full_run(self) -> None:
        result = make(None)
        self.assertEqual(shard_counts(result), {a: len(t) for a, t in self.targets.items()})
        self.assertEqual(json.loads(result["proof_full"]), {"arm": True, "x86": True})
        for family, values in plan.ALL_VALUES.items():
            expected = "true" if values == [True] else json.dumps(values)
            self.assertEqual(result[family], expected, family)

    def test_label_forces_full_run(self) -> None:
        result = make(["README.md"], {plan.FULL_PROOFS_LABEL})
        self.assertEqual(json.loads(result["proof_full"]), {"arm": True, "x86": True})

    def test_documentation_runs_nothing(self) -> None:
        result = make(["README.md", "doc/x.md", "x86/proofs/README.md"])
        self.assertEqual(result["proof_shards"], "[]")
        for family in plan.FAMILIES:
            self.assertIn(result[family], ("[]", "false", ""), family)

    def test_every_proof_reads_the_base(self) -> None:
        for arch in plan.PROOF_ARCHES:
            for path in (f"{arch}/proofs/base.ml", f"{arch}/Makefile", "include/s2n-bignum.h",
                         "tools/build-proof.sh", ".github/workflows/ci.yml", "common/misc.ml"):
                result = make([path])
                self.assertTrue(json.loads(result["proof_full"])[arch], path)

    def test_routine_proof_selects_itself_and_dependents(self) -> None:
        result = make(["x86/proofs/p384_jadd_alt.ml"])
        shards = json.loads(result["proof_shards"])
        selected = {t for s in shards for t in s["proofs"].split()}
        self.assertIn("p384/p384_jadd_alt", selected)
        self.assertIn("p384/p384_jscalarmul_alt", selected)
        self.assertNotIn("p384/p384_jadd", selected)
        self.assertEqual({s["arch"] for s in shards}, {"x86"})
        # A routine's proof is not an input of the simulator or C tests.
        self.assertEqual(runs(result, "sematest"), [])
        self.assertEqual(runs(result, "tests"), [])

    def test_assembly_selects_its_proof_and_library_jobs(self) -> None:
        result = make(["arm/p384/p384_montjadd.S"])
        selected = {t for s in json.loads(result["proof_shards"]) for t in s["proofs"].split()}
        self.assertIn("p384/p384_montjadd", selected)
        self.assertNotIn("generic/word_min", selected)
        for family in ("tests", "awslc", "macho", "sematest"):
            self.assertEqual(runs(result, family), ["arm"], family)
        self.assertEqual(result["sde"], "false")

    def test_shared_common_file_selects_its_users(self) -> None:
        result = make(["common/mlkem_mldsa.ml"])
        counts = shard_counts(result)
        for arch in plan.PROOF_ARCHES:
            self.assertGreater(counts[arch], 0)
            self.assertLess(counts[arch], len(self.targets[arch]))

    def test_instruction_model_runs_cosimulation(self) -> None:
        result = make(["x86/proofs/x86.ml"])
        self.assertTrue(json.loads(result["proof_full"])["x86"])
        self.assertEqual(runs(result, "sematest"), ["x86"])
        self.assertEqual(result["sde"], "true")
        self.assertEqual(result["sail_proofs"], "true")

    def test_unknown_path_runs_everything(self) -> None:
        result = make(["new-top-level-file"])
        self.assertEqual(json.loads(result["proof_full"]), {"arm": True, "x86": True})
        self.assertEqual(runs(result, "tests"), ["arm", "x86"])

    def test_sail_only(self) -> None:
        result = make(["tools/sail/backend/x.ml"])
        self.assertEqual(result["proof_shards"], "[]")
        self.assertEqual(result["sail_generation"], "true")
        self.assertEqual(runs(result, "tests"), [])

    def test_deleted_proof_dependency_still_selects(self) -> None:
        # A diff lists a deleted file; proofs that still name it must run.
        result = make(["x86/p384/p384_jadd_alt.S"])
        selected = {t for s in json.loads(result["proof_shards"]) for t in s["proofs"].split()}
        self.assertIn("p384/p384_jadd_alt", selected)


class SoundnessRules(unittest.TestCase):
    """Changes found to escape an earlier version of the rules."""

    def test_files_at_the_architecture_root_run_every_proof(self) -> None:
        # cpp finds a quoted include in the current directory, <arch>/,
        # before include/; make prefers GNUmakefile and makefile.
        for path in ("x86/_internal_s2n_bignum_x86.h", "arm/GNUmakefile", "x86/makefile",
                     "arm/p384/new_macros.h", "x86/generic/x.inc"):
            arch = path.split("/")[0]
            self.assertTrue(json.loads(make([path])["proof_full"])[arch], path)
        self.assertFalse(json.loads(make(["arm/README.md"])["proof_full"])["arm"])

    def test_specification_change_runs_the_inventory(self) -> None:
        result = plan.outputs(plan.make_plan(["x86/proofs/bignum_add_p256.ml"], set(),
                                             list(plan.PROOF_ARCHES), {"arm": False, "x86": True}),
                              {}, 600.0, False)
        self.assertEqual(json.loads(result["proof_full"]), {"arm": False, "x86": True})

    def test_spec_theorems_match_collect_specs(self) -> None:
        names = plan.spec_theorems("HEAD", "x86")
        self.assertIn("BIGNUM_ADD_P256_SUBROUTINE_CORRECT", names)
        self.assertEqual(names, sorted(names))

    def test_unknown_load_always_runs_its_proof(self) -> None:
        refs = deps.references('needs "somewhere/else.ml";; (* needs "ignored/x.ml";; *)')
        self.assertEqual(refs, {deps.UNKNOWN})
        self.assertEqual(deps.references('needs "EC/jacobian.ml";;'), set())

    def test_paths_are_normalized(self) -> None:
        self.assertEqual(deps.references('"x86/proofs/../../common/a.ml" "./common/b.ml"'),
                         {"common/a.ml", "common/b.ml"})

    def test_tutorial_assembly_is_assembled_by_the_tests(self) -> None:
        self.assertEqual(runs(make(["x86/tutorial/new_helper.S"]), "tests"), ["x86"])

    def test_sail_markdown_runs_the_sail_tests(self) -> None:
        self.assertEqual(make(["tools/sail/README.md"])["sail_generation"], "true")


class Shards(unittest.TestCase):
    def test_split_and_order(self) -> None:
        targets = ["a.correct", "b.correct", "c.correct", "new.correct"]
        seconds = {"a.correct": 10.0, "b.correct": 5000.0, "c.correct": 100.0}
        shards = plan.shard("x86", targets, seconds, 600.0)
        self.assertEqual([(s["shard"], s["proofs"]) for s in shards],
                         [("fast", "c a"), ("slow", "new b")])

    def test_single_tier(self) -> None:
        shards = plan.shard("arm", ["a.correct"], {"a.correct": 1.0}, 600.0)
        self.assertEqual([(s["shard"], s["count"]) for s in shards], [("all", 1)])
        self.assertEqual(plan.shard("arm", [], {}, 600.0), [])


if __name__ == "__main__":
    unittest.main()
