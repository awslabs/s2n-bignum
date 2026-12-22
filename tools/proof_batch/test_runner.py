"""Run with python3 -m unittest discover -s tools/proof_batch.

A stand-in for worker.native speaks the same status protocol, so these
tests exercise runner.run_batch without HOL Light.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import io
import os
from pathlib import Path
import sys
import tempfile
import textwrap
import time
import unittest
from contextlib import redirect_stdout
from unittest import mock

import runner

# Runs its tasks one at a time. A task named bad* fails, slow* hangs.
FAKE_WORKER = textwrap.dedent('''\
    #!/usr/bin/env python3
    import os, sys, time
    status = open(os.environ["PROOF_BATCH_STATUS"], "w")
    print("ready\\t0.1\\t-", file=status, flush=True)
    args = sys.argv[3:]
    for artifact, log in zip(args[0::2], args[1::2]):
        name = os.path.basename(artifact)
        start = time.time()
        if name.startswith("slow"):
            time.sleep(30)
        with open(log, "w") as stream:
            if name.startswith("bad"):
                stream.write("Exception: Failure \\"tactic\\"\\n")
            else:
                stream.write(f"Running time: 0.100000 sec, Start unixtime: {start:.6f}, "
                             f"End unixtime: {start + 0.1:.6f}\\n")
                stream.write("Proof batch plugin returned\\n")
        if name.startswith("bad"):
            print(f"exit 1\\t0.1\\t{log}", file=status, flush=True)
        else:
            os.rename(log, log + ".exited")
            print(f"ok\\t0.1\\t{log}", file=status, flush=True)
    ''')


class RunBatch(unittest.TestCase):
    def setUp(self) -> None:
        self.directory = tempfile.TemporaryDirectory()
        self.root = Path(self.directory.name)
        self.worker = self.root / "worker.py"
        self.worker.write_text(FAKE_WORKER)
        self.worker.chmod(0o755)

    def tearDown(self) -> None:
        self.directory.cleanup()

    def run_batch(self, names: list[str], fail_fast: bool) -> tuple[bool, str, float]:
        tasks = [(self.root / f"{name}.cmxs", self.root / "logs" / "arch" / f"{name}.correct")
                 for name in names]
        output = io.StringIO()
        start = time.monotonic()
        with redirect_stdout(output), mock.patch.dict(os.environ, {"GITHUB_ACTIONS": "true"}):
            ok = runner.run_batch(self.worker, tasks, 1, self.root / "logs" / "base.log",
                                  fail_fast=fail_fast,
                                  sources={tasks[0][1].resolve(): "arch/proofs/first.ml"})
        return ok, output.getvalue(), time.monotonic() - start

    def test_publishes_passing_proofs(self) -> None:
        ok, output, _ = self.run_batch(["good1", "good2"], fail_fast=False)
        self.assertTrue(ok, output)
        self.assertTrue((self.root / "logs/arch/good2.correct").is_file())
        self.assertNotIn("::error", output)

    def test_failure_is_annotated_and_the_batch_continues(self) -> None:
        ok, output, _ = self.run_batch(["bad", "good"], fail_fast=False)
        self.assertFalse(ok)
        self.assertIn("::error file=arch/proofs/first.ml,title=Proof failed::arch/bad.correct", output)
        self.assertTrue((self.root / "logs/arch/good.correct").is_file())
        self.assertTrue((self.root / "logs/arch/bad.correct.partial").is_file())

    def test_fail_fast_stops_the_batch(self) -> None:
        ok, output, seconds = self.run_batch(["good", "bad", "slow"], fail_fast=True)
        self.assertFalse(ok)
        self.assertLess(seconds, 20, output)
        self.assertIn("slow.correct: stopped after the first failure", output)
        self.assertEqual(output.count("::error"), 1, output)
        self.assertTrue((self.root / "logs/arch/good.correct").is_file())


if __name__ == "__main__":
    sys.exit(unittest.main())
