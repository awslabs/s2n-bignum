"""Run one sematest shard, for sematest_test in tools/bazel/defs.bzl.

`make sematest` (tools/run-sematest.sh) runs the simulator on every core
for 40 minutes from a random seed. A shard instead runs a fixed number of
cases from a fixed seed, so its result depends only on its inputs and
Bazel can cache it. With seed 0 it runs a timed campaign from a random
seed, as `make sematest` does, to find new cases; that is never cached.

The executor builds and runs a binary per case next to its sources, so
the shard runs in a tree of copies, as make_check.py does. Like
run-sematest.sh, a log line with "error:" or "exception:" fails it.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import logging
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import tree  # noqa: E402

FAILURE = re.compile(r"error:|exception:", re.IGNORECASE)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--inputs", type=Path, required=True, help="manifest: repository path, runfiles path")
    parser.add_argument("--simulator", required=True, help="repository path of simulator.native")
    parser.add_argument("--seed", type=int, required=True, help="0: a random seed and the default time limit")
    parser.add_argument("--cases", type=int, required=True)
    parser.add_argument("--env", action="append", default=[], help="VAR=VALUE for the executor")
    parser.add_argument("--tool", action="append", default=[], help="VAR=REPO_PATH: VAR names that copy's absolute path")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    root = Path(os.environ.get("TEST_TMPDIR", "/tmp")) / "tree"
    for repo_path, runfile in tree.read_manifest(args.inputs):
        dest = root / repo_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(Path(runfile).resolve(), dest)
    env = dict(os.environ)
    for setting in args.env:
        variable, _, value = setting.partition("=")
        env[variable] = value
    for setting in args.tool:
        variable, _, repo_path = setting.partition("=")
        env[variable] = str(root / repo_path)
    if args.seed:
        env.update(
            S2N_BIGNUM_SEMATEST_SEED=str(args.seed),
            S2N_BIGNUM_SEMATEST_CASES=str(args.cases),
            # The case count, not the clock, must end the run, so that the
            # cases checked depend only on the seed.
            S2N_BIGNUM_SEMATEST_SECONDS="1e9",
        )
    log_path = Path(os.environ.get("TEST_UNDECLARED_OUTPUTS_DIR", root)) / "sematest.log"
    with open(log_path, "w") as log:
        result = subprocess.run([root / args.simulator], cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    lines = log_path.read_text(errors="replace").splitlines()
    failures = [line for line in lines if FAILURE.search(line)]
    print("\n".join(lines[-100:]))
    if result.returncode or failures:
        logging.error("sematest seed %d failed (exit %d); lines that report errors:\n%s",
                      args.seed, result.returncode, "\n".join(failures[:50]))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
