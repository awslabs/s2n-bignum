"""Check one Sail/HOL proof suite, or audit them all (tools/bazel/defs.bzl).

The work is tools/sail/ci/check.py's `proofs` command, split so that Bazel
can cache each suite: --suite SUITE compiles and runs one driver with
check-proof.sh and audits its log against statements/SUITE.txt, --suite
arm-base compiles arm/proofs/base.ml once for the Arm suites, and --audit
runs check.py's checks of the whole model set and of every proof source.
Each runs in a private tree of copies of the declared inputs, so a suite
sees only the models it declares and check.py's paths stay in the tree.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import importlib
import json
import logging
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))

import tree  # noqa: E402

SAIL = Path("tools/sail")
ARM_BASE = ("arm_common_base.cmx", "arm_common_base.cmi", "arm_common_base.o")
# check.py's limit for one suite.
TIMEOUT = 3600


class CheckError(Exception):
    pass


def copy_inputs(root: Path, manifest: Path, execroot: Path) -> None:
    """Copies, not links: check.py resolves its own path to find the models."""
    for repo_path, exec_path in tree.read_manifest(manifest):
        dest = root / repo_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy((execroot / exec_path).resolve(), dest)


def load_check(root: Path):
    sys.path.insert(0, str(root / SAIL / "ci"))
    return importlib.import_module("check")


def proof_env(env_file: Path) -> dict[str, str]:
    """check.py's environment for a suite, with HOL Light's toolchain."""
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("SAIL_") and key not in ("HOLLIGHT_LOAD_PATH", "LD_PRELOAD")}
    env.update(json.loads(env_file.read_text()))
    env["SAIL_HOL_PROOF_BACKTRACE"] = "0"
    return env


def check_proof(root: Path, suite: str, env: dict[str, str]) -> None:
    result = subprocess.run(["bash", str(SAIL / "check-proof.sh"), suite], cwd=root, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            errors="replace", timeout=TIMEOUT)
    if result.returncode:
        raise CheckError(f"check-proof.sh {suite} failed (exit {result.returncode}):\n" +
                         "\n".join(result.stdout.splitlines()[-60:]))


def audit(root: Path, out: Path) -> None:
    check = load_check(root)
    check.validate_models(check.GENERATED)
    check.check_proof_sources(root)
    recorded = {path.stem for path in check.STATEMENTS.glob("*.txt")}
    if recorded != set(check.modes()):
        raise CheckError("statements/ does not list exactly the proof suites: missing "
                         f"{sorted(set(check.modes()) - recorded)}, extra {sorted(recorded - set(check.modes()))}")
    out.write_text(f"{len(check.model_names())} models and the sources of {len(check.modes())} suites pass\n")


def prove(root: Path, suite: str, env: dict[str, str], out: Path, base: list[Path]) -> None:
    check = load_check(root)
    build = root / SAIL / "_build"
    build.mkdir()
    for model in sorted(check.GENERATED.glob("*.ml")):
        check.validate_roots(model.name, check.without_comments(model.read_text()))
        shutil.copyfile(model, build / model.name)
    for path in base:
        shutil.copyfile(path, build / path.name)
    check_proof(root, suite, env)
    log = build / f"{suite}-proof.log"
    try:
        check.audit_proof(suite, log)
    except ValueError as error:
        raise CheckError(f"{error}\nThe end of the proof log:\n" +
                         "\n".join(log.read_text().splitlines()[-40:])) from error
    count = len(check.expected_theorems(suite))
    shutil.copyfile(log, out)
    with out.open("a") as f:
        f.write(f"{suite}: {count}/{count} theorems equal statements/{suite}.txt\n")


def compile_arm_base(root: Path, env: dict[str, str], out: Path, outputs: list[Path]) -> None:
    (root / SAIL / "_build").mkdir()
    check_proof(root, "arm-base", env)
    for dest in outputs:
        shutil.copyfile(root / SAIL / "_build" / dest.name, dest)
    out.write_text("arm-base: compiled\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--inputs", type=Path, required=True, help="manifest of declared inputs")
    parser.add_argument("--env", type=Path, help="HOL Light's environment (env.json)")
    parser.add_argument("--out", type=Path, required=True, help="log, written if the check passes")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--suite", help="a suite in statements/, or arm-base")
    mode.add_argument("--audit", action="store_true", help="check the model set and every proof source")
    parser.add_argument("--base", type=Path, action="append", default=[],
                        help="a compiled arm-base file: an input of a suite, an output of arm-base")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    with tempfile.TemporaryDirectory(prefix="s2n-sail-") as scratch:
        root = Path(scratch)
        try:
            copy_inputs(root, args.inputs, Path.cwd())
            if args.audit:
                audit(root, args.out)
            elif args.suite == "arm-base":
                compile_arm_base(root, proof_env(args.env), args.out, args.base)
            else:
                prove(root, args.suite, proof_env(args.env), args.out.resolve(),
                      [p.resolve() for p in args.base])
        except (CheckError, ValueError, subprocess.TimeoutExpired) as error:
            logging.error("%s", error)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
