"""Run Make steps for a make_check action (tools/bazel/defs.bzl).

The steps run in a private tree of copies of the declared inputs. Copies,
unlike tree.py's links, let Make rules rewrite inputs, as the x86_att
rules do, without writing through a link into the source. The log keeps
the tail of each step's output; it exists only if every step passed.
Files that the steps make can be kept as outputs (--output).
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import json
import logging
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))

import tree  # noqa: E402


INPUT_TIME = 946684800  # 2000-01-01, older than anything a step makes


class CheckError(Exception):
    pass


def copy_inputs(root: Path, manifest: Path, execroot: Path) -> None:
    placed: dict[str, Path] = {}
    for repo_path, exec_path in tree.read_manifest(manifest):
        source = (execroot / exec_path).resolve()
        if repo_path in placed:
            if placed[repo_path] != source:
                raise CheckError(f"two inputs at {repo_path}: {placed[repo_path]} and {source}")
            continue
        placed[repo_path] = source
        dest = root / repo_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source, dest)
        # One time for every input, so that Make treats each checked-in
        # file as up to date with its prerequisites, as in a checkout
        # where it was regenerated, whatever order the copies were made in.
        os.utime(dest, (INPUT_TIME, INPUT_TIME))


FAILURE = re.compile(r"disparity|error|fail|mismatch", re.IGNORECASE)


def interesting(output: str) -> list[str]:
    """Output without the C tests' passing cases (tens of MB), so that a failure is in the tail."""
    lines = [line for line in output.splitlines() if not line.startswith("OK:")]
    kept: list[str] = []
    for line in lines:
        if line == "All OK" and kept and kept[-1].startswith("Testing "):
            kept.pop()
        else:
            kept.append(line)
    return kept


def run_steps(args: argparse.Namespace, root: Path, env: dict[str, str]) -> None:
    """Run each step and log the tail of its output; fail if a step fails or an --unchanged file changed."""
    before = {path: path.read_bytes() for d in args.unchanged for path in sorted((root / d).rglob("*"))
              if path.is_file()}
    kept = []
    for step in args.step:
        target, *variables = shlex.split(step)
        directory, _, goal = target.partition(":")
        command = ["make", "-s", "--no-print-directory", "-C", directory, *([goal] if goal else []), *variables]
        result = subprocess.run(command, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, errors="replace")
        lines = interesting(result.stdout)
        if result.returncode:
            errors = [line for line in lines if FAILURE.search(line)]
            raise CheckError(f"{shlex.join(command)} failed (exit {result.returncode}).\n"
                             "Lines that report errors:\n" + "\n".join(errors[:50]) +
                             "\nLast lines:\n" + "\n".join(lines[-20:]))
        kept += [f"$ {shlex.join(command)}", *lines[-50:]]
    changed = [str(path.relative_to(root)) for path, text in before.items()
               if not path.is_file() or path.read_bytes() != text]
    if changed:
        raise CheckError("checked-in files differ from what Make regenerates:\n  " + "\n  ".join(changed))
    for output in args.output:
        repo_path, _, dest = output.partition("=")
        shutil.copy(root / repo_path, dest)
    Path(args.out).write_text("\n".join(kept) + "\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--env", type=Path, required=True, help="tool environment (env.json)")
    parser.add_argument("--inputs", type=Path, required=True, help="manifest of declared inputs")
    parser.add_argument("--step", action="append", required=True, help="DIR:TARGET [VAR=VALUE...], run in order")
    parser.add_argument("--unchanged", action="append", default=[], help="directory whose input files must not change")
    parser.add_argument("--out", required=True, help="log of the steps, written if they all pass")
    parser.add_argument("--output", action="append", default=[], help="REPO_PATH=DEST: a file the steps make")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    env = dict(os.environ, **json.loads(args.env.read_text()))
    with tempfile.TemporaryDirectory(prefix="s2n-check-") as scratch:
        root = Path(scratch)
        try:
            copy_inputs(root, args.inputs, Path.cwd())
            run_steps(args, root, env)
        except CheckError as error:
            logging.error("%s", error)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
