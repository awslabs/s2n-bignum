"""Proof input closures as the BUILD files declare them, from bazel cquery.

The analysis scripts use these functions. Paths are repository paths. An
object also stands for its assembly source, since editing the .S changes it.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import functools
from pathlib import Path, PurePosixPath
import subprocess

OBJECT_SUFFIXES = (".o", ".obj")
PROVIDER = "//tools/bazel:defs.bzl%HolLibInfo"
EXPR = ('str(target.label) + "\\t" + " ".join([f.short_path for f in '
        f'providers(target)["{PROVIDER}"].files.to_list() + providers(target)["{PROVIDER}"].objects.to_list()])')


def _repo_path(short_path: str) -> str:
    package, sep, rest = short_path.partition("/_obj/")
    return f"{package}/{rest}" if sep else short_path


@functools.lru_cache(maxsize=None)
def _libraries(root: Path) -> dict[str, frozenset[str]]:
    """Every hol_library's transitive inputs, by label."""
    output = subprocess.check_output(
        ["bazel", "cquery", "kind(hol_library, //...)", "--output=starlark", f"--starlark:expr={EXPR}"],
        cwd=root, text=True, stderr=subprocess.DEVNULL)
    result = {}
    for line in output.splitlines():
        label, _, paths = line.partition("\t")
        files = set()
        for short in paths.split():
            path = _repo_path(short)
            files.add(path)
            if path.endswith(OBJECT_SUFFIXES):
                files.add(str(PurePosixPath(path).with_suffix(".S")))
        result[label.removeprefix("@@").removeprefix("@")] = frozenset(files)
    return result


def batch_targets(root: Path, arch: str) -> list[str]:
    output = subprocess.check_output(["bazel", "query", f"kind(hol_proof, //{arch}:*)", "--output=label"],
                                     cwd=root, text=True, stderr=subprocess.DEVNULL)
    return sorted(label.split(":", 1)[1].removesuffix(".log") + ".correct" for label in output.split())


def proof_source(target: str) -> str:
    """Mirrors _proof_source in tools/bazel/defs.bzl."""
    path = PurePosixPath(target.removesuffix(".correct"))
    if path.parts[0] in ("proofs", "tutorial"):
        return f"{path}.ml"
    return f"proofs/{path.name}.ml"


def target_inputs(arch: str, target: str) -> list[str]:
    """The proof source and the object named like the target."""
    return [f"{arch}/{proof_source(target)}", f"{arch}/{target.removesuffix('.correct')}.o"]


def proof_closures(root: Path, arch: str, targets: list[str]) -> dict[str, frozenset[str]]:
    libraries = _libraries(root.resolve())
    return {t: libraries[f"//{arch}:lib/{proof_source(t)[:-len('.ml')]}"] for t in targets}


def base_closure(root: Path, arch: str) -> frozenset[str]:
    return _libraries(root.resolve())[f"//{arch}:lib/proofs/base"]
