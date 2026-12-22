"""Over-approximate which repository files each HOL Light proof target reads.

A proof's inputs are its source, everything that source names as a quoted
repository path (`needs`, `loadt`, ELF objects, ...), transitively, and the
assembly source of every named object. Quoted paths inside comments count
too, which only adds inputs. Files that the proofs read without naming them
(Makefiles, headers, generated signatures, the proof tools) are handled by
the caller as global inputs.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess

# Proofs name repository files relative to the repository root. Other quoted
# paths, such as "EC/jacobian.ml", are in the pinned HOL Light checkout.
REPO_TOPS = ("arm", "x86", "x86_att", "riscv", "common", "include", "tools")
QUOTED_PATH = re.compile(r'"((?:\./)*[A-Za-z0-9_+-][A-Za-z0-9_./+-]*/[A-Za-z0-9_./+-]+)"')
# Files that HOL Light's load directives find in the HOL Light checkout.
LOAD = re.compile(r'\b(?:needs|loadt|loads)\s+"([^"]*)"')
HOL_LIBRARY = ("EC/", "Library/", "Divstep/", "Multivariate/", "Arithmetic/", "update_database.ml")
OBJECT_SUFFIXES = (".o", ".obj")
# A load whose file the rules cannot place; its proof always runs.
UNKNOWN = "<unknown load>"


def normalize(path: str) -> str:
    return posixpath.normpath(path)


def is_repository_path(path: str) -> bool:
    return path.split("/", 1)[0] in REPO_TOPS


def without_comments(text: str) -> str:
    """OCaml source with nested (* ... *) comments removed. String literals
    outside comments are kept, including any comment markers in them."""
    out: list[str] = []
    depth, i, n = 0, 0, len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            i += 2
        elif text[i] == '"':
            end = i + 1
            while end < n and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            if not depth:
                out.append(text[i:end + 1])
            i = end + 1
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def references(text: str) -> set[str]:
    """Repository paths quoted in an OCaml source, with objects' sources.
    Contains UNKNOWN when a load directive names a file that is neither in
    the repository nor in the HOL Light library."""
    found: set[str] = set()
    for match in QUOTED_PATH.finditer(text):
        path = normalize(match.group(1))
        if not is_repository_path(path):
            continue
        found.add(path)
        if path.endswith(OBJECT_SUFFIXES):
            found.add(str(PurePosixPath(path).with_suffix(".S")))
    for match in LOAD.finditer(without_comments(text)):
        path = normalize(match.group(1))
        if not is_repository_path(path) and not path.startswith(HOL_LIBRARY):
            found.add(UNKNOWN)
    return found


class Closure:
    """Transitive repository inputs of OCaml sources in a checkout."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self._cache: dict[str, frozenset[str]] = {}
        self._direct_cache: dict[str, frozenset[str]] = {}

    def _direct(self, path: str) -> frozenset[str]:
        if path not in self._direct_cache:
            source = self.root / path
            refs = (references(source.read_text(errors="replace"))
                    if path.endswith(".ml") and source.is_file() else set())
            self._direct_cache[path] = frozenset(refs)
        return self._direct_cache[path]

    def of(self, path: str) -> frozenset[str]:
        """`path` and every repository file it reaches."""
        if path in self._cache:
            return self._cache[path]
        seen = {path}
        stack = [path]
        while stack:
            current = stack.pop()
            if current != path and current in self._cache:
                seen |= self._cache[current]
                continue
            for ref in self._direct(current):
                if ref not in seen:
                    seen.add(ref)
                    stack.append(ref)
        result = frozenset(seen)
        self._cache[path] = result
        return result


def batch_targets(root: Path, arch: str) -> list[str]:
    """The Make targets that `make fork-proofs` checks without a selection."""
    output = subprocess.check_output(
        ["make", "-s", "--no-print-directory", "-C", arch, "batch-targets"], cwd=root, text=True)
    targets = output.split()
    if not targets or len(targets) != len(set(targets)):
        raise ValueError(f"empty or duplicate {arch} proof targets")
    return targets


def target_inputs(arch: str, target: str) -> list[str]:
    """Repository files a target reads directly. Mirrors proof_source in
    tools/proof_batch/run.py."""
    path = PurePosixPath(target)
    if path.parts[0] in ("proofs", "tutorial"):
        source = PurePosixPath(arch) / path.with_suffix(".ml")
    else:
        source = PurePosixPath(arch) / "proofs" / path.with_suffix(".ml").name
    obj = PurePosixPath(arch) / path.with_suffix(".S")
    return [str(source), str(obj)]


def proof_closures(root: Path, arch: str, targets: list[str]) -> dict[str, frozenset[str]]:
    closure = Closure(root)
    result = {}
    for target in targets:
        files: set[str] = set()
        for path in target_inputs(arch, target):
            files |= closure.of(path)
        result[target] = frozenset(files)
    return result


def base_closure(root: Path, arch: str) -> frozenset[str]:
    """Inputs of the architecture base that every proof is compiled against."""
    return Closure(root).of(f"{arch}/proofs/base.ml")
