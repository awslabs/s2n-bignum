"""Directory trees that hold exactly an action's declared inputs.

Proofs name repository files by relative path, so running one in a tree
that has only its declared inputs at their repository paths makes any
undeclared repository read fail. This holds with or without Bazel's own
sandbox, which persistent workers do not get by default.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import os
from pathlib import Path


def read_manifest(manifest: Path) -> list[tuple[str, str]]:
    """(repository path, execution path) pairs, one per tab-separated line."""
    pairs = []
    for line in manifest.read_text().splitlines():
        repo_path, exec_path = line.split("\t")
        if repo_path.startswith("/") or ".." in Path(repo_path).parts:
            raise ValueError(f"input outside the repository tree: {repo_path}")
        pairs.append((repo_path, exec_path))
    return pairs


def populate(root: Path, manifest: Path, execroot: Path, extra: list[tuple[str, Path]] = ()) -> None:
    """Symlink every input of manifest (and extra) into root at its repository path.

    Directories are created as real directories, so proofs can write
    scratch files next to their sources without touching the inputs."""
    entries = [(repo, (execroot / path).resolve()) for repo, path in read_manifest(manifest)]
    entries += [(repo, path.resolve()) for repo, path in extra]
    for repo_path, target in entries:
        link = root / repo_path
        if link.exists() or link.is_symlink():
            if link.resolve() != target:
                raise ValueError(f"two inputs at {repo_path}: {link.resolve()} and {target}")
            continue
        link.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            raise FileNotFoundError(f"missing input {target} for {repo_path}")
        os.symlink(target, link)
