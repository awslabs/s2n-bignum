"""Check hol_library declarations against their sources.

For each library, the files that its needs/loadt/loads lines load must be
its deps, and the objects that its code names must be its objects. Loads
count even inside comments, because inline_load expands them; object names
in comments don't. A missing entry fails here with the line to add, instead of
failing the proof in its sandbox. A stale entry would only cost reruns, but
fails here too so that the BUILD files stay exact.

Run by the :lint test of each package (hol_lint_test in defs.bzl).
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import json
import logging
import posixpath
import re
import sys
from pathlib import Path

# Top-level directories of repository paths. Other loads, such as
# "EC/jacobian.ml", are in the HOL Light checkout.
REPO_TOPS = ("arm", "x86", "x86_att", "riscv", "common", "include", "tools")
LOAD = re.compile(r'\b(?:needs|loadt|loads)\s+"([^"]*)"')
QUOTED_OBJECT = re.compile(r'"((?:\./)*[A-Za-z0-9_+-][A-Za-z0-9_./+-]*\.(?:o|obj))"')


def without_comments(text: str) -> str:
    """OCaml source without its nested (* ... *) comments. String literals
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


def in_repository(path: str) -> bool:
    return path.split("/", 1)[0] in REPO_TOPS


def referenced(text: str) -> tuple[set[str], set[str]]:
    """(loaded repository files, named objects) of an OCaml source."""
    loads = {posixpath.normpath(m) for m in LOAD.findall(text)}
    objects = {posixpath.normpath(m) for m in QUOTED_OBJECT.findall(without_comments(text))}
    return {p for p in loads if in_repository(p)}, {p for p in objects if in_repository(p)}


def label_of(path: str) -> str:
    """The label that names a file's library or object, as BUILD files write it."""
    top, _, rest = path.partition("/")
    package = top if top in ("arm", "x86", "riscv", "common") else ""
    rest = rest if package else path
    if path.endswith(".ml"):
        return f"//{package}:lib/{rest[:-len('.ml')]}"
    return f"//{package}:obj/{rest}"


def lint(entries: list[dict]) -> list[str]:
    errors = []
    for entry in entries:
        src = entry["src"]
        loads, objects = referenced(Path(src).read_text(errors="replace"))
        implicit = set(entry["implicit"])
        unread = set(entry["unread"])
        for kind, found, declared in (("deps", loads, set(entry["deps"])),
                                      ("objects", objects, set(entry["objects"]))):
            for path in sorted(found - declared - unread):
                errors.append(f"{entry['label']}: {src} loads or reads {path}; add \"{label_of(path)}\" to {kind}")
            for path in sorted(declared - found - implicit):
                errors.append(f"{entry['label']}: {src} never loads or reads {path}; remove it from {kind}")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--manifest", type=Path, required=True, help="JSON written by hol_lint")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    entries = json.loads(args.manifest.read_text())
    errors = lint(entries)
    for error in errors:
        logging.error("%s", error)
    logging.info("%d libraries, %d problems", len(entries), len(errors))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
