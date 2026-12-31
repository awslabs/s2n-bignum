"""Bazel actions for assembling objects and compiling HOL Light proofs.

Each subcommand builds a private tree of its declared inputs (tree.py) and
runs the same step that `make fork-proofs` runs, from tools/proof_batch:

    object  make -C ARCH TARGET, through the architecture Makefile
    base    the shared Proof_base module and the serving worker
    plugin  one proof's .cmxs plugin, or a standalone .native
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import json
import logging
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "proof_batch"))
sys.path.insert(0, str(HERE))

import compiler  # noqa: E402
import tree  # noqa: E402

BASE_FILES = ("proof_base.ml", "proof_base.cmi", "proof_base.cmx", "proof_base.o")
# inline_load.ml writes absolute source paths into comments and #line
# directives. Each action has its own tree, so they are rewritten to one
# name: the base must appear byte for byte in every proof (split_prefix),
# and outputs must not depend on where an action ran, for caching.
TREE_NAME = b"/proc/self/cwd"


def inline(label: str, root: Path, source: Path, dest: Path, env: dict[str, str]) -> bytes:
    compiler.run(label, ["ocaml", Path(env["HOLDIR"]) / "inline_load.ml", source, dest], cwd=root, env=env)
    text = dest.read_bytes()
    for prefix in {str(root), str(root.resolve())}:
        text = text.replace(prefix.encode() + b"/", TREE_NAME + b"/")
    dest.write_bytes(text)
    return text


def ocaml_env(env_file: Path) -> dict[str, str]:
    """The switch's environment, also for compiler.py's own subprocesses."""
    os.environ.update(json.loads(env_file.read_text()))
    return dict(os.environ)


def assemble(args: argparse.Namespace, root: Path, env: dict[str, str]) -> None:
    compiler.run(args.target, ["make", "-s", "--no-print-directory", "-C", args.arch, args.target],
                 cwd=root, env=env)
    shutil.copyfile(root / args.arch / args.target, args.out)


def link_server(build_dir: Path, holdir: Path, env: dict[str, str]) -> None:
    """Link serve.ml with the base, as runner.build_worker links worker.ml."""
    shutil.copyfile(HERE / "serve.ml", build_dir / "serve.ml")
    ocaml = ["ocamlfind", "ocamlopt"]
    compiler.run("serve.ml", [*ocaml, "-package", "unix,dynlink", "-c", "serve.ml"],
                 cwd=build_dir, env=env)
    compiler.run("serve.native", [*ocaml, "-linkall", "-package", "zarith,unix,dynlink", "-linkpkg",
                                  "-I", holdir, holdir / "hol_lib.cmxa", "proof_base.cmx",
                                  "serve.cmx", "-o", "serve.native"], cwd=build_dir, env=env)


def compile_base(args: argparse.Namespace, root: Path, env: dict[str, str]) -> None:
    holdir = Path(env["HOLDIR"])
    pp = subprocess.check_output([holdir / "hol.sh", "-pp"], text=True, env=env).strip()
    out = Path(args.out).resolve()
    with tempfile.TemporaryDirectory(prefix="hol-base-") as scratch:
        build = Path(scratch)
        inline("proofs/base.ml", root, Path(args.arch) / "proofs/base.ml", build / "proof_base.ml", env)
        mapper = compiler.build_exporter(build)
        compiler.run("proofs/base.ml", [*compile_command(pp, holdir, build), "-ppx",
                                        shlex.quote(str(mapper)), build / "proof_base.ml"],
                     cwd=root, env=env)
        link_server(build, holdir, env)
        for name in (*BASE_FILES, "serve.native"):
            shutil.copy2(build / name, out / name)


def compile_command(pp: str, holdir: Path, build: Path) -> list:
    # Same flags as compiler.build_batch.
    return ["ocamlopt.opt", "-linscan", "-w", "-a", "-pp", pp, "-I", holdir, "-I", "+unix",
            "-I", build, "-c"]


def proof_source(target: str) -> str:
    """Mirrors run.proof_source."""
    path = Path(target)
    if path.parts[0] in ("proofs", "tutorial"):
        return str(path.with_suffix(".ml"))
    return str(Path("proofs") / path.with_suffix(".ml").name)


def compile_plugin(args: argparse.Namespace, root: Path, env: dict[str, str]) -> None:
    holdir = Path(env["HOLDIR"])
    pp = subprocess.check_output([holdir / "hol.sh", "-pp"], text=True, env=env).strip()
    out = Path(args.out).resolve()
    source = proof_source(args.target)
    with tempfile.TemporaryDirectory(prefix="hol-plugin-") as scratch:
        build = Path(scratch)
        for name in ("proof_base.cmi", "proof_base.cmx"):
            shutil.copyfile(Path(args.base) / name, build / name)
        base = (Path(args.base) / "proof_base.ml").read_bytes()
        plugin_ml = build / "proof.ml"
        inlined = inline(args.target, root, Path(args.arch) / source, plugin_ml, env)
        suffix = compiler.split_prefix(inlined, base, pp)
        if suffix is None:
            native = out / "proof.native"
            compiler.run(args.target, ["../tools/build-proof.sh", source, holdir / "hol.sh",
                                       os.path.relpath(native, root / args.arch)],
                         cwd=root / args.arch, env=dict(env, TMPDIR=scratch))
            return
        # write_proof runs tools/build-proof.sh --footer relative to the tree.
        cwd = os.getcwd()
        os.chdir(root)
        try:
            compiler.write_proof(plugin_ml, suffix, args.arch, source)
        finally:
            os.chdir(cwd)
        compiler.run(args.target, [*compile_command(pp, holdir, build), plugin_ml], env=env)
        compiler.run(args.target, ["ocamlopt", "-shared", "-I", holdir, "-I", build,
                                   build / "proof.cmx", "-o", out / "proof.cmxs"], env=env)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--env", type=Path, required=True, help="OCaml environment (env.json)")
    parser.add_argument("--inputs", type=Path, required=True, help="manifest of declared inputs")
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("object", "base", "plugin"):
        cmd = sub.add_parser(name)
        cmd.add_argument("--arch", required=True, choices=("arm", "x86"))
        cmd.add_argument("--out", required=True)
        if name != "base":
            cmd.add_argument("--target", required=True)
        if name == "plugin":
            cmd.add_argument("--base", required=True)
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    env = ocaml_env(args.env)
    execroot = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="s2n-tree-") as scratch:
        root = Path(scratch)
        tree.populate(root, args.inputs, execroot)
        try:
            {"object": assemble, "base": compile_base, "plugin": compile_plugin}[args.command](args, root, env)
        except compiler.BuildError as error:
            logging.error("%s", error)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
