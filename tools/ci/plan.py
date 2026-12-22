#!/usr/bin/env python3
"""Decide which CI jobs and HOL Light proofs a change needs, and shard the proofs.

The CI `plan` job runs this on the tested merge commit. For a pull request
the change is the diff against the merge's first parent, the base branch tip.
Every other event, a `full-proofs` label, or a change that the rules below
cannot place runs everything.

Proofs: an architecture runs all of its proofs when the change touches a
file every proof depends on (the closure of `<arch>/proofs/base.ml`, the
Makefile, headers, tools, workflows). Otherwise it runs each proof whose
input closure (tools/ci/deps.py) contains a changed file.

The selected proofs of an architecture are split into a fast shard, proofs
whose last main-branch timing is under --fast-seconds, and a slow shard, so
that most results arrive long before the slowest proof finishes. Each shard
lists its proofs slowest first. Proofs without a timing count as slow.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import functools
import json
import logging
import math
import re
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import deps  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
PROOF_ARCHES = ("arm", "x86")
FULL_PROOFS_LABEL = "full-proofs"
NO_FAIL_FAST_LABEL = "proofs-no-fail-fast"

# Families of jobs. Each list holds the values of the job's matrix, or
# [True] for a job without one.
FAMILIES = ("tests", "awslc", "macho", "sematest", "cross_sematest", "sde",
            "riscv", "tutorial", "tutorial_macos", "sail_generation", "sail_proofs")

# Files that no job reads.
DOC_NAMES = {"LICENSE", "NOTICE", "CODE_OF_CONDUCT.md", "CONTRIBUTING.md",
             "README.md", "SOUNDNESS.md", ".gitignore"}
DOC_PREFIXES = ("doc/", "codebuild/")
# Top-level directories whose files the rules below place. A changed file
# anywhere else runs everything.
KNOWN_TOPS = {"tools", "arm", "x86", "x86_att", "riscv", "common", "tests", "benchmarks"}
KNOWN_FILES = {"non_ct_functions.txt"}


def is_documentation(path: str) -> bool:
    # tools/sail tests check the links in its Markdown.
    if path.startswith("tools/sail/"):
        return False
    return path in DOC_NAMES or path.startswith(DOC_PREFIXES) or (path.endswith(".md") and "/" in path)


def is_global(path: str) -> bool:
    """A file every job may read, or one the rules cannot place."""
    top, _, rest = path.partition("/")
    if is_documentation(path):
        return False
    if top in (".github", "include") or (top == "tools" and not rest.startswith("sail/")):
        return True
    return top not in KNOWN_TOPS and path not in KNOWN_FILES


@dataclass
class Plan:
    reason: str = ""
    full: bool = False
    families: dict[str, set] = field(default_factory=lambda: {name: set() for name in FAMILIES})
    # Why each family or architecture's proofs run, for the job summary.
    why: dict[str, list[str]] = field(default_factory=dict)
    proofs: dict[str, list[str]] = field(default_factory=dict)
    full_proofs: dict[str, bool] = field(default_factory=dict)

    def add(self, family: str, values: list, cause: str) -> None:
        self.families[family].update(values)
        self.why.setdefault(family, []).append(cause)


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def changed_files(head: str) -> list[str] | None:
    """Files the tested merge changes against its base, or None when HEAD is
    not a merge, e.g. a push to main."""
    parents = git("show", "-s", "--format=%P", head).split()
    if len(parents) != 2:
        return None
    # Without rename detection a moved file shows both its old and new paths.
    output = git("diff", "--name-only", "--no-renames", "-z", parents[0], head)
    return sorted(path for path in output.split("\0") if path)


@dataclass
class Inputs:
    """Repository files read by the jobs whose inputs can be traced."""
    simulator: dict[str, frozenset[str]]
    tutorial: dict[str, frozenset[str]]
    sail_proofs: frozenset[str]


@functools.lru_cache(maxsize=None)
def traced_inputs(root: Path) -> Inputs:
    closure = deps.Closure(root)
    simulator, tutorial = {}, {}
    for arch in ("arm", "x86", "riscv"):
        files = set(closure.of(f"{arch}/proofs/simulator.ml"))
        files |= {str(p.relative_to(root)) for p in (root / arch / "proofs").glob("simulator*")}
        files.add(f"{arch}/Makefile")
        simulator[arch] = frozenset(files)
        files = {f"{arch}/Makefile"}
        for source in (root / arch / "tutorial").glob("*"):
            files |= closure.of(str(source.relative_to(root)))
        tutorial[arch] = frozenset(files)
    sail = set()
    for source in (root / "tools" / "sail" / "proofs").rglob("*.ml"):
        sail |= closure.of(str(source.relative_to(root)))
    return Inputs(simulator, tutorial, frozenset(sail))


def classify(path: str, plan: Plan, inputs: Inputs) -> None:
    """Add the job families that a changed file affects. Proofs are
    selected separately."""
    top, _, rest = path.partition("/")
    if is_documentation(path):
        return
    if is_global(path):
        add_everything(plan, path)
        return
    if top == "tools":  # tools/sail/
        plan.add("sail_generation", [True], path)
    if top == "tools" or path in inputs.sail_proofs:
        plan.add("sail_proofs", [True], path)
    # Assembly and other library files: their objects also feed the ARM
    # simulator's instruction classes and the x86 instruction list.
    library = top in ("arm", "x86") and not rest.startswith(("proofs/", "tutorial/"))
    # The tests job assembles every object the proof batch reads, including
    # tutorial helpers that no tutorial job builds.
    if top in ("arm", "x86") and path.endswith(".S"):
        plan.add("tests", [top], path)
    for arch in ("arm", "x86"):
        if (library and top == arch) or path in inputs.simulator[arch]:
            plan.add("sematest", [arch], path)
            plan.add("cross_sematest", [arch], path)
            if arch == "x86":
                plan.add("sde", [True], path)
    if library:
        # The arm leg of cross_sematest also compares Mach-O and ELF imports
        # of objects of both architectures.
        plan.add("cross_sematest", ["arm"], path)
    for arch in ("arm", "x86", "riscv"):
        if path in inputs.tutorial[arch] or path.startswith(f"{arch}/tutorial/"):
            plan.add("tutorial", [arch], path)
            if arch == "arm":
                plan.add("tutorial_macos", [True], path)
    if top == "riscv":
        plan.add("tutorial", ["riscv"], path)
    if top == "riscv" or path in inputs.simulator["riscv"]:
        plan.add("riscv", [True], path)
    if library:
        for family in ("tests", "awslc", "macho"):
            plan.add(family, [top], path)
    elif top == "x86_att":
        for family in ("tests", "awslc", "macho"):
            plan.add(family, ["x86"], path)
    elif top in ("tests", "benchmarks") or path == "non_ct_functions.txt":
        plan.add("tests", ["arm", "x86"], path)


def add_everything(plan: Plan, cause: str) -> None:
    for family, values in ALL_VALUES.items():
        plan.add(family, values, cause)


ALL_VALUES: dict[str, list] = {
    "tests": ["arm", "x86"], "awslc": ["arm", "x86"], "macho": ["arm", "x86"],
    "sematest": ["arm", "x86"], "cross_sematest": ["arm", "x86"], "sde": [True],
    "riscv": [True], "tutorial": ["arm", "x86", "riscv"], "tutorial_macos": [True],
    "sail_generation": [True], "sail_proofs": [True],
}


@functools.lru_cache(maxsize=None)
def proof_globals(arch: str) -> frozenset[str]:
    """Files every proof of `arch` depends on, besides is_global paths."""
    return deps.base_closure(ROOT, arch) | {f"{arch}/proofs/specifications.txt"}


def is_proof_global(path: str, arch: str) -> bool:
    """Make runs in <arch>/ and assembles with it as the current directory,
    so any file directly in it (the Makefile, a GNUmakefile, a header that
    shadows include/) and any header-like file below it can change every
    object or the target list."""
    if is_global(path) or path in proof_globals(arch):
        return True
    top, _, rest = path.partition("/")
    if top != arch or rest.endswith(".md"):
        return False
    return "/" not in rest or rest.endswith((".h", ".inc", ".i", ".mk"))


@functools.lru_cache(maxsize=None)
def proof_closures(arch: str) -> tuple[list[str], dict[str, frozenset[str]]]:
    targets = deps.batch_targets(ROOT, arch)
    return targets, deps.proof_closures(ROOT, arch, targets)


def select_proofs(arch: str, changed: list[str] | None,
                  inventory_changed: dict[str, bool] | None = None) -> tuple[list[str], bool, str]:
    """(targets, whether that is every target, why). Only a full run checks
    the theorem inventory, so a change to the set of specification theorems
    runs every proof."""
    targets, closures = proof_closures(arch)
    if changed is None:
        return list(targets), True, "full run"
    for path in changed:
        if is_proof_global(path, arch):
            return list(targets), True, f"{path} is an input of every {arch} proof"
    if inventory_changed is not None and inventory_changed.get(arch):
        return list(targets), True, f"the {arch} specification theorems changed"
    touched = set(changed) | {deps.UNKNOWN}
    selected = [t for t in targets if closures[t] & touched]
    return selected, len(selected) == len(targets), "files in the proofs' input closures changed"


def load_timings(paths: list[Path]) -> dict[str, dict[str, float]]:
    """{arch: {target: seconds}} from timing JSON files of earlier runs."""
    result: dict[str, dict[str, float]] = {}
    for path in paths:
        try:
            data = json.loads(path.read_text())
        except (OSError, ValueError) as error:
            logging.warning("ignoring timing file %s: %s", path, error)
            continue
        rows = result.setdefault(data["arch"], {})
        for row in data["targets"]:
            if row.get("status") == "ok":
                rows[row["target"]] = float(row["elapsed"])
    return result


def shard(arch: str, targets: list[str], seconds: dict[str, float],
          fast_seconds: float) -> list[dict]:
    """Matrix entries for one architecture's proofs, slowest first."""
    cost = {t: seconds.get(t, math.inf) for t in targets}
    ordered = sorted(targets, key=lambda t: (-cost[t], t))
    fast = [t for t in ordered if cost[t] < fast_seconds]
    slow = [t for t in ordered if cost[t] >= fast_seconds]
    tiers = [("fast", fast), ("slow", slow)] if fast and slow else [("all", ordered)]
    return [{"arch": arch, "shard": name, "count": len(proofs),
             "proofs": " ".join(t.removesuffix(".correct") for t in proofs)}
            for name, proofs in tiers if proofs]


def recent_timings(api, report, arch: str) -> dict | None:
    """A recent complete timing from any run of the timing workflows, for
    when the base tree has none yet, e.g. while its baseline runs. Shards
    only use timings to order and split proofs, so any recent tree serves."""
    runs = []
    for workflow in report.TIMING_WORKFLOWS:
        page = api.gh("api", f"repos/{api.repo}/actions/workflows/{Path(workflow).name}"
                             "/runs?status=success&per_page=10")
        runs += json.loads(page)["workflow_runs"]
    runs.sort(key=lambda run: run["created_at"], reverse=True)
    prefix = f"proof-timing-{arch}-"
    for run in runs:
        for artifact in api.list(f"runs/{run['id']}/artifacts", "artifacts"):
            if artifact["name"].startswith(prefix) and not artifact["expired"]:
                found, _ = api.timings(arch, artifact["name"].removeprefix(prefix), run["id"])
                complete = [data for data in found if report.complete(data)]
                if complete:
                    return complete[0]
    return None


def fetch_base_timings(directory: Path) -> list[Path]:
    """Download the timings of HEAD's first parent: the base of a tested
    merge, or the previous commit on main. Falls back to main's newest
    recorded timings. Uses the timing report's artifact lookup."""
    sys.path.insert(0, str(ROOT / "tools" / "proof_timing"))
    paths = []
    try:
        import report
        tree = git("rev-parse", "HEAD^1^{tree}")
        api = report.Actions(os.environ["GITHUB_REPOSITORY"])
        for arch in PROOF_ARCHES:
            found, problems = api.timings(arch, tree)
            data = ([d for d in found if report.complete(d)] or found or [None])[0]
            if data is None:
                logging.warning("no %s timings for base tree %s: %s", arch, tree, problems)
                data = recent_timings(api, report, arch)
            if data is not None:
                path = directory / f"{arch}.json"
                path.write_text(json.dumps(data))
                paths.append(path)
    except Exception as error:  # Sharding still works without timings.
        logging.warning("base timings unavailable: %s", error)
    return paths


def pr_labels() -> set[str]:
    """Current labels, so a rerun sees labels added since the push."""
    try:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    except (KeyError, OSError, ValueError):
        return set()
    pr = event.get("pull_request") or {}
    labels = {label["name"] for label in pr.get("labels", [])}
    if pr.get("number") and os.environ.get("GITHUB_REPOSITORY"):
        try:
            output = subprocess.check_output(
                ["gh", "pr", "view", str(pr["number"]), "--repo", os.environ["GITHUB_REPOSITORY"],
                 "--json", "labels", "--jq", ".labels[].name"], text=True)
            labels = set(output.split())
        except (OSError, subprocess.CalledProcessError) as error:
            logging.warning("using the event's labels: %s", error)
    return labels


SPEC_THEOREM = re.compile(r"let ([A-Z_0-9]*_SUBROUTINE_(?:CORRECT|SAFE))")


def spec_theorems(rev: str, arch: str) -> list[str]:
    """The theorem names tools/collect-specs.sh finds at a revision."""
    output = subprocess.run(["git", "grep", "-h", "-E", "let [A-Z_0-9]*_SUBROUTINE_(CORRECT|SAFE)",
                             rev, "--", f"{arch}/*/*.ml"],
                            cwd=ROOT, text=True, capture_output=True)
    if output.returncode not in (0, 1):
        raise RuntimeError(output.stderr)
    return sorted(m.group(1) for m in SPEC_THEOREM.finditer(output.stdout))


def inventory_changes(head: str, arches: list[str]) -> dict[str, bool]:
    base = git("rev-parse", f"{head}^1")
    return {arch: spec_theorems(base, arch) != spec_theorems(head, arch) for arch in arches}


def make_plan(changed: list[str] | None, labels: set[str], arches: list[str],
              inventory_changed: dict[str, bool] | None = None) -> Plan:
    plan = Plan()
    if changed is None or FULL_PROOFS_LABEL in labels:
        plan.full = True
        plan.reason = "full run" if changed is None else f"label {FULL_PROOFS_LABEL}"
        add_everything(plan, plan.reason)
        changed = None
    else:
        plan.reason = f"{len(changed)} changed files"
        inputs = traced_inputs(ROOT)
        for path in changed:
            classify(path, plan, inputs)
    for arch in arches:
        targets, full, why = select_proofs(arch, changed, inventory_changed)
        plan.proofs[arch] = targets
        plan.full_proofs[arch] = full
        plan.why[f"proofs-{arch}"] = [f"{len(targets)} targets: {why}"]
    return plan


def outputs(plan: Plan, timings: dict[str, dict[str, float]], fast_seconds: float,
            fail_fast: bool) -> dict[str, str]:
    result = {}
    for family in FAMILIES:
        values = plan.families[family]
        if ALL_VALUES[family] == [True]:
            result[family] = json.dumps(values == {True})
        else:
            order = ALL_VALUES[family]
            result[family] = json.dumps([v for v in order if v in values])
    shards = []
    for arch, targets in plan.proofs.items():
        shards += shard(arch, targets, timings.get(arch, {}), fast_seconds)
    result["proof_shards"] = json.dumps(shards)
    result["proof_arches"] = json.dumps([a for a, t in plan.proofs.items() if t])
    result["proof_full"] = json.dumps(plan.full_proofs)
    result["fail_fast"] = json.dumps(fail_fast)
    return result


def summary(plan: Plan, result: dict[str, str]) -> str:
    lines = [f"## CI plan ({plan.reason})", "", "| Jobs | Runs | Because of |", "|---|---|---|"]
    for name in [*FAMILIES, *(f"proofs-{a}" for a in plan.proofs)]:
        if name.startswith("proofs-"):
            runs = str(len(plan.proofs[name.removeprefix("proofs-")]))
        else:
            runs = result[name] if result[name] not in ("[]", "false") else "skipped"
        causes = plan.why.get(name, [])
        shown = ", ".join(f"`{c}`" for c in causes[:3]) + (f" (+{len(causes) - 3})" if len(causes) > 3 else "")
        lines.append(f"| {name} | {runs} | {shown} |")
    lines += ["", "| Proof shard | Proofs |", "|---|---|"]
    for entry in json.loads(result["proof_shards"]):
        lines.append(f"| {entry['arch']} {entry['shard']} | {entry['count']} |")
    return "\n".join(lines) + "\n"


def main() -> int:
    logging.basicConfig(level=logging.INFO, format="%(levelname)s: %(message)s")
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--head", default="HEAD", help="tested commit (default HEAD)")
    parser.add_argument("--all", action="store_true", help="run everything")
    parser.add_argument("--files", nargs="*", default=None,
                        help="treat these paths as the change instead of diffing HEAD, e.g. to try rules locally")
    parser.add_argument("--arches", default=",".join(PROOF_ARCHES),
                        help="comma-separated proof architectures to plan (default arm,x86)")
    parser.add_argument("--timings", type=Path, nargs="*", default=None,
                        help="timing JSON files for sharding (default: download the base tree's)")
    parser.add_argument("--fast-seconds", type=float, default=600.0,
                        help="proofs faster than this go to the fast shard (default 600)")
    parser.add_argument("--fail-fast", choices=("auto", "true", "false"), default="auto",
                        help="stop a shard at its first failed proof (auto: on for pull requests)")
    args = parser.parse_args()

    arches = [a for a in args.arches.split(",") if a]
    if any(a not in PROOF_ARCHES for a in arches):
        parser.error(f"--arches must be a subset of {','.join(PROOF_ARCHES)}")
    labels = pr_labels()
    is_pr = os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
    if args.files is not None:
        changed = None if args.all else sorted(args.files)
    else:
        changed = None if args.all or not is_pr else changed_files(args.head)
    inventory = inventory_changes(args.head, arches) if changed is not None and args.files is None else None
    plan = make_plan(changed, labels, arches, inventory)

    if args.timings is None:
        directory = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "base-timings"
        directory.mkdir(parents=True, exist_ok=True)
        timing_files = fetch_base_timings(directory) if os.environ.get("GITHUB_REPOSITORY") else []
    else:
        timing_files = args.timings
    fail_fast = (is_pr and NO_FAIL_FAST_LABEL not in labels) if args.fail_fast == "auto" \
        else args.fail_fast == "true"
    result = outputs(plan, load_timings(timing_files), args.fast_seconds, fail_fast)

    text = summary(plan, result)
    logging.info("\n%s", text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
            stream.write(text)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            for key, value in result.items():
                stream.write(f"{key}={value}\n")
    else:
        json.dump(result, sys.stdout, indent=2)
        sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
