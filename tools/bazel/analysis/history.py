"""Replay first-parent history: which proofs each commit makes CI rerun under
(a) today's full run, (b) #540's selection rules, (c) Bazel's input-based
caching. Uses the current checkout's closures for every commit."""
from __future__ import annotations
import argparse, json, statistics, subprocess, sys
from pathlib import Path

ARCHES = ("arm", "x86")
TOOL_INPUTS = {"tools/proof_batch/compiler.py", "tools/proof_batch/runner.py",
               "tools/proof_batch/export_opens.ml", "tools/proof_batch/worker.ml",
               "tools/build-proof.sh", "tools/collect-specs.sh"}
KNOWN_NO_PROOF = ("doc/", "tests/", "benchmarks/", "riscv/", "x86_att/")

import re
ENTRY = re.compile(r'^\("([A-Za-z0-9_]+)",', re.M)


def entries(text: str) -> dict[str, str]:
    """Signature table entries by routine name."""
    starts = [(m.start(), m.group(1)) for m in ENTRY.finditer(text)]
    return {name: text[a:(starts[i + 1][0] if i + 1 < len(starts) else len(text))]
            for i, (a, name) in enumerate(starts)}


def show(root, rev: str, path: str) -> str:
    r = subprocess.run(["git", "-C", root, "show", f"{rev}:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--since", required=True)
    p.add_argument("--timing", type=Path, nargs=2, required=True, help="arm and x86 timing.json")
    p.add_argument("--json", type=Path, required=True)
    a = p.parse_args()
    root = a.repo.resolve()
    sys.path.insert(0, str(root / "tools/bazel"))  # deps.py
    import deps
    info = {}
    for arch, tfile in zip(ARCHES, a.timing):
        targets = deps.batch_targets(root, arch)
        times = {t["target"]: t["elapsed"] for t in json.loads(tfile.read_text())["targets"] if t.get("elapsed")}
        med = statistics.median(times.values())
        closures = deps.proof_closures(root, arch, targets)
        info[arch] = dict(targets=targets, time={t: times.get(t, med) for t in targets},
                          closures=closures, base=deps.base_closure(root, arch))
    commits = subprocess.check_output(["git", "-C", root, "log", "--first-parent", "--format=%h %s",
                                       f"--since={a.since}", "main"], text=True).splitlines()
    rows = []
    for line in commits:
        sha, subject = line.split(" ", 1)
        files = subprocess.check_output(["git", "-C", root, "diff", "--name-only", f"{sha}^", sha], text=True).split()
        row = {"sha": sha, "subject": subject[:70], "files": len(files)}
        for arch in ARCHES:
            I = info[arch]
            full = set(I["targets"])
            obj_src = {}
            for t, c in I["closures"].items():
                for q in c:
                    if q.endswith(deps.OBJECT_SUFFIXES):
                        obj_src.setdefault(str(Path(q).with_suffix(".S")), set()).add(t)
            bz, pr, cut, split = set(), set(), set(), set()
            sig = f"{arch}/proofs/subroutine_signatures.ml"
            sources = I.setdefault("sources", {t: (root / deps.target_inputs(arch, t)[0]).read_text(errors="replace")
                                                if (root / deps.target_inputs(arch, t)[0]).is_file() else ""
                                                for t in I["targets"]})
            for f in files:
                users = {t for t, c in I["closures"].items() if f in c} | obj_src.get(f, set())
                in_arch_code = f.startswith((f"{arch}/", "common/"))
                # Bazel: exact action inputs, no early cutoff counted.
                obj_input = f in (f"{arch}/Makefile", "tools/proof_batch/proofs.mk") \
                    or f.startswith("include/_internal_s2n_bignum")
                # With early cutoff, objects that assemble to the same bytes
                # rerun no proof. Assumed for object-rule inputs other than .S.
                if f in I["base"] or f in TOOL_INPUTS:
                    cut |= full
                elif users:
                    cut |= users
                elif f.startswith((f"{arch}/", "common/")) and f.endswith(".ml") and not obj_input:
                    cut |= full
                # Hypothetical: one signature file per routine. A proof then
                # depends only on the entries it looks up by name.
                if f == sig:
                    old, new = entries(show(root, f"{sha}^", f)), entries(show(root, sha, f))
                    changed = {n for n in old.keys() | new.keys() if old.get(n) != new.get(n)}
                    split |= {t for t in users if any(f'"{n}"' in sources[t] for n in changed)}
                elif f in I["base"] or f in TOOL_INPUTS:
                    split |= full
                elif users:
                    split |= users
                elif f.startswith((f"{arch}/", "common/")) and f.endswith(".ml") and not obj_input:
                    split |= full
                if f in I["base"] or f in TOOL_INPUTS or obj_input:
                    bz |= full
                elif users:
                    bz |= users
                elif in_arch_code and f.endswith(".ml"):
                    bz |= full  # no longer exists: be conservative
                # #540 rules (approximate).
                top = f.split("/", 1)[0]
                if f in I["base"] or f == f"{arch}/proofs/specifications.txt" \
                        or (f.startswith(f"{arch}/") and f.count("/") == 1) \
                        or top in ("include", "tools", ".github", "codebuild"):
                    pr |= full
                elif users:
                    pr |= users
                elif in_arch_code and f.endswith(".ml"):
                    pr |= full
                elif top in ARCHES or top == "common" or f.startswith(KNOWN_NO_PROOF) or "/" not in f:
                    pass
                else:
                    pr |= full
            T = I["time"]
            row[arch] = {k: {"n": len(s), "cpu": sum(T[t] for t in s), "crit": max((T[t] for t in s), default=0)}
                         for k, s in (("full", full), ("pr540", pr), ("bazel", bz), ("cutoff", cut), ("splitsig", split))}
        rows.append(row)
    a.json.write_text(json.dumps(rows, indent=1))
    def tot(k, f):
        return sum(r[x][k][f] for r in rows for x in ARCHES)
    print(f"{len(rows)} commits since {a.since}")
    for k in ("full", "pr540", "bazel", "cutoff", "splitsig"):
        n = tot(k, "n"); cpu = tot(k, "cpu") / 3600
        zero = sum(1 for r in rows if all(r[x][k]["n"] == 0 for x in ARCHES))
        allr = sum(1 for r in rows if all(r[x][k]["n"] == r[x]["full"]["n"] for x in ARCHES))
        crit = statistics.median(max(r[x][k]["crit"] for x in ARCHES) for r in rows) / 60
        print(f"{k:6} proof runs {n:7}  CPU-h {cpu:7.1f}  commits: no proofs {zero:3}, everything {allr:3}  median critical path {crit:5.1f} min")

main()
