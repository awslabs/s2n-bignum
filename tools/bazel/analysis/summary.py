"""Summarize history.json overall and for PRs that add a proof without editing the base."""
from __future__ import annotations
import argparse, json, statistics, subprocess, sys
from pathlib import Path
A = ("arm", "x86"); KS = ("full", "pr540", "bazel", "cutoff", "splitsig")

def table(rows: list[dict], title: str) -> None:
    full_cpu = sum(r[x]["full"]["cpu"] for r in rows for x in A)
    print(f"\n{title} ({len(rows)} commits)")
    print(f"{'scheme':9} {'proofs/commit':>13} {'CPU vs full':>11} {'no proofs':>9} {'an arch full':>12} {'crit<30m':>8} {'crit p25/p50/p75 (min)':>23}")
    for k in KS:
        runs = statistics.median(sum(r[x][k]["n"] for x in A) for r in rows)
        cpu = sum(r[x][k]["cpu"] for r in rows for x in A)
        zero = sum(all(r[x][k]["n"] == 0 for x in A) for r in rows)
        onefull = sum(any(r[x][k]["n"] == r[x]["full"]["n"] for x in A) for r in rows)
        crit = sorted(max(r[x][k]["crit"] for x in A) / 60 for r in rows)
        q = statistics.quantiles(crit, n=4)
        print(f"{k:9} {runs:13.0f} {100 * cpu / full_cpu:10.0f}% {zero:9} {onefull:12} {sum(c < 30 for c in crit):8} {q[0]:9.0f}/{q[1]:4.0f}/{q[2]:4.0f}")

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--json", type=Path, required=True)
    a = p.parse_args()
    root = a.repo.resolve()
    sys.path.insert(0, str(root / "tools/bazel"))  # deps.py
    import deps
    rows = json.loads(a.json.read_text())
    table(rows, "All first-parent commits")
    base = {x: deps.base_closure(root, x) for x in A}
    sel = []
    for r in rows:
        out = [l for l in subprocess.check_output(["git", "-C", root, "diff", "--name-status", f"{r['sha']}^", r["sha"]], text=True).splitlines() if l]
        adds = any(l.startswith("A") and "/proofs/" in l and l.endswith(".ml") for l in out)
        if adds and not any(l.split("\t")[-1] in base[x] for l in out for x in A):
            sel.append(r)
    table(sel, "Commits that add a proof and leave the base alone")

main()
