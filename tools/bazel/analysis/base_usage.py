"""For each file in an architecture's base closure: the names it defines at
top level, which other base files use them, and how many proof sources do."""
from __future__ import annotations
import argparse, re, sys
from pathlib import Path

DEF = re.compile(r"^let\s+(?:rec\s+)?([A-Za-z_][A-Za-z0-9_']*)", re.M)

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--arch", required=True)
    a = p.parse_args()
    sys.path.insert(0, str(a.repo / "tools/bazel"))
    import deps
    root = a.repo
    base = sorted(f for f in deps.base_closure(root, a.arch) if f.endswith(".ml") and (root / f).is_file())
    targets = deps.batch_targets(root, a.arch)
    closures = deps.proof_closures(root, a.arch, targets)
    proofs = {t: (root / deps.target_inputs(a.arch, t)[0]).read_text(errors="replace") for t in targets}
    texts = {f: (root / f).read_text(errors="replace") for f in base}
    print(f"{'base file':42} {'names':>5} {'used by base files':>18} {'proofs using':>12}")
    for f in base:
        names = {n for n in DEF.findall(texts[f]) if len(n) > 3}
        if not names:
            continue
        pat = re.compile(r"\b(" + "|".join(map(re.escape, sorted(names))) + r")\b")
        users = [g for g in base if g != f and pat.search(texts[g])]
        n_proofs = sum(1 for t in targets if pat.search(proofs[t]))
        print(f"{f:42} {len(names):5} {len(users):18} {n_proofs:12}  {' '.join(Path(u).name for u in users[:4])}")
    print(f"{len(targets)} targets")

main()
