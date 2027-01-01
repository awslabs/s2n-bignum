#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

"""Keep s2n-bignum's ML-KEM / ML-DSA assembly in step with mlkem-native and
mldsa-native.

The manifest tools/mlx-native-sync.json pins one commit of each source repo
and maps every s2n-bignum ML-KEM / ML-DSA function to the proof-side assembly
and HOL Light proof it was ported from, recording the commit it was last
synced from.  All comparisons and ports read sources at pinned commits only,
so results depend only on the manifest and the local toolchain.

Subcommands (run from anywhere; paths are relative to the repo root):

  fetch   Fetch the pinned commits into the source cache.
  check   Assemble every mapped function on both sides and compare the .text
          bytes exactly.  Also reports source functions with no mapping and
          s2n-bignum files with no manifest entry.  Exit status 1 on drift.
  bump    Move the pins (--to mlkem-native=SHA, or =latest to resolve the
          remote main branch, which is the only non-hermetic step).
  sync    Port every function whose synced commit differs from the pin:
            arm asm and all proofs: 3-way merge (base = source at the synced
              commit, ours = s2n-bignum file, theirs = source at the pin);
            x86 asm: the body is regenerated from an Intel-syntax disassembly
              of the pinned source object and spliced into the existing
              s2n-bignum file, keeping its header and Windows wrapper; the
              x86_att twin is regenerated with x86_att/attrofy.sed.
          Every candidate must assemble to the pinned source bytes before its
          proof runs.  Files are installed only while their proof runs and
          are restored if it fails, so each function is either fully ported
          and proved or left untouched.  Progress is kept in the state
          directory: an interrupted run is recovered and resumed by running
          sync again.  Functions that need a human (merge conflicts, changed
          C interfaces, Windows-wrapper changes, failing proofs) are listed
          at the end with the paths of the candidates and logs.
  init    Build manifest entries for the current tree by matching object
          bytes (used once, and after adding functions by hand).

Header declarations, tests and benchmarks are not changed by this script;
interface changes are detected and reported instead.
See tools/mlx-native-sync.md for finishing what sync reports as needing a
human, adding new functions, and the checks a finished port must pass.
"""

from __future__ import annotations

import argparse
import dataclasses
import difflib
import hashlib
import json
import logging
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LOG = logging.getLogger("mlx-native-sync")
ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "tools" / "mlx-native-sync.json"
ENDBR64 = bytes.fromhex("f30f1efa")

ARCH_DIRS = {"x86": "x86_64", "arm": "aarch64"}
FAMILIES = {"mlkem-native": "mlkem", "mldsa-native": "mldsa"}


class SyncError(Exception):
    """A per-function failure that needs a human: a short reason and,
    optionally, a file worth keeping (e.g. a merge with conflict markers)."""

    def __init__(self, reason: str, payload: bytes | None = None) -> None:
        super().__init__(reason)
        self.payload = payload


@dataclasses.dataclass
class Entry:
    arch: str
    name: str
    repo: str
    asm: str
    proof: str
    synced: str
    as_flags: list[str] = dataclasses.field(default_factory=list)

    @property
    def key(self) -> str:
        return f"{self.arch}/{self.name}"


@dataclasses.dataclass
class Manifest:
    path: Path
    sources: dict[str, dict[str, str]]
    exclude: list[str]
    s2n_only: list[str]
    entries: list[Entry]

    @classmethod
    def load(cls, path: Path) -> Manifest:
        data = json.loads(path.read_text())
        return cls(
            path=path,
            sources=data["sources"],
            exclude=data.get("exclude", []),
            s2n_only=data.get("s2n_only", []),
            entries=[Entry(**e) for e in data.get("functions", [])],
        )

    def save(self) -> None:
        path = self.path
        data = {
            "sources": self.sources,
            "exclude": self.exclude,
            "s2n_only": sorted(self.s2n_only),
            "functions": [dataclasses.asdict(e) for e in sorted(self.entries, key=lambda e: e.key)],
        }
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, indent=2) + "\n")
        tmp.replace(path)

    def pin(self, repo: str) -> str:
        return self.sources[repo]["commit"]


def run(cmd: list[str], *, cwd: Path | None = None, stdin: bytes | None = None,
        check: bool = True) -> subprocess.CompletedProcess:
    res = subprocess.run(cmd, cwd=cwd, input=stdin, capture_output=True)
    if check and res.returncode != 0:
        raise SyncError(f"command failed ({res.returncode}): {' '.join(cmd)}\n"
                        f"{res.stderr.decode(errors='replace')[-2000:]}")
    return res


# ---------------------------------------------------------------------------
# Pinned sources
# ---------------------------------------------------------------------------

class Sources:
    """Read files of mlkem-native / mldsa-native at exact commits from a
    local git cache, without checking anything out."""

    def __init__(self, manifest: Manifest, cache: Path, overrides: dict[str, Path]) -> None:
        self.manifest = manifest
        self.cache = cache
        self.overrides = overrides

    def gitdir(self, repo: str) -> Path:
        if repo in self.overrides:
            return self.overrides[repo]
        return self.cache / repo

    def fetch(self, repo: str, commit: str) -> None:
        d = self.gitdir(repo)
        if self.has(repo, commit):
            return
        if repo in self.overrides:
            raise SyncError(f"{repo}: commit {commit} not in override clone {d}")
        if not (d / "HEAD").exists() and not (d / ".git").exists():
            d.mkdir(parents=True, exist_ok=True)
            run(["git", "init", "-q", "--bare", str(d)])
            run(["git", "-C", str(d), "remote", "add", "origin", self.manifest.sources[repo]["url"]])
        LOG.info("fetching %s %s", repo, commit)
        run(["git", "-C", str(d), "fetch", "-q", "--depth=1", "origin", commit])
        if not self.has(repo, commit):
            raise SyncError(f"{repo}: fetched but commit {commit} is still missing")

    def has(self, repo: str, commit: str) -> bool:
        d = self.gitdir(repo)
        if not d.exists():
            return False
        res = run(["git", "-C", str(d), "rev-parse", "--verify", "-q", f"{commit}^{{commit}}"], check=False)
        return res.returncode == 0 and res.stdout.decode().strip() == commit

    def show(self, repo: str, commit: str, path: str) -> bytes:
        return run(["git", "-C", str(self.gitdir(repo)), "show", f"{commit}:{path}"]).stdout

    def exists(self, repo: str, commit: str, path: str) -> bool:
        res = run(["git", "-C", str(self.gitdir(repo)), "cat-file", "-e", f"{commit}:{path}"], check=False)
        return res.returncode == 0

    def ls(self, repo: str, commit: str, prefix: str) -> list[str]:
        out = run(["git", "-C", str(self.gitdir(repo)), "ls-tree", "-r", "--name-only", commit, prefix]).stdout
        return out.decode().split()

    def follow(self, repo: str, old: str, new: str, path: str) -> str:
        """Path of `path` (at commit old) in commit new.  Follows git renames,
        then falls back to a file with the same normalised function name in
        the same kind of directory (directory and prefix renames often come
        with content changes, which defeats git's similarity detection)."""
        if self.exists(repo, new, path):
            return path
        out = run(["git", "-C", str(self.gitdir(repo)), "-c", "diff.renameLimit=0", "diff",
                   "--name-status", "-M30%", old, new]).stdout.decode()
        for line in out.splitlines():
            parts = line.split("\t")
            if parts[0].startswith("R") and parts[1] == path:
                return parts[2]
        kind, k = path_kind(path), func_key(path)
        hits = [p for p in self.ls(repo, new, "proofs/hol_light/")
                if path_kind(p) == kind and func_key(p) == k]
        if len(hits) == 1:
            return hits[0]
        raise SyncError(f"{repo}: {path} not found in {new[:8]} ({len(hits)} candidates by name)")


ARCH_ALIASES = {"aarch64": "arm", "arm": "arm", "x86_64": "x86", "x86": "x86"}


def path_kind(path: str) -> tuple[str, str, str] | None:
    """(arch, subdirectory, extension) of a source proof-side file."""
    m = re.match(r"proofs/hol_light/([^/]+)/([^/]+)/[^/]+\.(S|ml)$", path)
    if not m or m.group(1) not in ARCH_ALIASES:
        return None
    return ARCH_ALIASES[m.group(1)], m.group(2), m.group(3)


def func_key(path: str) -> str:
    n = re.sub(r"\.(S|ml)$", "", Path(path).name)
    n = re.sub(r"_(avx2|aarch64)_asm$", "", n)
    n = re.sub(r"_asm$", "", n)
    n = re.sub(r"^(mlkem|mldsa|mlk|mld)_", "", n)
    n = re.sub(r"^poly(vecl?|vec)?_", "", n)
    return n


# ---------------------------------------------------------------------------
# Assembling
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class Toolchain:
    cc: str
    x86_as: str
    arm_as: str
    x86_objcopy: str
    arm_objcopy: str
    x86_objdump: str
    arm_objdump: str

    def assembler(self, arch: str) -> str:
        return self.x86_as if arch == "x86" else self.arm_as

    def objcopy(self, arch: str) -> str:
        return self.x86_objcopy if arch == "x86" else self.arm_objcopy

    def text_of(self, arch: str, preprocessed: bytes, as_flags: list[str]) -> bytes:
        with tempfile.TemporaryDirectory() as td:
            obj, binf = Path(td) / "a.o", Path(td) / "a.bin"
            run([self.assembler(arch), *as_flags, "-o", str(obj), "-"], stdin=preprocessed)
            run([self.objcopy(arch), "-O", "binary", "--only-section=.text", str(obj), str(binf)])
            return binf.read_bytes()

    def s2n_text(self, arch: str, source: bytes, windows: bool = False) -> bytes:
        cmd = [self.cc, "-E", f"-I{ROOT / 'include'}", "-xassembler-with-cpp", "-"]
        if arch == "x86":
            cmd.insert(2, f"-DWINDOWS_ABI={int(windows)}")
        pre = run(cmd, stdin=source).stdout.replace(b";", b"\n")
        return self.text_of(arch, pre, [])

    def mlx_text(self, arch: str, source: bytes, as_flags: list[str]) -> bytes:
        pre = run([self.cc, "-E", "-xassembler-with-cpp", "-"], stdin=source).stdout.replace(b";", b"\n")
        return self.text_of(arch, pre, as_flags)

    def mlx_object(self, arch: str, source: bytes, as_flags: list[str], out: Path) -> None:
        pre = run([self.cc, "-E", "-xassembler-with-cpp", "-"], stdin=source).stdout.replace(b";", b"\n")
        run([self.assembler(arch), *as_flags, "-o", str(out), "-"], stdin=pre)


def strip_endbr(text: bytes) -> bytes:
    return text[4:] if text.startswith(ENDBR64) else text


def same_code(a: bytes, b: bytes) -> bool:
    return strip_endbr(a) == strip_endbr(b)


# ---------------------------------------------------------------------------
# x86: regenerate the body of an s2n-bignum file from a source object
# ---------------------------------------------------------------------------

BRANCH = re.compile(r"^(j[a-z]+|call|loop[a-z]*|jrcxz|jecxz)\s+([0-9a-f]+)\b")


def x86_body_from_object(tc: Toolchain, obj: Path, label_prefix: str) -> tuple[list[str], set[int]]:
    """Intel-syntax instruction lines of obj's .text (without the leading
    endbr64 and the final ret) and the set of xmm/ymm/zmm registers used."""
    out = run([tc.x86_objdump, "-d", "-M", "intel", "--no-show-raw-insn", "-j", ".text", str(obj)]).stdout.decode()
    insns: list[tuple[int, str]] = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\t(.*)$", line)
        if not m:
            continue
        text = re.sub(r"\s+<[^>]*>", "", m.group(2)).split("#")[0].strip()
        text = re.sub(r"\s+", " ", text)
        insns.append((int(m.group(1), 16), text))
    if not insns:
        raise SyncError("source object has no instructions")
    if insns[0][1] == "endbr64":
        insns = insns[1:]
    rets = [i for i, (_, t) in enumerate(insns) if t == "ret"]
    if rets != [len(insns) - 1]:
        raise SyncError("x86 source has more than one ret, or ret is not last; port by hand")
    insns = insns[:-1]
    targets = set()
    for _, t in insns:
        m = BRANCH.match(t)
        if m:
            targets.add(int(m.group(2), 16))
    labels = {a: f"L{label_prefix}_{a:x}" for a in sorted(targets)}
    lines: list[str] = []
    regs: set[int] = set()
    for addr, t in insns:
        if addr in labels:
            lines.append(f"{labels[addr]}:")
        m = BRANCH.match(t)
        if m:
            tgt = int(m.group(2), 16)
            if tgt not in labels:
                raise SyncError(f"branch to {tgt:x} outside the function body")
            t = f"{m.group(1)} {labels[tgt]}"
        regs |= {int(r) for r in re.findall(r"\b[xyz]mm(\d+)\b", t)}
        lines.append(f"        {t}")
    if max(a for a, _ in insns) + 1 in labels:
        raise SyncError("branch to the final ret; port by hand")
    return lines, regs


ARM_BRANCH = re.compile(r"^(b(?:\.\w+)?|bl|cbn?z|tbn?z)\s+(.*?)([0-9a-f]+)$")


def arm_body_from_object(tc: Toolchain, obj: Path, label_prefix: str) -> list[str]:
    """Instruction lines of obj's .text without the final ret."""
    out = run([tc.arm_objdump, "-d", "--no-show-raw-insn", "-j", ".text", str(obj)]).stdout.decode()
    insns: list[tuple[int, str]] = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\t(.*)$", line)
        if m:
            text = re.sub(r"\s+<[^>]*>", "", m.group(2)).strip()
            insns.append((int(m.group(1), 16), re.sub(r"\s+", " ", text, count=1)))
    rets = [i for i, (_, t) in enumerate(insns) if t == "ret"]
    if not insns or rets != [len(insns) - 1]:
        raise SyncError("arm source has more than one ret, or ret is not last; port by hand")
    insns = insns[:-1]
    if any(re.match(r"^(adrp?|ldr\s+\w+,\s*[0-9a-f]+$)", t) for _, t in insns):
        raise SyncError("arm source uses PC-relative data; port by hand")
    targets = {int(m.group(3), 16) for _, t in insns if (m := ARM_BRANCH.match(t))}
    labels = {a: f"L{label_prefix}_{a:x}" for a in sorted(targets)}
    if max(a for a, _ in insns) + 4 in labels:
        raise SyncError("branch to the final ret; port by hand")
    lines = []
    for addr, t in insns:
        if addr in labels:
            lines.append(f"{labels[addr]}:")
        m = ARM_BRANCH.match(t)
        if m:
            tgt = int(m.group(3), 16)
            if tgt not in labels:
                raise SyncError(f"branch to {tgt:x} outside the function body")
            t = f"{m.group(1)} {m.group(2)}{labels[tgt]}"
        lines.append(f"        {t}")
    return lines


def x86_splice(s2n_source: str, body: list[str], used_vregs: set[int]) -> str:
    """Replace the body of an s2n-bignum x86 file (between the Windows
    prologue and epilogue) with body."""
    lines = s2n_source.splitlines()
    try:
        sym = next(i for i, l in enumerate(lines) if l.startswith("S2N_BN_SYMBOL("))
        pro = next(i for i in range(sym, len(lines)) if lines[i].strip() == "#if WINDOWS_ABI")
        pro_end = next(i for i in range(pro, len(lines)) if lines[i].strip() == "#endif")
        cret = next(i for i in range(pro_end, len(lines)) if lines[i].strip() == "CFI_RET")
        epi = max(i for i in range(pro_end, cret) if lines[i].strip() == "#if WINDOWS_ABI")
    except (StopIteration, ValueError):
        raise SyncError("x86 file does not have the expected Windows prologue/epilogue layout")
    saved = {int(r) for r in re.findall(r"CFI_STACKSAVEU?\(xmm(\d+)", "\n".join(lines[pro:pro_end]))}
    missing = sorted(r for r in used_vregs if r >= 6 and r not in saved)
    if missing:
        raise SyncError(f"Windows wrapper does not save xmm{missing}; update the wrapper by hand")
    return "\n".join(lines[:pro_end + 1] + body + [""] + lines[epi:]) + "\n"


def arm_splice(s2n_source: str, body: list[str]) -> str:
    """Replace the body of an s2n-bignum arm file (between CFI_START plus the
    comment lines after it, and CFI_RET) with body."""
    lines = s2n_source.splitlines()
    try:
        start = next(i for i, l in enumerate(lines) if l.strip() == "CFI_START")
        cret = next(i for i in range(start, len(lines)) if lines[i].strip() == "CFI_RET")
    except StopIteration:
        raise SyncError("arm file does not have the expected CFI_START ... CFI_RET layout")
    keep = start + 1
    while keep < cret and (not lines[keep].strip() or lines[keep].lstrip().startswith("//")):
        keep += 1
    return "\n".join(lines[:keep] + body + [""] + lines[cret:]) + "\n"


def stack_adjusting(body: list[str]) -> bool:
    return any(re.search(r"\b(push|pop)\b|\brsp\b|\bsp\b", l) for l in body)


# ---------------------------------------------------------------------------
# 3-way merge, hashing, state
# ---------------------------------------------------------------------------

TOKEN = re.compile(r"\w+|[^\w\s]")


def learn_substitutions(base: str, ours: str) -> dict[str, str]:
    """Token substitutions applied consistently when ours was derived from
    base (renamed identifiers, `!` written as `forall`, label prefixes, ...).
    Only line pairs with the same number of tokens are used, and a token is
    kept only if every occurrence maps to the same replacement."""
    seen: dict[str, set[str]] = {}
    kept: dict[str, int] = {}
    a, b = base.splitlines(), ours.splitlines()
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal":
            for line in a[i1:i2]:
                for t in TOKEN.findall(line):
                    kept[t] = kept.get(t, 0) + 1
            continue
        if tag != "replace" or i2 - i1 != j2 - j1:
            continue
        for la, lb in zip(a[i1:i2], b[j1:j2]):
            ta, tb = TOKEN.findall(la), TOKEN.findall(lb)
            if len(ta) != len(tb):
                continue
            for x, y in zip(ta, tb):
                seen.setdefault(x, set()).add(y)
    # A token that also survives unchanged elsewhere is not a systematic rename,
    # and numbers are never substituted (a literal that replaced a symbolic
    # length or offset in ours would be stale in the new source).
    number = re.compile(r"^(0x[0-9a-fA-F]+|[0-9]+)$")
    return {x: next(iter(ys)) for x, ys in seen.items()
            if len(ys) == 1 and next(iter(ys)) != x and x not in kept
            and not number.match(x) and not number.match(next(iter(ys)))}


def substitute(text: str, subs: dict[str, str]) -> str:
    if not subs:
        return text
    out, pos = [], 0
    for m in TOKEN.finditer(text):
        out.append(text[pos:m.start()])
        rep = subs.get(m.group(0), m.group(0))
        if rep != m.group(0) and rep[-1:].isalnum() and text[m.end():m.end() + 1].isalnum():
            rep += " "
        out.append(rep)
        pos = m.end()
    out.append(text[pos:])
    return "".join(out)


def merge3(ours: bytes, base: bytes, theirs: bytes) -> bytes:
    """3-way merge carrying s2n-bignum's local changes onto the new source.
    Systematic token substitutions (learned from base -> ours) are applied
    to base and theirs first, so only genuine changes are merged."""
    subs = learn_substitutions(base.decode(), ours.decode())
    base = substitute(base.decode(), subs).encode()
    theirs = substitute(theirs.decode(), subs).encode()
    with tempfile.TemporaryDirectory() as td:
        o, b, t = (Path(td) / n for n in ("ours", "base", "theirs"))
        o.write_bytes(ours); b.write_bytes(base); t.write_bytes(theirs)
        res = run(["git", "merge-file", "-p", "-L", "s2n-bignum", "-L", "synced", "-L", "pinned",
                   str(o), str(b), str(t)], check=False)
        if res.returncode < 0 or res.returncode > 127:
            raise SyncError(f"git merge-file failed: {res.stderr.decode()}")
        if res.returncode != 0:
            raise SyncError(f"merge conflict ({res.returncode} hunks)", payload=res.stdout)
        return res.stdout


def digest(*parts: bytes) -> str:
    h = hashlib.sha256()
    for p in parts:
        h.update(hashlib.sha256(p).digest())
    return h.hexdigest()[:16]


class State:
    """Per-function progress, written atomically after every change."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self.lock = threading.Lock()
        self.data: dict[str, dict] = json.loads(path.read_text()) if path.exists() else {}

    def get(self, key: str) -> dict:
        return self.data.get(key, {})

    def put(self, key: str, **fields: object) -> None:
        with self.lock:
            self.data.setdefault(key, {}).update(fields)
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(self.data, indent=2, sort_keys=True) + "\n")
            tmp.replace(self.path)


# ---------------------------------------------------------------------------
# Proof runner with a memory guard
# ---------------------------------------------------------------------------

def mem_available_gb() -> float | None:
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 1048576
    except OSError:
        pass
    return None


def session_rss_gb(sid: int) -> float:
    total = 0
    for p in Path("/proc").iterdir():
        if not p.name.isdigit():
            continue
        try:
            stat = (p / "stat").read_text()
            fields = stat[stat.rindex(")") + 2:].split()
            if int(fields[3]) == sid:
                total += int(fields[21]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            continue
    return total / 2**30


@dataclasses.dataclass
class Guard:
    max_rss_gb: float
    min_avail_gb: float
    min_start_gb: float
    timeout_s: float


def run_guarded(cmd: list[str], env: dict[str, str], log: Path, guard: Guard) -> tuple[int, str]:
    """Run cmd in its own session; kill it if it exceeds the guard."""
    linux = Path("/proc/meminfo").exists()
    while linux and (mem_available_gb() or 0) < guard.min_start_gb:
        time.sleep(10)
    start = time.time()
    with log.open("wb") as f:
        proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT,
                                start_new_session=True)
        reason = ""
        while proc.poll() is None:
            time.sleep(2)
            if time.time() - start > guard.timeout_s:
                reason = "timeout"
            elif linux and session_rss_gb(proc.pid) > guard.max_rss_gb:
                reason = f"rss > {guard.max_rss_gb} GB"
            elif linux and (mem_available_gb() or 1e9) < guard.min_avail_gb:
                reason = f"MemAvailable < {guard.min_avail_gb} GB"
            if reason:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                break
    return proc.returncode, reason


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------

def s2n_paths(e: Entry) -> dict[str, Path]:
    p = {"asm": ROOT / e.arch / f"{e.name}.S", "proof": ROOT / e.arch / "proofs" / f"{Path(e.name).name}.ml"}
    if e.arch == "x86":
        p["att"] = ROOT / "x86_att" / f"{e.name}.S"
    return p


def cmd_fetch(m: Manifest, src: Sources, args: argparse.Namespace) -> int:
    commits = {(e.repo, e.synced) for e in m.entries} | {(r, m.pin(r)) for r in m.sources}
    for repo, commit in sorted(commits):
        src.fetch(repo, commit)
    return 0


def cmd_check(m: Manifest, src: Sources, tc: Toolchain, args: argparse.Namespace) -> int:
    for repo in m.sources:
        src.fetch(repo, m.pin(repo))
    rows, bad = [], 0
    for e in sorted(m.entries, key=lambda e: e.key):
        pin = m.pin(e.repo)
        try:
            if e.synced != pin:
                src.fetch(e.repo, e.synced)
            path = src.follow(e.repo, e.synced, pin, e.asm)
            mine = tc.s2n_text(e.arch, s2n_paths(e)["asm"].read_bytes())
            theirs = tc.mlx_text(e.arch, src.show(e.repo, pin, path), e.as_flags)
            status = "identical" if same_code(mine, theirs) else "DIFFERS"
        except SyncError as ex:
            status = f"ERROR {str(ex).splitlines()[0]}"
        if status != "identical":
            bad += 1
        rows.append((e.key, e.repo, e.synced[:8], pin[:8], status))
    mapped = set()
    for e in m.entries:
        try:
            mapped.add((e.repo, e.arch, src.follow(e.repo, e.synced, m.pin(e.repo), e.asm)))
        except SyncError:
            pass
    for repo in m.sources:
        for arch, d in ARCH_DIRS.items():
            for path in src.ls(repo, m.pin(repo), f"proofs/hol_light/{d}/{FAMILIES[repo]}/"):
                if not path.endswith(".S") or any(re.search(x, path) for x in m.exclude):
                    continue
                if (repo, arch, path) not in mapped:
                    bad += 1
                    rows.append((f"{arch}/?", repo, "-", m.pin(repo)[:8], f"UNMAPPED {path}"))
    known = {e.key for e in m.entries} | set(m.s2n_only)
    for arch in ARCH_DIRS:
        for fam in FAMILIES.values():
            for f in sorted((ROOT / arch / fam).glob("*.S")):
                key = f"{arch}/{fam}/{f.stem}"
                if key not in known:
                    bad += 1
                    rows.append((key, "-", "-", "-", "UNTRACKED (add to manifest or s2n_only)"))
    width = max(len(r[0]) for r in rows)
    for r in rows:
        print(f"{r[0]:<{width}}  {r[1]:<13} synced {r[2]:<8}  pin {r[3]:<8}  {r[4]}")
    if args.json:
        Path(args.json).write_text(json.dumps([dict(zip(("function", "repo", "synced", "pin", "status"), r))
                                               for r in rows], indent=2) + "\n")
    print(f"{len(rows) - bad} in parity, {bad} need attention")
    return 1 if bad else 0


def cmd_bump(m: Manifest, src: Sources, args: argparse.Namespace) -> int:
    for spec in args.to:
        repo, _, commit = spec.partition("=")
        if repo not in m.sources:
            raise SystemExit(f"unknown source {repo}")
        if commit == "latest":
            out = run(["git", "ls-remote", m.sources[repo]["url"], "refs/heads/main"]).stdout.decode()
            commit = out.split()[0]
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise SystemExit(f"{repo}: need a full 40-character commit, got {commit}")
        src.fetch(repo, commit)
        LOG.info("%s: %s -> %s", repo, m.pin(repo)[:12], commit[:12])
        m.sources[repo]["commit"] = commit
    m.save()
    return 0


def prototype(src: Sources, repo: str, commit: str, asm_path: str) -> str | None:
    """Parameter types of the source function's C prototype at commit, or
    None if it cannot be found.  Parameter names are dropped so that renames
    are not reported as interface changes."""
    sym = re.search(rb"\.globa?l\s+_?(\w+)", src.show(repo, commit, asm_path))
    if not sym:
        return None
    base = re.sub(r"^(?:PQCP_ML[KD][A-Z0-9_]*?NATIVE_[A-Z0-9]+_|ml[kd]_)", "", sym.group(1).decode())
    for path in src.ls(repo, commit, f"{FAMILIES[repo]}/src/native/"):
        if not path.endswith(".h"):
            continue
        text = src.show(repo, commit, path).decode(errors="replace")
        m = re.search(r"\b(void|u?int\w*|size_t|unsigned)\s+ml[kd]_" + re.escape(base) + r"\s*\(", text)
        if not m:
            continue
        depth, i = 1, m.end()
        while depth and i < len(text):
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
        params = []
        for prm in text[m.end():i - 1].split(","):
            prm = re.sub(r"\bMLK_RESTRICT\b|\bMLD_RESTRICT\b|\brestrict\b", "", prm)
            prm = re.sub(r"\s+", " ", prm).strip()
            prm = re.sub(r"\b\w+\s*(?=\[|$)", "", prm, count=1).strip() if " " in prm or "*" in prm else prm
            params.append(prm)
        return m.group(1) + "(" + ", ".join(params) + ")"
    return None


def prepare(e: Entry, m: Manifest, src: Sources, tc: Toolchain, work: Path) -> dict[str, bytes]:
    """Build verified candidate files for e at the pinned commit."""
    pin = m.pin(e.repo)
    src.fetch(e.repo, e.synced)
    new_asm_path = src.follow(e.repo, e.synced, pin, e.asm)
    new_proof_path = src.follow(e.repo, e.synced, pin, e.proof)
    old_asm, new_asm = src.show(e.repo, e.synced, e.asm), src.show(e.repo, pin, new_asm_path)
    old_proof, new_proof = src.show(e.repo, e.synced, e.proof), src.show(e.repo, pin, new_proof_path)
    before, after = prototype(src, e.repo, e.synced, e.asm), prototype(src, e.repo, pin, new_asm_path)
    if before is None or after is None:
        LOG.warning("%s: C prototype not found (%s -> %s); interface not checked", e.key, before, after)
    elif before != after:
        raise SyncError(f"C interface changed in the source ({before} -> {after}); "
                        "update header, tests and proof by hand")
    paths = s2n_paths(e)
    want = tc.mlx_text(e.arch, new_asm, e.as_flags)
    notes: list[str] = []
    asm = None
    if e.arch == "arm":
        try:
            asm = merge3(paths["asm"].read_bytes(), old_asm, new_asm)
            if not same_code(tc.s2n_text(e.arch, asm), want):
                asm = None
        except SyncError:
            asm = None
    if asm is None:
        obj = work / "source.o"
        tc.mlx_object(e.arch, new_asm, e.as_flags, obj)
        prefix = re.sub(r"\W", "_", Path(e.name).name)
        if e.arch == "x86":
            body, regs = x86_body_from_object(tc, obj, prefix)
            asm = x86_splice(paths["asm"].read_text(), body, regs).encode()
        else:
            body = arm_body_from_object(tc, obj, prefix)
            asm = arm_splice(paths["asm"].read_text(), body).encode()
        notes.append("body regenerated from disassembly")
        if stack_adjusting(body):
            notes.append("body adjusts the stack: check CFI annotations")
    asm = asm.replace(e.synced[:8].encode(), pin[:8].encode())
    if not same_code(tc.s2n_text(e.arch, asm), want):
        (work / "candidate.S").write_bytes(asm)
        raise SyncError("candidate assembly does not reproduce the pinned source bytes")
    try:
        proof = merge3(paths["proof"].read_bytes(), old_proof, new_proof)
    except SyncError as ex:
        if ex.payload:
            (work / "candidate.proof.conflict").write_bytes(ex.payload)
            (work / "candidate.S").write_bytes(asm)
        raise SyncError(f"proof {ex}; merged file with conflict markers in "
                        f"{work / 'candidate.proof.conflict'}")
    proof = proof.replace(e.synced[:8].encode(), pin[:8].encode())
    out = {"asm": asm, "proof": proof, "_notes": "; ".join(notes).encode()}
    if e.arch == "x86":
        att = run(["sed", "-E", "-f", str(ROOT / "x86_att" / "attrofy.sed")], stdin=asm).stdout
        for win in (False, True):
            if tc.s2n_text("x86", att, win) != tc.s2n_text("x86", asm, win):
                raise SyncError(f"x86_att twin assembles differently (WINDOWS_ABI={int(win)})")
        out["att"] = att
    out["_paths"] = json.dumps({"asm": new_asm_path, "proof": new_proof_path}).encode()
    return out


def install(e: Entry, files: dict[str, bytes], backup: Path) -> None:
    backup.mkdir(parents=True, exist_ok=True)
    for kind, path in s2n_paths(e).items():
        shutil.copy2(path, backup / kind)
    for kind, path in s2n_paths(e).items():
        path.write_bytes(files[kind])


def restore(e: Entry, backup: Path) -> None:
    for kind, path in s2n_paths(e).items():
        if (backup / kind).exists():
            shutil.copy2(backup / kind, path)


def cmd_sync(m: Manifest, src: Sources, tc: Toolchain, args: argparse.Namespace) -> int:
    statedir = Path(args.state_dir)
    statedir.mkdir(parents=True, exist_ok=True)
    state = State(statedir / "state.json")
    byk = {e.key: e for e in m.entries}
    for key, st in state.data.items():
        if st.get("status") in ("installed", "proving") and key in byk:
            LOG.warning("%s: recovering from an interrupted run; restoring original files", key)
            restore(byk[key], statedir / key.replace("/", "__") / "backup")
            state.put(key, status="interrupted")
    for repo in m.sources:
        src.fetch(repo, m.pin(repo))
    todo = [e for e in m.entries if not args.only or any(re.search(p, e.key) for p in args.only)]
    ready: list[tuple[Entry, dict[str, bytes], Path]] = []
    for e in todo:
        pin = m.pin(e.repo)
        st = state.get(e.key)
        if e.synced == pin:
            continue
        work = statedir / e.key.replace("/", "__")
        work.mkdir(parents=True, exist_ok=True)
        try:
            files = prepare(e, m, src, tc, work)
        except SyncError as ex:
            LOG.error("%s: %s", e.key, str(ex))
            state.put(e.key, target=pin, status="needs-manual", reason=str(ex))
            continue
        h = digest(*(files[k] for k in sorted(files) if not k.startswith("_")))
        if st.get("target") == pin and st.get("hash") == h and st.get("status") == "proof-failed" \
                and not args.retry_failed:
            LOG.info("%s: same candidate already failed its proof; skipping (use --retry-failed)", e.key)
            continue
        for kind in ("asm", "proof", "att"):
            if kind in files:
                (work / f"candidate.{kind}").write_bytes(files[kind])
        state.put(e.key, target=pin, hash=h, status="prepared", reason="")
        ready.append((e, files, work))

    def prove(item: tuple[Entry, dict[str, bytes], Path]) -> None:
        e, files, work = item
        try:
            prove1(e, files, work)
        except Exception as ex:  # keep the tree consistent whatever happens
            restore(e, work / "backup")
            state.put(e.key, status="proof-failed", reason=f"internal error: {ex}")

    def prove1(e: Entry, files: dict[str, bytes], work: Path) -> None:
        install(e, files, work / "backup")
        state.put(e.key, status="installed")
        env = dict(os.environ, OCAMLRUNPARAM=os.environ.get("OCAMLRUNPARAM", "o=120"))
        cmd = [a.format(arch=e.arch, name=e.name, hollight=args.hol_light) for a in shlex.split(args.prove_cmd)]
        guard = Guard(args.max_rss_gb, args.min_avail_gb, args.min_start_gb, args.timeout_min * 60)
        for attempt in range(args.retries + 1):
            state.put(e.key, status="proving", attempt=attempt)
            rc, why = run_guarded(cmd, env, work / "proof.log", guard)
            if rc == 0:
                break
            LOG.warning("%s: proof rc=%s %s (attempt %d)", e.key, rc, why, attempt + 1)
            if not why:
                break
        if rc == 0:
            paths = json.loads(files["_paths"])
            e.asm, e.proof, e.synced = paths["asm"], paths["proof"], m.pin(e.repo)
            state.put(e.key, status="synced", reason="", notes=files["_notes"].decode())
            LOG.info("%s: synced to %s", e.key, e.synced[:12])
        else:
            restore(e, work / "backup")
            state.put(e.key, status="proof-failed", reason=f"rc={rc} {why}; log {work / 'proof.log'}")

    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(prove, ready))
    except KeyboardInterrupt:
        for e, _, work in ready:
            if state.get(e.key).get("status") in ("installed", "proving"):
                restore(e, work / "backup")
                state.put(e.key, status="interrupted")
        m.save()
        raise
    m.save()
    manual = {k: v for k, v in state.data.items() if v.get("status") in ("needs-manual", "proof-failed")}
    for k, v in sorted(manual.items()):
        print(f"{k}: {v['status']}: {v.get('reason', '').splitlines()[0] if v.get('reason') else ''}")
    print(f"{len(ready)} attempted, {len(manual)} need a human; state in {statedir}")
    return 1 if manual else 0


def cmd_init(m: Manifest, src: Sources, tc: Toolchain, args: argparse.Namespace) -> int:
    known = {e.key for e in m.entries}
    for repo in m.sources:
        pin = m.pin(repo)
        src.fetch(repo, pin)
        fam = FAMILIES[repo]
        for arch, d in ARCH_DIRS.items():
            cands = {}
            for path in src.ls(repo, pin, f"proofs/hol_light/{d}/{fam}/"):
                if path.endswith(".S") and not any(re.search(x, path) for x in m.exclude):
                    try:
                        cands[path] = strip_endbr(tc.mlx_text(arch, src.show(repo, pin, path), []))
                    except SyncError as ex:
                        LOG.warning("cannot assemble %s: %s", path, str(ex).splitlines()[0])
            for f in sorted((ROOT / arch / fam).glob("*.S")):
                key = f"{arch}/{fam}/{f.stem}"
                if key in known or key in m.s2n_only:
                    continue
                mine = strip_endbr(tc.s2n_text(arch, f.read_bytes()))
                hits = [p for p, t in cands.items() if t == mine]
                if len(hits) != 1:
                    LOG.warning("%s: %d byte-identical source files; add it by hand or to s2n_only", key, len(hits))
                    continue
                proof = f"proofs/hol_light/{d}/proofs/{Path(hits[0]).stem}.ml"
                if not src.exists(repo, pin, proof):
                    LOG.warning("%s: no proof %s in %s", key, proof, repo)
                    continue
                m.entries.append(Entry(arch=arch, name=f"{fam}/{f.stem}", repo=repo, asm=hits[0],
                                       proof=proof, synced=pin))
                LOG.info("%s -> %s", key, hits[0])
    m.save()
    return 0


def main() -> int:
    host_arm = platform.machine() in ("aarch64", "arm64")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", default=str(MANIFEST), help="manifest path")
    ap.add_argument("--cache-dir", default=os.environ.get(
        "MLX_NATIVE_CACHE", str(Path.home() / ".cache" / "s2n-bignum" / "mlx-native")),
        help="bare git cache for the source repos")
    ap.add_argument("--source", action="append", default=[], metavar="REPO=PATH",
                    help="use an existing local clone (must contain the pinned commits)")
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("--x86-as", default="x86_64-linux-gnu-as" if host_arm else "as")
    ap.add_argument("--arm-as", default="as" if host_arm else "aarch64-linux-gnu-as")
    ap.add_argument("--x86-objcopy", default="x86_64-linux-gnu-objcopy" if host_arm else "objcopy")
    ap.add_argument("--arm-objcopy", default="objcopy" if host_arm else "aarch64-linux-gnu-objcopy")
    ap.add_argument("--x86-objdump", default="x86_64-linux-gnu-objdump" if host_arm else "objdump")
    ap.add_argument("--arm-objdump", default="objdump" if host_arm else "aarch64-linux-gnu-objdump")
    ap.add_argument("--verbose", action="store_true")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("fetch", help="fetch pinned commits")
    p = sub.add_parser("check", help="report drift")
    p.add_argument("--json", help="also write the report as JSON to this path")
    p = sub.add_parser("bump", help="move pins")
    p.add_argument("--to", action="append", required=True, metavar="REPO=SHA|latest")
    p = sub.add_parser("sync", help="port and prove functions whose pin moved")
    p.add_argument("--state-dir", default=str(ROOT / ".mlx-native-sync"))
    p.add_argument("--only", action="append", default=[], metavar="REGEX", help="limit to matching arch/dir/name")
    p.add_argument("--jobs", type=int, default=2, help="proofs run at once")
    p.add_argument("--hol-light", default=os.environ.get("HOLLIGHT_DIR", ""), help="HOL Light directory")
    p.add_argument("--prove-cmd", default="make -C {arch} {name}.correct HOLLIGHT={hollight}/hol.sh",
                   help="proof command template, split like a shell command; {arch}, {name} and "
                        "{hollight} are substituted (prefix a wrapper here to share a machine-wide "
                        "proof limit)")
    p.add_argument("--max-rss-gb", type=float, default=10.0)
    p.add_argument("--min-avail-gb", type=float, default=5.0)
    p.add_argument("--min-start-gb", type=float, default=12.0)
    p.add_argument("--timeout-min", type=float, default=180.0)
    p.add_argument("--retries", type=int, default=1, help="retries after a guard kill")
    p.add_argument("--retry-failed", action="store_true", help="re-prove candidates that failed before")
    sub.add_parser("init", help="add manifest entries for unmapped files by matching object bytes")
    args = ap.parse_args()
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO,
                        format="%(levelname)s %(message)s")
    m = Manifest.load(Path(args.manifest))
    overrides = {}
    for spec in args.source:
        repo, _, path = spec.partition("=")
        overrides[repo] = Path(path)
    src = Sources(m, Path(args.cache_dir), overrides)
    tc = Toolchain(args.cc, args.x86_as, args.arm_as, args.x86_objcopy, args.arm_objcopy,
                   args.x86_objdump, args.arm_objdump)
    try:
        if args.cmd == "fetch":
            return cmd_fetch(m, src, args)
        if args.cmd == "check":
            return cmd_check(m, src, tc, args)
        if args.cmd == "bump":
            return cmd_bump(m, src, args)
        if args.cmd == "sync":
            if not args.hol_light and "{hollight}" in args.prove_cmd:
                raise SystemExit("sync needs --hol-light or HOLLIGHT_DIR")
            return cmd_sync(m, src, tc, args)
        return cmd_init(m, src, tc, args)
    except SyncError as ex:
        LOG.error("%s", ex)
        return 2


if __name__ == "__main__":
    sys.exit(main())
