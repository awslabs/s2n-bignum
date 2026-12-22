#!/usr/bin/env python3
#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

"""Check that x86 functions using 256/512-bit vectors end with vzeroupper.

Once an instruction has written the upper bits of ymm0-15/zmm0-15, the CPU
stays in a "dirty upper" state until vzeroupper or vzeroall. Each legacy
(non-VEX) SSE instruction run in that state pays an SSE/AVX transition
penalty: a microcode assist of a couple of hundred cycles on some Intel
cores, or a false dependency on others. Compilers keep the state clean at
call boundaries and assume callees do too, so a routine that returns dirty
slows down whatever SSE code its caller runs next.

The check disassembles each object with objdump and follows the control flow
from every global symbol, starting clean. It treats as dirtying any
instruction that names ymm0-15 or zmm0-15, and as cleaning vzeroupper and
vzeroall. It reports:

  dirty-return   a ret (or a jump out of the object) that can be reached dirty
  sse-dirty      a legacy SSE instruction (one naming an xmm register,
                 without a VEX/EVEX "v" prefix) that can run dirty
  indirect       an indirect jump, which the check cannot follow

Calls to local labels are followed, using a summary of whether each such
subroutine can return dirty, so internal subroutines are not reported as
returns. The analysis is conservative: it reports any path that the control
flow allows, whether or not the data allow it.

Usage: check-vzeroupper.py --objects OBJ [OBJ ...] [--allowlist FILE] [--strict]

Run it as "make vzeroupper-check" in x86/, which checks both the native and
the Windows ABI objects against x86/vzeroupper_allowlist.

Each allowlist line is "path/to/object.o: rule" (paths as passed); "#" starts
a comment. With --strict, any finding not in the allowlist, or allowlist
entry with no finding, makes the exit status non-zero.
"""

from __future__ import annotations

import argparse
import dataclasses
import logging
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

DIRTY_REG = re.compile(r"%[yz]mm([0-9]|1[0-5])\b")
XMM_REG = re.compile(r"%xmm[0-9]+\b")
INSN_LINE = re.compile(r"^\s*([0-9a-f]+):\s+(\S.*)$")
RELOC_LINE = re.compile(r"^\s*[0-9a-f]+:\s+R_X86_64_\S+\s+(\S+)")
DIRECT_TARGET = re.compile(r"^([0-9a-f]+)\s+<")
CLEANING = {"vzeroupper", "vzeroall"}

CLEAN = False
DIRTY = True

log = logging.getLogger("check-vzeroupper")

TOOLS = {"objdump": "objdump", "nm": "nm"}


@dataclasses.dataclass
class Insn:
    addr: int
    next_addr: int
    mnemonic: str
    operands: str
    text: str
    external: bool = False


@dataclasses.dataclass(frozen=True)
class Finding:
    obj: str
    rule: str
    symbol: str
    addr: int
    text: str

    def key(self) -> str:
        return f"{self.obj}: {self.rule}"

    def __str__(self) -> str:
        return f"{self.obj}: {self.rule}: {self.addr:#x}: {self.text} (from {self.symbol})"


def run(cmd: list[str]) -> str:
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def global_symbols(obj: Path) -> dict[int, str]:
    syms: dict[int, str] = {}
    for line in run([TOOLS["nm"], "-g", "--defined-only", str(obj)]).splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in "Tt":
            syms.setdefault(int(parts[0], 16), parts[2])
    return syms


def disassemble(obj: Path) -> dict[int, Insn]:
    insns: dict[int, Insn] = {}
    order: list[Insn] = []
    out = run([TOOLS["objdump"], "-d", "-r", "-w", "--no-show-raw-insn", str(obj)])
    for line in out.splitlines():
        if RELOC_LINE.match(line):
            if order:
                order[-1].external = True
            continue
        m = INSN_LINE.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        text = m.group(2).strip()
        fields = text.split(None, 1)
        mnemonic = fields[0]
        if mnemonic in {"notrack", "bnd", "rep", "repz", "repnz", "lock"} and len(fields) > 1:
            fields = fields[1].split(None, 1)
            mnemonic = fields[0]
        insn = Insn(addr, addr, mnemonic, fields[1] if len(fields) > 1 else "", text)
        if order:
            order[-1].next_addr = addr
        order.append(insn)
        insns[addr] = insn
    if order:
        order[-1].next_addr = -1
    return insns


def direct_target(insn: Insn) -> int | None:
    m = DIRECT_TARGET.match(insn.operands)
    return int(m.group(1), 16) if m and not insn.external else None


def is_return(insn: Insn) -> bool:
    return insn.mnemonic.startswith("ret")


def is_jump(insn: Insn) -> bool:
    return insn.mnemonic.startswith("j")


def is_call(insn: Insn) -> bool:
    return insn.mnemonic.startswith("call")


def transfer(insn: Insn, state: bool) -> bool:
    if insn.mnemonic in CLEANING:
        return CLEAN
    if DIRTY_REG.search(insn.operands):
        return DIRTY
    return state


def is_legacy_sse(insn: Insn) -> bool:
    return not insn.mnemonic.startswith("v") and bool(XMM_REG.search(insn.operands))


class Analysis:
    def __init__(self, obj: str, insns: dict[int, Insn]) -> None:
        self.obj = obj
        self.insns = insns
        # summary[(entry, state_in)] = whether the subroutine can return dirty
        self.summary: dict[tuple[int, bool], bool] = {}

    def explore(self, entry: int, state_in: bool,
                visit: Callable[[Insn, bool], None] | None = None) -> bool:
        """Walk one procedure; return whether some ret is reachable dirty."""
        seen: set[tuple[int, bool]] = set()
        work = [(entry, state_in)]
        returns_dirty = False
        while work:
            addr, state = work.pop()
            if (addr, state) in seen or addr not in self.insns:
                continue
            seen.add((addr, state))
            insn = self.insns[addr]
            if visit:
                visit(insn, state)
            after = transfer(insn, state)
            if is_return(insn):
                returns_dirty |= after
                continue
            if is_call(insn):
                target = direct_target(insn)
                if target is not None:
                    key = (target, after)
                    self.summary.setdefault(key, CLEAN)
                    after = after or self.summary[key]
                work.append((insn.next_addr, after))
                continue
            if is_jump(insn):
                target = direct_target(insn)
                if target is not None:
                    work.append((target, after))
                if insn.mnemonic != "jmp":
                    work.append((insn.next_addr, after))
                continue
            work.append((insn.next_addr, after))
        return returns_dirty

    def solve_summaries(self, entries: list[int]) -> None:
        for e in entries:
            self.explore(e, CLEAN)
        changed = True
        while changed:
            changed = False
            for key in list(self.summary):
                value = self.explore(*key)
                if value != self.summary[key]:
                    self.summary[key] = value
                    changed = True

    def findings(self, symbols: dict[int, str]) -> list[Finding]:
        self.solve_summaries(list(symbols))
        found: dict[tuple[str, int], Finding] = {}
        local_entries = {e for e, _ in self.summary}

        def visit_for(sym: str, internal: bool) -> Callable[[Insn, bool], None]:
            def visit(insn: Insn, state: bool) -> None:
                after = transfer(insn, state)
                if state == DIRTY and is_legacy_sse(insn):
                    found.setdefault(("sse-dirty", insn.addr),
                                     Finding(self.obj, "sse-dirty", sym, insn.addr, insn.text))
                if insn.mnemonic == "jmp" and direct_target(insn) is None and not insn.external:
                    found.setdefault(("indirect", insn.addr),
                                     Finding(self.obj, "indirect", sym, insn.addr, insn.text))
                leaves = (is_return(insn) and not internal) or \
                         (is_jump(insn) and insn.external)
                if leaves and after == DIRTY:
                    found.setdefault(("dirty-return", insn.addr),
                                     Finding(self.obj, "dirty-return", sym, insn.addr, insn.text))
            return visit

        for addr, sym in symbols.items():
            self.explore(addr, CLEAN, visit_for(sym, internal=False))
        for entry, state in list(self.summary):
            if entry not in symbols and entry in local_entries:
                self.explore(entry, state, visit_for(f"<local {entry:#x}>", internal=True))
        return sorted(found.values(), key=lambda f: (f.rule, f.addr))


def check_object(obj: Path) -> list[Finding]:
    insns = disassemble(obj)
    symbols = global_symbols(obj)
    if not symbols:
        log.debug("%s: no global code symbols", obj)
        return []
    return Analysis(str(obj), insns).findings(symbols)


def read_allowlist(path: Path | None) -> set[str]:
    if path is None:
        return set()
    allowed: set[str] = set()
    for line in path.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            allowed.add(line)
    return allowed


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--objects", nargs="+", type=Path, required=True,
                        help="x86 object files to check")
    parser.add_argument("--allowlist", type=Path,
                        help="known findings, one 'object: rule' per line")
    parser.add_argument("--strict", action="store_true",
                        help="exit non-zero on new findings or stale allowlist entries")
    parser.add_argument("--objdump", default="objdump",
                        help="GNU objdump that understands x86-64 ELF")
    parser.add_argument("--nm", default="nm", help="GNU nm that understands x86-64 ELF")
    parser.add_argument("--verbose", action="store_true",
                        help="print every finding, including allowlisted ones")
    args = parser.parse_args()
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO,
                        format="%(message)s")

    TOOLS["objdump"] = args.objdump
    TOOLS["nm"] = args.nm
    allowed = read_allowlist(args.allowlist)
    seen_keys: set[str] = set()
    new: list[Finding] = []
    total = 0
    for obj in sorted(args.objects):
        for f in check_object(obj):
            total += 1
            seen_keys.add(f.key())
            if f.key() in allowed:
                log.debug("allowed: %s", f)
            else:
                new.append(f)
                log.info("%s", f)
    checked = {str(o) for o in args.objects}
    stale = sorted(e for e in allowed - seen_keys if e.split(":", 1)[0] in checked)
    for entry in stale:
        log.info("stale allowlist entry (no longer found): %s", entry)
    log.info("Checked %d objects: %d findings, %d not allowlisted, %d stale allowlist entries.",
             len(args.objects), total, len(new), len(stale))
    return 1 if args.strict and (new or stale) else 0


if __name__ == "__main__":
    sys.exit(main())
