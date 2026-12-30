#!/usr/bin/env python3
"""Check HOL Light proofs by forking them from one initialized base.

As a Bazel persistent multiplex worker (--persistent_worker), this starts
the base's serve.native once and forks a child from it for every request,
as `make fork-proofs` does for a batch. Initializing the ARM base takes
about a minute, and most proofs take seconds, so one-shot runs would spend
most of their time initializing.

Each proof runs in its own directory tree that holds only the action's
declared inputs (tree.py). A proof log is published only if
tools/proof_batch/runner.py would publish it.

Without --persistent_worker, it checks the proof of one flag file and exits.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "proof_batch"))
sys.path.insert(0, str(HERE))

import runner  # noqa: E402
import tree  # noqa: E402

LOG_TAIL = 60


def request_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(fromfile_prefix_chars="@")
    parser.add_argument("--plugin", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--target", required=True)
    return parser


class Server:
    """serve.native, started in an empty directory: the base reads no
    repository files once compiled, and any attempt would fail."""

    def __init__(self, base: Path, env_file: Path) -> None:
        self.scratch = Path(tempfile.mkdtemp(prefix="hol-worker-"))
        home = self.scratch / "base"
        home.mkdir()
        env = dict(os.environ, **json.loads(env_file.read_text()))
        self.process = subprocess.Popen([str((base / "serve.native").resolve())], cwd=home, env=env,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL, start_new_session=True)
        self.lock = threading.Lock()
        self.pending: dict[str, tuple[threading.Event, list[str]]] = {}
        self.counter = 0
        startup = []
        for line in self.process.stdout:
            text = line.decode(errors="replace")
            if text.startswith("ready\t"):
                break
            startup.append(text)
        else:
            raise RuntimeError("the proof base failed to initialize:\n" + "".join(startup[-LOG_TAIL:]))
        threading.Thread(target=self._read, daemon=True).start()

    def _read(self) -> None:
        for line in self.process.stdout:
            fields = line.decode(errors="replace").rstrip("\n").split("\t")
            if fields[0] == "done" and len(fields) == 4:
                with self.lock:
                    event, result = self.pending.pop(fields[1], (None, None))
                if event:
                    result.extend(fields[2:])
                    event.set()
        with self.lock:  # The server died: fail whatever is still running.
            for event, result in self.pending.values():
                result.extend(["server exited", "0"])
                event.set()
            self.pending.clear()

    def run(self, artifact: Path, log: Path, directory: Path) -> tuple[str, float]:
        event, result = threading.Event(), []
        with self.lock:
            self.counter += 1
            key = str(self.counter)
            self.pending[key] = (event, result)
            self.process.stdin.write(f"{key}\t{artifact}\t{log}\t{directory}\n".encode())
            self.process.stdin.flush()
        event.wait()
        return result[0], float(result[1])

    def close(self) -> None:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(self.process.pid, signal.SIGKILL)
        self.process.wait()
        shutil.rmtree(self.scratch, ignore_errors=True)


def check(server: Server, arguments: list[str], execroot: Path) -> tuple[int, str]:
    args = request_parser().parse_args(arguments)
    plugin_dir = (execroot / args.plugin).resolve()
    artifact = next((plugin_dir / name for name in ("proof.cmxs", "proof.native")
                     if (plugin_dir / name).exists()), None)
    if artifact is None:
        return 1, f"{args.target}: no compiled proof in {plugin_dir}\n"
    with tempfile.TemporaryDirectory(prefix="hol-proof-", dir=server.scratch) as scratch:
        root = Path(scratch) / "tree"
        root.mkdir()
        tree.populate(root, execroot / args.inputs, execroot)
        log = Path(scratch) / "proof.log"
        status, seconds = server.run(artifact, log, root)
        messages = io.StringIO()
        with contextlib.redirect_stderr(messages):
            ok = status == "ok" and log.exists() and runner.valid_proof_log(log, artifact.suffix == ".cmxs")
        if ok:
            out = execroot / args.log
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(log, out)
            return 0, ""
        tail = log.read_text(errors="replace").splitlines()[-LOG_TAIL:] if log.exists() else []
        return 1, (f"{args.target}: proof {status} after {seconds:.1f} s\n{messages.getvalue()}"
                   + "\n".join(tail) + "\n")


def persistent(server_args: argparse.Namespace) -> int:
    execroot = Path.cwd()
    server: Server | None = None
    write_lock = threading.Lock()
    decoder = json.JSONDecoder()

    def respond(request_id: int, code: int, output: str) -> None:
        with write_lock:
            sys.stdout.write(json.dumps({"requestId": request_id, "exitCode": code, "output": output}) + "\n")
            sys.stdout.flush()

    def handle(request: dict) -> None:
        try:
            code, output = check(server, request.get("arguments", []), execroot)
        except Exception as error:  # Report, so Bazel does not wait forever.
            code, output = 1, f"proof worker: {error!r}\n"
        respond(request.get("requestId", 0), code, output)

    buffer = ""
    try:
        for chunk in iter(lambda: sys.stdin.readline(), ""):
            buffer += chunk
            while buffer.strip():
                try:
                    request, end = decoder.raw_decode(buffer.lstrip())
                except json.JSONDecodeError:
                    break
                buffer = buffer.lstrip()[end:]
                if request.get("cancel"):
                    continue
                if server is None:
                    server = Server(server_args.base, server_args.env)
                threading.Thread(target=handle, args=(request,), daemon=True).start()
    finally:
        if server:
            server.close()
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", type=Path, required=True, help="directory with serve.native")
    parser.add_argument("--env", type=Path, required=True, help="OCaml environment (env.json)")
    parser.add_argument("--persistent_worker", action="store_true")
    args, rest = parser.parse_known_args()
    if args.persistent_worker:
        return persistent(args)
    server = Server(args.base, args.env)
    try:
        code, output = check(server, rest, Path.cwd())
    finally:
        server.close()
    sys.stderr.write(output)
    return code


if __name__ == "__main__":
    sys.exit(main())
