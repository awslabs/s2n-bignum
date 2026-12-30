"""Check that the BUILD files declare exactly the Make proof targets.

A proof target that the Makefile has but BUILD.bazel lacks would never be
checked by Bazel, so CI runs this before building. Run from the
repository root:
    python3 tools/bazel/check_targets.py
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import logging
import subprocess
import sys

ARCHES = ("arm", "x86")


def make_targets(arch: str) -> set[str]:
    output = subprocess.check_output(["make", "-s", "--no-print-directory", "-C", arch, "batch-targets"], text=True)
    return {t.removesuffix(".correct") for t in output.split()}


def bazel_targets(arch: str, bazel: str) -> set[str]:
    output = subprocess.check_output([bazel, "query", f"kind(hol_proof, //{arch}:*)", "--output=label"],
                                     text=True, stderr=subprocess.DEVNULL)
    return {label.split(":", 1)[1].removesuffix(".log") for label in output.split()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bazel", default="bazel")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    ok = True
    for arch in ARCHES:
        make, bazel = make_targets(arch), bazel_targets(arch, args.bazel)
        for target in sorted(make - bazel):
            logging.error("%s/BUILD.bazel: no s2n_proof(\"%s\"), but the Makefile checks it", arch, target)
        for target in sorted(bazel - make):
            logging.error("%s/BUILD.bazel: s2n_proof(\"%s\") is not a Make proof target", arch, target)
        ok &= make == bazel
        logging.info("%s: %d proof targets", arch, len(make))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
