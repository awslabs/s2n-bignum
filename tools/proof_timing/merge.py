"""Merge the timing JSON of an architecture's proof shards into one report.

CI checks an architecture's proofs in several shards. Each shard's
`collect.py` lists every proof target, with "not run" for the targets of
other shards. The merged report takes each target's row from the shard that
ran it and has the shape `report.py` reads. It counts as a successful run
only if every expected shard ran and succeeded. Phase times are the slowest
shard's, the wall time until the architecture's results were complete.
"""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

from __future__ import annotations

import argparse
import json
import logging
from pathlib import Path
import sys

# A target's best row wins, e.g. "ok" from the shard that ran it over
# "not run" from the others.
RANK = {'ok': 0, 'timing unavailable': 1, 'unconfirmed': 2, 'not run': 3}


def merge(shards: list[dict], expected: int) -> dict:
    if not shards:
        raise ValueError('no shard timings')
    # Rerunning failed jobs reruns only some shards, under a later attempt.
    identity = {(s['version'], s['arch'], s['sha'], s['tree'], s['run_id']) for s in shards}
    if len(identity) != 1:
        raise ValueError('shards measured different runs')
    manifests = {tuple(row['target'] for row in s['targets']) for s in shards}
    if len(manifests) != 1:
        raise ValueError('shards list different targets')
    merged = {key: value for key, value in shards[0].items() if key not in ('phases', 'targets')}
    merged['attempt'] = max(s['attempt'] for s in shards)
    merged['proof_success'] = len(shards) == expected and all(s['proof_success'] for s in shards)
    merged['phases'] = {}
    for phase in ('build', 'proof'):
        times = [s['phases'][phase] for s in shards if phase in s['phases']]
        if len(times) == len(shards):
            merged['phases'][phase] = max(times)
    merged['targets'] = []
    for rows in zip(*(s['targets'] for s in shards)):
        best = min(rows, key=lambda row: RANK[row['status']])
        if sum(row['status'] != 'not run' for row in rows) > 1:
            raise ValueError(f"{best['target']} ran in more than one shard")
        merged['targets'].append(best)
    return merged


def main() -> int:
    logging.basicConfig(level=logging.INFO, format='%(levelname)s: %(message)s')
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--output', type=Path, required=True, help='merged timing JSON to write')
    parser.add_argument('--expected', type=int, required=True, help='number of shards that should have run')
    parser.add_argument('--shards', type=Path, nargs='+', required=True, help='shard timing JSON files')
    args = parser.parse_args()
    shards = [json.loads(path.read_text()) for path in args.shards]
    merged = merge(shards, args.expected)
    if len(shards) != args.expected:
        logging.error('found %d of %d shard timings', len(shards), args.expected)
    args.output.write_text(json.dumps(merged, indent=2, allow_nan=False) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
