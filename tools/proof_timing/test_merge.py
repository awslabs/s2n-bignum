"""Run with python3 -m unittest discover -s tools/proof_timing."""

# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

import unittest

if __package__:
    from . import merge
else:
    import merge


def shard(statuses, success=True, attempt=1, phases=None):
    targets = []
    for name, status in statuses.items():
        row = {'target': f'{name}.correct', 'kind': 'routine', 'status': status}
        if status == 'ok':
            row.update(elapsed=1.0, start=10.0, end=11.0)
        targets.append(row)
    return {'version': 1, 'arch': 'x86', 'sha': 'abc', 'tree': 'def', 'run_id': 7,
            'attempt': attempt, 'profile': {'cpu': 'Xeon'}, 'proof_success': success,
            'phases': phases or {'build': 100, 'proof': 50}, 'targets': targets}


class Merge(unittest.TestCase):
    def test_takes_each_target_from_the_shard_that_ran_it(self):
        fast = shard({'a': 'ok', 'b': 'not run'}, phases={'build': 100, 'proof': 50})
        slow = shard({'a': 'not run', 'b': 'ok'}, attempt=2, phases={'build': 90, 'proof': 900})
        merged = merge.merge([fast, slow], expected=2)
        self.assertEqual([row['status'] for row in merged['targets']], ['ok', 'ok'])
        self.assertTrue(merged['proof_success'])
        self.assertEqual(merged['phases'], {'build': 100, 'proof': 900})
        self.assertEqual(merged['attempt'], 2)

    def test_missing_or_failed_shard_fails(self):
        fast = shard({'a': 'ok', 'b': 'not run'})
        self.assertFalse(merge.merge([fast], expected=2)['proof_success'])
        failed = shard({'a': 'not run', 'b': 'unconfirmed'}, success=False)
        merged = merge.merge([fast, failed], expected=2)
        self.assertFalse(merged['proof_success'])
        self.assertEqual(merged['targets'][1]['status'], 'unconfirmed')

    def test_rejects_inconsistent_shards(self):
        with self.assertRaises(ValueError):
            merge.merge([shard({'a': 'ok'}), shard({'a': 'ok'})], expected=2)
        other = shard({'a': 'not run'})
        other['run_id'] = 8
        with self.assertRaises(ValueError):
            merge.merge([shard({'a': 'ok'}), other], expected=2)
        with self.assertRaises(ValueError):
            merge.merge([shard({'a': 'ok'}), shard({'b': 'ok'})], expected=2)


if __name__ == '__main__':
    unittest.main()
