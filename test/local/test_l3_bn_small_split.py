"""Level 3 tuner, #1034: small shifted splits for the serial-stats batch norms (family_bn.small_split_choices).

The moves are search-only: every baseline plan, its kernels and every earlier move stay as they were; the new moves
are shifted splits of 4-64 chunks of at least 8 values with the fused running-statistics update, offered only for
channels of at most SERIAL_LIMIT values, and KCERT_BN_SMALL_SPLIT=0 removes them.
"""
import contextlib
import copy
import os
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import family_bn  # noqa: E402

# (N, C, H, W) of batch norms in the L3 models: #9 (batch 2), #19-#23 (batch 10), and large planes
SHAPES = [(2, 512, 7, 7), (2, 256, 14, 14), (2, 128, 28, 28), (2, 64, 56, 56), (2, 64, 112, 112),
          (10, 1152, 7, 7), (10, 1280, 8, 8), (10, 672, 8, 8), (10, 480, 14, 14), (10, 240, 15, 15),
          (10, 144, 28, 28), (10, 144, 30, 30), (10, 32, 112, 112), (10, 32, 120, 120), (10, 672, 224, 224)]


def info_of(shape, role):
    n, c, h, w = shape
    notes = {'op': 'batch_norm', 'role': role, 'n': n, 'c': c, 'h': h, 'w': w, 'momentum': 0.1, 'eps': 1e-5}
    buffers = {k: (k, 0) for k in ('x', 'weight', 'bias', 'running_mean', 'running_var', 'out', 'save_mean',
                                   'save_invstd')}
    return family_bn.make_info(notes, buffers, ['out', 'save_mean', 'save_invstd'])


@contextlib.contextmanager
def small_split(enabled):
    saved = os.environ.get('KCERT_BN_SMALL_SPLIT')
    os.environ['KCERT_BN_SMALL_SPLIT'] = '1' if enabled else '0'
    try:
        yield
    finally:
        if saved is None:
            del os.environ['KCERT_BN_SMALL_SPLIT']
        else:
            os.environ['KCERT_BN_SMALL_SPLIT'] = saved


def emission(info, plan):
    kernels, workspaces = family_bn.kernels(info, plan, [], info['out'])
    return [(k.source, k.steps, k.arguments) for k in kernels], workspaces


class SmallSplitTests(unittest.TestCase):
    def test_choices(self):
        expected = {(2, 512, 7, 7): [7],                  # D = 98: chunks of at least 8 values
                    (2, 256, 14, 14): [4, 8, 14, 28, 49],  # D = 392
                    (10, 1152, 7, 7): [5, 7, 14, 35, 49],  # D = 490
                    (10, 672, 8, 8): [4, 8, 16, 32, 64],   # D = 640
                    (10, 480, 14, 14): [4, 8, 14, 35],     # D = 1960: split_choices already offers 56
                    (10, 240, 15, 15): [5, 9, 15, 30],     # D = 2250: split_choices already offers 50
                    (10, 144, 28, 28): [], (10, 32, 112, 112): []}       # D > SERIAL_LIMIT
        for shape, choices in expected.items():
            info = info_of(shape, 'stats')
            got = family_bn.small_split_choices(info)
            self.assertEqual(got, choices, shape)
            d = shape[0] * shape[2] * shape[3]
            for s in got:
                self.assertEqual(d % s, 0)
                self.assertGreaterEqual(d // s, family_bn.SMALL_MIN_CHUNK)
                self.assertNotIn(s, family_bn.split_choices(info))
        with small_split(False):
            self.assertEqual(family_bn.small_split_choices(info_of((10, 672, 8, 8), 'stats')), [])

    def test_baselines_and_their_kernels_unchanged(self):
        for shape in SHAPES:
            for role in ('stats', 'apply'):
                info = info_of(shape, role)
                with small_split(False):
                    base_off = family_bn.baseline(info)
                    kernels_off = emission(info, base_off)
                with small_split(True):
                    base_on = family_bn.baseline(info)
                    kernels_on = emission(info, base_on)
                self.assertEqual(base_on, base_off, (shape, role))
                self.assertEqual(kernels_on, kernels_off, (shape, role))
                if role == 'stats' and shape[0] * shape[2] * shape[3] <= family_bn.SERIAL_LIMIT:
                    self.assertEqual(base_on['split'], 0)        # the serial plan stays the baseline

    def test_earlier_moves_kept_and_new_moves_are_small_fused_splits(self):
        for shape in SHAPES:
            info = info_of(shape, 'stats')
            d = shape[0] * shape[2] * shape[3]
            starts = [family_bn.baseline(info)]
            choices = family_bn.small_split_choices(info) + family_bn.split_choices(info)
            if choices:
                starts.append(family_bn.split_plan(info, choices[0], 'shifted', 'strided'))
            for plan in starts:
                with small_split(False):
                    old = family_bn.moves(info, plan, True)
                with small_split(True):
                    new = family_bn.moves(info, plan, True)
                self.assertEqual([m for m in new if m in old], old, shape)     # every earlier move, same order
                extra = [m for m in new if m not in old]
                if d > family_bn.SERIAL_LIMIT:
                    self.assertEqual(extra, [], shape)
                small = set(family_bn.small_split_choices(info))
                for m in extra:
                    self.assertIn(m['split'], small, (shape, m))
                    self.assertEqual(m['kind'], 'bn_stats')
                    if not plan['split']:
                        self.assertEqual((m['moments'], m['fused_update']), ('shifted', True))
                if not plan['split'] and small:
                    self.assertEqual(len(extra), 2 * len(small), shape)    # contiguous and strided chunks

    def test_small_split_plans_lower_to_two_kernels(self):
        for shape in SHAPES:
            info = info_of(shape, 'stats')
            for s in family_bn.small_split_choices(info):
                for chunking in ('contiguous', 'strided'):
                    plan = dict(family_bn.split_plan(info, s, 'shifted', chunking), fused_update=True)
                    kernels, workspaces = family_bn.kernels(info, copy.deepcopy(plan), [], info['out'])
                    names = [k.notes['kernel'] for k in kernels]
                    self.assertEqual(names, ['partials_shifted', 'reduce_shifted'], (shape, s, chunking))
                    reduce = kernels[1]
                    # the running statistics are the reduction's last two (read-write) arguments
                    self.assertEqual([a[1] for a in reduce.arguments[-3:-1]], ['running_mean', 'running_var'])
                    self.assertEqual(sorted(workspaces.values()), sorted([shape[1] * s, shape[1] * s, shape[1]]))
                    self.assertEqual(family_bn.numerics(plan), 'reordered')
                    text = kernels[0].source.decode()
                    self.assertIn(f'%chunks = arith.constant {s} : index', text)


if __name__ == '__main__':
    unittest.main()
