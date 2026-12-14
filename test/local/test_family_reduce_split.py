"""CPU coverage of the reduce family's 'split' plan (#1367): layouts, workspace, sources and numerics.

No CUDA import, build or execution is performed. Compiler admission and the model gates are separate
(the beam checks each split group at the 1e-4 tolerance against the ordered baseline's words).
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import family_reduce as F
import lower


def value(shape, stride, storage, offset=0):
    return {'shape': shape, 'stride': stride, 'storage': storage, 'storage_offset': offset,
            'dtype': 'torch.float32', 'label': None}


def norm_kernel(shape, stride, dim, op=F.NORM):
    out_shape = [1 if d == dim else s for d, s in enumerate(shape)]
    pitch, out_stride = 1, []
    for size in reversed(out_shape):
        out_stride.insert(0, pitch)
        pitch *= size
    values = {'x': value(shape, stride, 'sx'), 'y': value(out_shape, out_stride, 'sy')}
    args = [{'tensor': 'x'}, 2.0, [dim], True] if op == F.NORM else [{'tensor': 'x'}, [dim], True]
    node = {'index': 1, 'op': op, 'args': args, 'kwargs': {}, 'outputs': {'tensor': 'y'}}
    return F.reduction(node, values)


def run(notes, data):
    """The fold of a reduce source given its notes: out[o * inner + p] over k ascending, as `source` builds it."""
    def address(index, dims):
        total = 0
        for size, step in reversed(dims):
            total += (index % size) * step
            index //= size
        return total
    out = []
    for o in range(notes['outer']):
        base = address(o, notes['od'])
        for p in range(notes['inner']):
            column = base + address(p, notes['id'])
            acc = 0.0
            for lane in range(notes['k']):
                x = data[column + lane * notes['sk']]
                acc += x * x if notes['op'] in ('norm2', 'sumsq') else x
            out.append(math.sqrt(acc) if notes['op'] in ('norm2', 'rootsum') else acc)
    return out


class SplitPlan(unittest.TestCase):
    CASES = [
        # #46/#47 stage 14: [B, 16384] contiguous rows, dim 1 (reduce_kernel maps the rows as columns)
        ([6, 256], [256, 1], 1),
        # #46/#47 stage 10: [B, D, K] with strides [D*K, 1, D] (the transposed bmm output), dim 1
        ([3, 64, 4], [256, 1, 64], 1),
    ]

    def test_split_matches_the_reduction(self):
        rng = random.Random(1367)
        for shape, stride, dim in self.CASES:
            info = F.info(norm_kernel(shape, stride, dim))
            extent = info['extent']
            data = [rng.uniform(-2, 2) for _ in range(extent)]
            reference = run(info, data)
            splits = [s for s in F.SPLITS if F.split_notes(info, s) is not None]
            self.assertTrue(splits, shape)
            for split in splits:
                partial, final = F.split_notes(info, split)
                self.assertEqual(partial['op'], 'sumsq')
                self.assertEqual(final['op'], 'rootsum')
                self.assertEqual(final['outer'] * final['inner'], info['outer'] * info['inner'])
                result = run(final, run(partial, data))
                for a, b in zip(result, reference):
                    self.assertAlmostEqual(a, b, places=9)

    def test_kernels_workspace_and_numerics(self):
        info = F.info(norm_kernel([6, 256], [256, 1], 1))
        plan = F.split_plan(info, 16, 128)
        self.assertEqual(F.numerics(plan), 'reordered')
        self.assertEqual(F.numerics(F.baseline(info)), 'ordered')
        kernels, workspaces = F.kernels(info, plan, [], info['out'])
        self.assertEqual(len(kernels), 2)
        (name, words), = workspaces.items()
        self.assertEqual(words, 6 * 16)
        self.assertEqual(kernels[0].arguments[1][1], name)
        self.assertEqual(kernels[1].arguments[0][1], name)
        partial, final = (k.source.decode() for k in kernels)
        self.assertNotIn('math.sqrt', partial)
        self.assertIn('arith.mulf %loaded, %loaded', partial)
        self.assertIn('math.sqrt', final)
        self.assertNotIn('arith.mulf %loaded, %loaded', final)

    def test_moves_offer_split_only_where_it_applies(self):
        contiguous = F.info(norm_kernel([6, 256], [256, 1], 1))
        self.assertTrue(any(p['map'] == 'split' for p in F.moves(contiguous, F.baseline(contiguous), False)))
        strided = F.info(norm_kernel([4, 32, 8], [256, 8, 1], 1))       # reduced stride 8: no split
        self.assertFalse(any(p['map'] == 'split' for p in F.moves(strided, F.baseline(strided), False)))
        short = F.info(norm_kernel([6, 32], [32, 1], 1))                 # J = K / C < 4 for every C >= 16
        self.assertFalse(any(p['map'] == 'split' for p in F.moves(short, F.baseline(short), False)))

    def test_sum_split(self):
        rng = random.Random(7)
        info = F.info(norm_kernel([5, 128], [128, 1], 1, op=F.SUM))
        data = [rng.uniform(-2, 2) for _ in range(info['extent'])]
        partial, final = F.split_notes(info, 32)
        self.assertEqual((partial['op'], final['op']), ('sum', 'sum'))
        for a, b in zip(run(final, run(partial, data)), run(info, data)):
            self.assertAlmostEqual(a, b, places=9)


if __name__ == '__main__':
    unittest.main()
