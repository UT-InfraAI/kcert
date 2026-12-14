"""CPU coverage of the bmm family's 'bmm_lanes' plan (#1376): lane geometry, ownership, sources and moves.

No CUDA import, build or execution is performed. Compiler admission is the sealed compiler's
(loop.map_output_folds_lanes, loop.unroll_hint) and the beam checks every lane group bit for bit against the
ordered baseline's words, since the plan keeps the bmm_folds source and its k-ascending FMA fold.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import family_bmm as F


def value(shape, stride, storage, offset=0):
    return {'shape': shape, 'stride': stride, 'storage': storage, 'storage_offset': offset,
            'dtype': 'torch.float32', 'label': None}


def contiguous(shape):
    stride, pitch = [], 1
    for size in reversed(shape):
        stride.insert(0, pitch)
        pitch *= size
    return stride


def bmm_info(a, b, out_shape, op='aten.bmm.default'):
    values = {'a': value(*a, 'sa'), 'b': value(*b, 'sb'), 'c': value(out_shape, contiguous(out_shape), 'sc')}
    node = {'index': 1, 'op': op, 'args': [{'tensor': 'a'}, {'tensor': 'b'}], 'kwargs': {}, 'outputs': {'tensor': 'c'}}
    return F.info(F.matmul(node, values))


# L3 attention over S = 2 (batch_first=False): q and k are head views of the scaled in-projection
# (row pitch L*... : sequence stride 100864 on #28, 1280 on #32), k read transposed.
QK28 = (([1576, 2, 64], [64, 100864, 1]), ([1576, 64, 2], [64, 1, 100864]), [1576, 2, 2])
PV28 = (([1576, 2, 2], [4, 2, 1]), ([1576, 2, 64], [64, 100864, 1]), [1576, 2, 64])
QK32 = (([40, 2, 32], [32, 1280, 1]), ([40, 32, 2], [32, 1, 1280]), [40, 2, 2])
PV32 = (([40, 2, 2], [4, 2, 1]), ([40, 2, 32], [32, 1280, 1]), [40, 2, 32])
MM32 = (([20, 128], [128, 1]), ([128, 384], [1, 128]), [20, 384])        # #32's qkv projection (mm)
LARGE = (([64, 256, 128], [32768, 128, 1]), ([64, 128, 256], [32768, 256, 1]), [64, 256, 256])


def owners(m, n, geometry):
    """The (row, column) outputs each physical thread of loop.map_output_folds_lanes [G, T, R, C] owns
    (forms/loop_output_fold_lanes/README.md)."""
    groups, tiles, rows, columns = geometry
    seen = {}
    for block in range(groups * tiles):
        for thread in range(rows * columns):
            row0 = (block // tiles) * rows + thread // columns
            column0 = (block % tiles) * columns + thread % columns
            for row in range(row0, m, groups * rows):
                for column in range(column0, n, tiles * columns):
                    seen[(row, column)] = seen.get((row, column), 0) + 1
    return seen


class LanesPlan(unittest.TestCase):
    def test_moves_offer_lanes_only_for_small_extents(self):
        for case in (QK28, PV28, QK32, PV32, MM32):
            info = bmm_info(*case, op='aten.mm.default' if case is MM32 else 'aten.bmm.default')
            lanes = [p for p in F.moves(info, F.baseline(info), True) if p['kind'] == 'bmm_lanes']
            self.assertTrue(lanes, case)
            for p in lanes:
                rows, columns = p['lanes']
                self.assertLessEqual(rows * columns, 1024)
                self.assertLessEqual(columns, max(info['n'], 1))
        info = bmm_info(*LARGE)
        self.assertFalse([p for p in F.moves(info, F.baseline(info), True) if p['kind'] == 'bmm_lanes'])

    def test_baseline_and_folds_unchanged(self):
        info = bmm_info(*QK28)
        self.assertEqual(F.baseline(info), {'kind': 'bmm_folds', 'block': 128})
        kernels, workspaces = F.kernels(info, {'kind': 'bmm_folds', 'block': 64}, [], info['out'])
        self.assertEqual([k.family for k in kernels], ['bmm_pack', 'bmm_pack', 'bmm'])
        self.assertEqual(kernels[-1].steps, [('loop.map_output_folds', [7], [99, 64], [])])
        self.assertEqual(sorted(workspaces.values()), [201728, 201728])

    def test_lanes_keep_the_folds_source(self):
        for case in (QK28, PV28, QK32, PV32, MM32):
            info = bmm_info(*case, op='aten.mm.default' if case is MM32 else 'aten.bmm.default')
            folds, ws0 = F.kernels(info, {'kind': 'bmm_folds', 'block': 128}, [], info['out'])
            for plan in [p for p in F.moves(info, F.baseline(info), True) if p['kind'] == 'bmm_lanes']:
                self.assertEqual(F.numerics(plan), 'ordered')
                lanes, ws1 = F.kernels(info, plan, [], info['out'])
                self.assertEqual(ws0, ws1)
                self.assertEqual(len(lanes), len(folds))
                for x, y in zip(folds, lanes):
                    self.assertEqual((x.source, x.contract, x.arguments, x.policy), (y.source, y.contract, y.arguments, y.policy))
                self.assertEqual([k.steps for k in folds[:-1]], [k.steps for k in lanes[:-1]])   # pack copies
                name, sites, geometry, strings = lanes[-1].steps[-1]
                self.assertEqual((name, sites, strings), ('loop.map_output_folds_lanes', folds[-1].steps[0][1], []))
                groups, tiles, rows, columns = geometry
                self.assertEqual([rows, columns], plan['lanes'])
                self.assertLessEqual(groups * tiles, F.GRID_LIMIT)

    def test_every_output_has_one_owner(self):
        for case in (QK32, PV32, MM32):
            info = bmm_info(*case, op='aten.mm.default' if case is MM32 else 'aten.bmm.default')
            for plan in [p for p in F.moves(info, F.baseline(info), True) if p['kind'] == 'bmm_lanes']:
                geometry = F.kernels(info, plan, [], info['out'])[0][-1].steps[-1][2]
                seen = owners(info['m'], info['n'], geometry)
                self.assertEqual(set(seen), {(r, c) for r in range(info['m']) for c in range(info['n'])}, plan)
                self.assertEqual(set(seen.values()), {1}, plan)
        info = bmm_info(*QK28)            # one fold per thread: G*R >= M rows, C >= N columns
        for plan in [p for p in F.moves(info, F.baseline(info), True) if p['kind'] == 'bmm_lanes']:
            groups, tiles, rows, columns = F.kernels(info, plan, [], info['out'])[0][-1].steps[-1][2]
            self.assertGreaterEqual(groups * rows, info['m'])
            self.assertGreaterEqual(tiles * columns, info['n'])

    def test_unroll_targets_the_fold(self):
        info = bmm_info(*QK28)
        plan = {'kind': 'bmm_lanes', 'lanes': [64, 2]}
        self.assertIn(dict(plan, unroll=8), F.moves(info, plan, False))
        kernel = F.kernels(info, dict(plan, unroll=8), [], info['out'])[0][-1]
        self.assertEqual(kernel.steps, [('loop.unroll_hint', [7, 4, 0], [8], []),
                                        ('loop.map_output_folds_lanes', [7], [50, 1, 64, 2], [])])
        info = bmm_info(*MM32, op='aten.mm.default')
        kernel = F.kernels(info, {'kind': 'bmm_lanes', 'lanes': [1, 64], 'unroll': 4}, [], info['out'])[0][-1]
        self.assertEqual(kernel.steps[0], ('loop.unroll_hint', [6, 2, 0], [4], []))
        info = bmm_info(*PV28)             # K = 2: no unroll move
        self.assertFalse([p for p in F.moves(info, {'kind': 'bmm_lanes', 'lanes': [4, 64]}, False) if p.get('unroll')])


if __name__ == '__main__':
    unittest.main()
