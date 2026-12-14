"""CPU coverage of #1471's two tuner moves (no CUDA import, build or execution):

- family_pool's 'split' plan for global mean pooling (mean over [2, 3] of a contiguous NCHW tensor): family_reduce's
  two-kernel split (#1367) with a final divide by H*W, 'reordered', offered as a move only;
- family_bmm's BN = 16 ordered tile (64, 16, 16, 32, 16, 8, 2), offered as a move only.

The baselines (default plans) of every stage stay what they were. Compiler admission and the beam's 1e-4 group gate
are separate (GPU).
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for path in (str(ROOT), str(ROOT / 'bench/kernelbench/l3')):
    if path not in sys.path:
        sys.path.insert(0, path)
import family_bmm as B  # noqa: E402
import family_pool as P  # noqa: E402
import family_reduce as F  # noqa: E402
import lower  # noqa: E402


def value(shape, storage):
    stride, pitch = [], 1
    for size in reversed(shape):
        stride.insert(0, pitch)
        pitch *= size
    return {'shape': shape, 'stride': stride, 'storage': storage, 'storage_offset': 0, 'dtype': 'torch.float32',
            'label': None}


def mean_info(n, c, h, w, dims=(-1, -2)):
    values = {'x': value([n, c, h, w], 'sx'), 'y': value([n, c, 1, 1], 'sy')}
    node = {'index': 15, 'op': P.MEAN_OP, 'args': [{'tensor': 'x'}, list(dims), True], 'kwargs': {},
            'outputs': {'tensor': 'y'}}
    return P.info(P.mean(node, values))


def fold(notes, data):
    """The fold of a family_reduce source given its notes (family_reduce.source), divisor included."""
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
                acc += data[column + lane * notes['sk']]
            out.append(acc / notes.get('divisor', notes['k']) if notes['op'] == 'mean' else acc)
    return out


class MeanSplit(unittest.TestCase):
    def test_baseline_is_unchanged_and_split_is_a_move(self):
        info = mean_info(2, 96, 112, 112)                 # #24 stage 15
        base = P.baseline(info)
        self.assertEqual((base['kind'], base['layout'], base['map']), ('pool', 'flat', 'tiled'))
        self.assertEqual(P.numerics(base), 'ordered')
        moves = P.moves(info, base, False)
        splits = [m for m in moves if m['map'] == 'split']
        self.assertEqual(sorted({m['split'] for m in splits}), list(F.SPLITS))     # 12,544 = 2^8 * 49
        self.assertEqual(len(splits), len(F.SPLITS) * len(F.SPLIT_BLOCKS))
        for m in splits:
            self.assertEqual(m['kind'], 'pool')
            self.assertEqual(P.numerics(m), 'reordered')
        # from a split plan: the other splits and the baseline, nothing else
        back = P.moves(info, splits[0], False)
        self.assertIn(base, back)
        self.assertNotIn(splits[0], back)
        self.assertTrue(all(m == base or m['map'] == 'split' for m in back))

    def test_window_pooling_has_no_split(self):
        values = {'x': value([2, 8, 16, 16], 'sx'), 'y': value([2, 8, 8, 8], 'sy')}
        node = {'index': 3, 'op': P.AVG_OP, 'args': [{'tensor': 'x'}, [2, 2], [2, 2]], 'kwargs': {},
                'outputs': {'tensor': 'y'}}
        info = P.info(P.avg_pool(node, values))
        self.assertFalse([m for m in P.moves(info, P.baseline(info), False) if m['map'] == 'split'])
        self.assertEqual(P.split_plans(info), [])

    def test_split_kernels_compute_the_mean(self):
        rng = random.Random(1471)
        n, c, h, w = 2, 3, 8, 16                           # K = 128: splits 16 and 32 (J >= 4)
        info = mean_info(n, c, h, w)
        notes = P.mean_reduce_notes(info)
        data = [rng.uniform(-2, 2) for _ in range(n * c * h * w)]
        reference = [math.fsum(data[r * h * w:(r + 1) * h * w]) / (h * w) for r in range(n * c)]
        splits = [m for m in P.moves(info, P.baseline(info), False) if m['map'] == 'split']
        self.assertEqual(sorted({m['split'] for m in splits}), [16, 32])
        for plan in splits:
            kernels, workspaces = P.kernels(info, plan, [], info['out'])
            self.assertEqual(len(kernels), 2)
            partial, final = F.split_notes(notes, plan['split'])
            self.assertEqual((partial['op'], final['op'], final['divisor']), ('sum', 'mean', h * w))
            self.assertEqual(workspaces, {f"ws:reduce:{n * c * plan['split']}:partial": n * c * plan['split']})
            self.assertEqual(kernels[0].arguments[0][1:], info['x'])
            self.assertEqual(kernels[1].arguments[1][1:], info['out'])
            got = fold(final, fold(partial, data))
            for x, y in zip(got, reference):
                self.assertAlmostEqual(x, y, places=12)
            # the final kernel divides by H*W, not by its own C
            divisor = f"0x{lower.f32(float(h * w)):08X}"
            self.assertIn(divisor, kernels[1].source.decode())

    def test_ordered_mean_divides_by_its_own_extent(self):
        notes = {'op': 'mean', 'outer': 4, 'inner': 1, 'k': 96, 'od': [[4, 96]], 'id': [], 'sk': 1, 'extent': 384}
        text = F.source(notes)[0].decode()
        self.assertIn(f"0x{lower.f32(96.0):08X}", text)
        self.assertIsNone(F.split_notes(dict(notes, k=12), 4))   # J = 3 < 4: no split


class Bmm16(unittest.TestCase):
    def info(self, batches, m, k, n):
        notes = {'op': 'bmm', 'batches': batches, 'm': batches * m, 'n': n, 'k': k, 'batch_rows': m,
                 'b_transposed': False}
        return B.make_info(notes, {'a': ('sa', 0), 'b': ('sb', 0), 'out': ('so', 0)})

    def test_n16_baseline_stays_folds_and_the_tile_is_a_move(self):
        info = self.info(32768, 64, 64, 16)               # #48/#49 stage 20
        base = B.baseline(info)
        self.assertEqual(base, {'kind': 'bmm_folds', 'block': 128})
        tiles = [m['tile'] for m in B.moves(info, base, False) if m['kind'] == 'bmm_tiles']
        self.assertEqual(tiles, [[64, 16, 16, 32, 16, 8, 2]])
        self.assertEqual(B.numerics({'kind': 'bmm_tiles', 'tile': tiles[0]}), 'ordered')

    def test_tile_rules_and_baselines_elsewhere(self):
        for bm, bn, bk, wm, wn, lm, _ in B.MOVE_TILES:
            self.assertEqual((wm // lm) % 4, 0)
            self.assertEqual((wn * lm // 32) % 4, 0)
            self.assertEqual((bm % wm, bn % wn), (0, 0))
        for batches, m, k, n in ((32768, 64, 64, 64), (8, 128, 64, 256), (1, 2048, 512, 48), (4, 32, 16, 32)):
            info = self.info(batches, m, k, n)
            expected = next(({'kind': 'bmm_tiles', 'tile': list(t)} for t in B.TILES if B.tile_fits(info, t)),
                            {'kind': 'bmm_folds', 'block': 128})
            self.assertEqual(B.baseline(info), expected)
            if n < 16 or m % 64:
                self.assertNotIn([64, 16, 16, 32, 16, 8, 2], [p.get('tile') for p in B.moves(info, expected, False)])


if __name__ == '__main__':
    unittest.main()
