"""CPU checks of the #1472 S2 tuner move of the Level 3 tuner (bench/kernelbench/l3/plans.py).

The opt-in contraction.tf32_mma_gemm schedule 'small-64x64w2' (#1514: 64 x 64 tiles of two 64 x 32 warps) is offered on
the a100@v0 tf32 track for TN addmm whose single-pass S = 1 plan is admissible, with at least 64 rows and columns and
fewer 128 x 128 tiles than the A100's 108 multiprocessors (L3 #28's 394-row projections). The plan is the plain 64 x 64
kernel into an [M, N] workspace, then the S = 1 reduce (the fused epilogue pass stays 128 x 128). Nothing else changes:
plans.baseline and every other move are the same (issue-1472/s2t/baseline-compare.txt checks all 259,242 stages).
No CUDA import, build or execution; the compiler's admission is tested in test/compiler/test_tf32_mma_gemm_source_api.py.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import lower  # noqa: E402
import plans  # noqa: E402
from bench.common import target as bench_target  # noqa: E402

SMALL = 'small-64x64w2'
# L3 #28 (VisionTransformer, batch 2 x 197 tokens): the TN projections (M, N, K)
SHAPES_28 = [(392, 512, 768), (394, 512, 512), (394, 512, 2048), (394, 1536, 512), (394, 2048, 512)]


def profile(name):
    return mock.patch.multiple(bench_target, PROFILE=name)


def gemm_info(m, n, k, b_transposed=True):
    return {'family': 'gemm', 'm': m, 'n': n, 'k': k, 'b_transposed': b_transposed, 'a': ('sa', 0), 'b': ('sb', 0),
            'out': ('sc', 0), 'bias': ('sbias', 0), 'out_elements': m * n}


def single(m, n, slices=1):
    return {'kind': 'gemm_splitk', 'body': 'single', 'slices': slices,
            'partials': [plans.single_grids(slices * m, n)[-1]], 'reduce': [1, 256]}


def small_moves(info, plan, tf32=True):
    return [p for p in plans.plan_moves(info, plan, tf32=tf32) if p.get('schedule') == SMALL]


class Offers(unittest.TestCase):
    def test_offered_at_28_shapes(self):
        """From the fused S = 1 plan: at the plan's grid (as every schedule) and at the small tile's largest grid
        (its tile count, four times the 128 x 128 tiles)."""
        with profile('a100@v0'):
            for m, n, k in SHAPES_28:
                tiles = math.ceil(m / 64) * math.ceil(n / 64)
                self.assertEqual(small_moves(gemm_info(m, n, k), single(m, n)),
                                 [dict(single(m, n), schedule=SMALL),
                                  dict(single(m, n), partials=[tiles], schedule=SMALL)], (m, n, k))

    def test_seeded_from_the_strict_donor(self):
        info = gemm_info(394, 512, 512)
        with profile('a100@v0'):
            seeded = small_moves(info, plans.baseline(info))
        self.assertEqual(seeded, [{'kind': 'gemm_splitk', 'body': 'single', 'slices': 1, 'partials': [56],
                                   'reduce': [1, 256], 'schedule': SMALL}])

    def test_not_offered(self):
        with profile('a100@v0'):
            for m, n, k in SHAPES_28:                                          # strict track
                info = gemm_info(m, n, k)
                self.assertEqual(small_moves(info, plans.baseline(info), tf32=False), [])
            big = gemm_info(1024, 4096, 9216)                                  # 256 tiles of 128 x 128: the machine is full
            self.assertEqual(small_moves(big, single(1024, 4096)), [])
            self.assertEqual(small_moves(big, plans.baseline(big)), [])
            self.assertEqual(small_moves(gemm_info(394, 512, 512), single(394, 512, 2)), [])     # split-K: S = 1 only
            nn = gemm_info(1024, 1024, 1024, b_transposed=False)               # NN: no single-pass plan
            self.assertEqual(small_moves(nn, plans.baseline(nn)), [])
            self.assertFalse(plans.small_ok(63, 512) or plans.small_ok(394, 32))
        for name in ('h100@v0',):                                              # an sm_80 schedule: a100@v0 only
            with profile(name):
                for m, n, k in SHAPES_28:
                    info = gemm_info(m, n, k)
                    self.assertEqual(small_moves(info, single(m, n)), [], (name, m, n, k))
                    self.assertEqual(small_moves(info, plans.baseline(info)), [], (name, m, n, k))

    def test_moves_from_the_small_plan(self):
        """Back to the fused 128 x 128 plan, the reduce's block moves (its reduce is a kernel of its own), and grid
        moves over the small tile's grids."""
        info = gemm_info(394, 2048, 512)
        plan = dict(single(394, 2048), partials=[224], schedule=SMALL)
        with profile('a100@v0'):
            moves = plans.plan_moves(info, plan, tf32=True)
        self.assertIn({key: v for key, v in plan.items() if key != 'schedule'}, moves)
        for g in (108, 216):
            self.assertIn(dict(plan, partials=[g]), moves)
        for b in (128, 512, 1024):
            self.assertIn(dict(plan, reduce=[1, b]), moves)
        self.assertNotIn(plan, moves)


class Kernels(unittest.TestCase):
    def test_plain_gemm_then_reduce(self):
        m, n, k = 394, 512, 512
        info = gemm_info(m, n, k)
        plan = dict(single(m, n), partials=[56], schedule=SMALL)
        with profile('a100@v0'):
            (gemm, reduce), workspaces = plans.kernels(info, plan, [], info['out'])
            fused, = plans.kernels(info, single(m, n), [], info['out'])[0]
        (name, words), = workspaces.items()
        self.assertEqual(words, m * n)
        self.assertEqual(gemm.family, 'gemm_partials')
        self.assertEqual(gemm.steps, [('contraction.tf32_mma_gemm', [], [56], [SMALL])])
        self.assertEqual(gemm.arguments[:3], [('buffer', 'sa', 0), ('buffer', 'sb', 0), ('buffer', name, 0)])
        self.assertEqual(reduce.family, 'gemm_reduce')
        self.assertEqual(reduce.arguments, [('buffer', name, 0), ('buffer', 'sc', 0), ('buffer', 'sbias', 0),
                                            ('integer', m)])
        self.assertEqual(reduce.steps[-1], ('loop.map_output_folds', [7], [math.ceil(m * n / 256), 256], []))
        self.assertEqual(plans.numerics(plan), 'tf32')
        # the default S = 1 plan is still the one fused epilogue kernel (no workspace)
        self.assertEqual(fused.steps, [(plans.SINGLE_EPILOGUE_PASS, [], list(single(m, n)['partials']), [])])

    def test_inapplicable(self):
        info = gemm_info(394, 512, 512)
        with profile('a100@v0'):
            self.assertRaises(lower.Unsupported, plans.kernels, info,
                              dict(single(394, 512, 2), schedule=SMALL), [], info['out'])
        with profile('h100@v0'):
            self.assertRaises(lower.Unsupported, plans.kernels, info,
                              dict(single(394, 512), partials=[56], schedule=SMALL), [], info['out'])


if __name__ == '__main__':
    unittest.main()
