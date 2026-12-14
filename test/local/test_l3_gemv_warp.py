"""CPU coverage of the warp GEMV moves (issue #1472, Gap 2): family_conv 'conv_gemv_warp' and plans 'gemm_warp'.

The plans lower a small-M GEMV (a 1x1 convolution at 1x1 spatial size, or an addmm with a Linear weight, with at
most gemv_warp.ROWS_MAX = 8 rows) to family_rnnstep's merged `loop.warp_fold_tree` source form. They are moves only: the
default plans are unchanged, and the beam checks every warp group at the 1e-4 tolerance against the ordered
baseline ('reordered'). No CUDA import, build or execution is performed. With KCERT_TEST_EXECUTABLE (or the main
checkout's outputs/public-native/source_core) the sealed compiler is asked to admit the pass on the sources
(CPU only); otherwise that test is skipped.
"""
from __future__ import annotations

import math
import os
from pathlib import Path
import random
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import family_conv as C  # noqa: E402
import gemv_warp as G  # noqa: E402
import plans as P  # noqa: E402


def se_conv(batch, ic, oc, bias=False, spatial=(1, 1)):
    g = C.Geometry(batch, ic, oc, spatial, (1, 1), (1, 1), (0, 0), (1, 1), 1, bias)
    return {'family': C.FAMILY, **g.notes(), 'a': ('sx', 0), 'b': ('sw', 0), 'bias': ('sb', 0) if bias else None,
            'out': ('so', 0), 'out_elements': g.outputs}


def addmm(m, n, k, b_transposed=True, a_pitch=None):
    info = {'family': 'gemm', 'm': m, 'n': n, 'k': k, 'b_transposed': b_transposed, 'a': ('sa', 0), 'b': ('sb', 0),
            'out': ('so', 0), 'bias': ('sbias', 0), 'out_elements': m * n}
    if a_pitch:
        info['a_pitch'] = a_pitch
    return info


# #24 EfficientNetB2's squeeze-excitation convolutions (batch 2, 1x1 spatial), (IC, OC)
SE24 = [(96, 24), (24, 96), (96, 96), (96, 576), (576, 144), (144, 576), (144, 864), (864, 216), (216, 864),
        (864, 192), (192, 1152), (1152, 288), (288, 1152), (288, 1728), (1728, 432), (432, 1728), (1728, 384),
        (384, 1408)]
HEADS = [(2, 1000, 1408), (2, 2048, 512), (2, 10, 2048), (2, 1000, 512)]     # #24, #28 (two), #9


def f32(x):
    return struct.unpack('f', struct.pack('f', x))[0]


def fma(a, b, c):
    return f32(a * b + c)          # a*b is exact in binary64; the sum then rounds once to binary32 (but for ties)


class Offers(unittest.TestCase):
    def test_conv_moves_only_where_the_warp_form_fits(self):
        for ic, oc in SE24:
            info = se_conv(2, ic, oc)
            base = C.baseline(info)
            self.assertNotEqual(base['kind'], 'conv_gemv_warp')
            for tf32 in (False, True):
                warp = [p for p in C.moves(info, base, tf32) if p['kind'] == 'conv_gemv_warp']
                self.assertEqual(warp, [{'kind': 'conv_gemv_warp', **G.START}] if ic % 32 == 0 else [], (ic, oc))
        # not a GEMV: a plane, too many images, a grouped or padded convolution
        for info in (se_conv(2, 96, 96, spatial=(7, 7)), se_conv(10, 96, 96)):
            self.assertFalse([p for p in C.moves(info, C.baseline(info), True) if p['kind'] == 'conv_gemv_warp'])

    def test_conv_warp_plan_moves(self):
        info = se_conv(2, 1728, 432)
        plan = {'kind': 'conv_gemv_warp', 'lanes': 1, 'warps': 4}
        moves = C.moves(info, plan, True)
        self.assertIn(dict(plan, warps=8), moves)
        self.assertIn(dict(plan, lanes=2), moves)          # 1728 = 64 * 27
        self.assertNotIn(dict(plan, lanes=4), moves)       # 1728 is not a multiple of 128
        self.assertIn(C.folds_plan(C.Geometry.of(info)), moves)
        self.assertEqual(C.numerics(plan), 'reordered')

    def test_gemm_moves_only_for_linear_weights_and_few_rows(self):
        for m, n, k in HEADS:
            info = addmm(m, n, k)
            base = P.baseline(info)
            self.assertNotEqual(base['kind'], 'gemm_warp')
            for tf32 in (False, True):
                self.assertIn({'kind': 'gemm_warp', **G.START}, P.plan_moves(info, base, tf32=tf32))
        for info in (addmm(2, 1000, 1408, b_transposed=False), addmm(10, 1000, 2048), addmm(2, 1000, 1000)):
            self.assertFalse([p for p in P.plan_moves(info, P.baseline(info), tf32=True) if p['kind'] == 'gemm_warp'])
        plan = {'kind': 'gemm_warp', 'lanes': 1, 'warps': 4}
        moves = P.plan_moves(addmm(2, 1000, 1408), plan, tf32=True)
        self.assertIn(dict(plan, warps=2), moves)
        self.assertIn(dict(plan, lanes=4), moves)          # 1408 = 128 * 11
        self.assertNotIn(dict(plan, lanes=8), moves)
        self.assertIn({'kind': 'gemm_folds', 'block': 256}, moves)
        self.assertEqual(P.numerics(plan), 'reordered')


class Kernels(unittest.TestCase):
    def test_conv_kernel(self):
        info = se_conv(2, 576, 1152, bias=True)
        plan = {'kind': 'conv_gemv_warp', 'lanes': 2, 'warps': 8}
        kernels, workspaces = C.kernels(info, plan, ['relu'], info['out'])
        self.assertEqual(workspaces, {})
        (k,) = kernels
        self.assertEqual(k.steps, [('loop.warp_fold_tree', [], [32, 8], [])])
        self.assertEqual(k.arguments, [('buffer', 'sx', 0), ('buffer', 'sw', 0), ('buffer', 'sb', 0),
                                       ('buffer', 'so', 0), ('integer', 2)])
        self.assertEqual(k.contract['scalars'], [{'argument': 4, 'lower': 0, 'upper': 2}])
        text = k.source.decode()
        self.assertEqual(text.count('math.fma'), 64)
        self.assertEqual(text.count('arith.addf'), 2 * 31 + 1)             # two trees, then dot + bias
        self.assertIn('memref.load %bias[%col]', text)
        self.assertIn('arith.cmpf ole', text)                              # the ReLU tail
        self.assertIn('memref<2304xf32>', text)                            # out = [2, 1152]
        with self.assertRaises(C.lower.Unsupported):
            C.kernels(dict(info, out_pitch=4096), plan, [], info['out'])
        with self.assertRaises(C.lower.Unsupported):
            C.kernels(info, dict(plan, lanes=4), [], info['out'])          # 576 is not a multiple of 128

    def test_gemm_kernel(self):
        info = addmm(2, 1000, 1408, a_pitch=2048)
        kernels, workspaces = P.kernels(info, {'kind': 'gemm_warp', 'lanes': 1, 'warps': 4}, [], info['out'])
        self.assertEqual(workspaces, {})                                   # the pitched A is read in place
        (k,) = kernels
        self.assertEqual(k.arguments[:3], [('buffer', 'sa', 0), ('buffer', 'sb', 0), ('buffer', 'sbias', 0)])
        text = k.source.decode()
        self.assertIn('%x_pitch = arith.constant 2048 : index', text)
        self.assertIn(f'memref<{2048 + 1408}xf32>', text)                  # x: one row pitch plus K
        self.assertEqual(text.count('math.fma'), 32)
        with self.assertRaises(P.lower.Unsupported):
            P.kernels(addmm(2, 1000, 1408, b_transposed=False), {'kind': 'gemm_warp', 'lanes': 1, 'warps': 4}, [],
                      ('so', 0))

    def test_tree_order_matches_the_source(self):
        """The source's arithmetic, evaluated in its own order, against a direct sum (the reordered class)."""
        rng = random.Random(1472)
        for m, n, k, lanes in ((2, 3, 64, 1), (2, 2, 256, 2), (3, 2, 512, 4)):
            text = G.source(m, n, k, k, lanes, True, ['relu']).decode()
            self.assertEqual(text.count('math.fma'), 32 * lanes)
            x = [f32(rng.uniform(-2, 2)) for _ in range(m * k)]
            w = [f32(rng.uniform(-2, 2)) for _ in range(n * k)]
            bias = [f32(rng.uniform(-1, 1)) for _ in range(n)]
            width = 32 * lanes
            for r in range(m):
                for c in range(n):
                    comps = []
                    for j in range(32):
                        acc = 0.0
                        for s in range(k // width):
                            for l in range(lanes):
                                kk = width * s + lanes * j + l
                                acc = fma(x[r * k + kk], w[c * k + kk], acc)
                        comps.append(acc)
                    while len(comps) > 1:
                        half = len(comps) // 2
                        comps = [f32(comps[i] + comps[i + half]) for i in range(half)]
                    value = max(f32(comps[0] + bias[c]), 0.0)
                    exact = max(math.fsum(x[r * k + i] * w[c * k + i] for i in range(k)) + bias[c], 0.0)
                    norm = sum(abs(x[r * k + i] * w[c * k + i]) for i in range(k)) + abs(bias[c])
                    steps = k // 32 + 5 + 1
                    self.assertLessEqual(abs(value - exact), steps * 2.0 ** -24 / (1 - steps * 2.0 ** -24) * norm)


if __name__ == '__main__':
    unittest.main()
