"""CPU checks of the #1523 bmm_tn_single route of the Level 3 tuner (bench/kernelbench/l3/family_bmm.py).

On the a100@v0 tf32 track, a narrow-N NN bmm (N < 64 or 128 dividing the stacked rows, A row-major; L3 #31's attention
P.V: P [8, 16384, 16384] . V [8, 16384, 32]) is offered as the single-pass TF32 GEMM of its transpose: per batch
C'[b] = X'[b] . A[b]^T with X' the stacked copies of B[b]^T (contraction.tf32_mma_gemm, TN; plain or split-K with the
bias-free slice reduce), then C[b] = C'[b][:N]^T. Nowhere else: not on the strict track, not off a100@v0, not for a
TN source or a wide N. No CUDA import, build or execution; the compiler admits the kernels (A100 slot, #1523 notes).
"""
from __future__ import annotations

from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import family_bmm as B  # noqa: E402
import lower  # noqa: E402
import premise_check  # noqa: E402
from bench.common import target as bench_target  # noqa: E402

KIND = 'bmm_tn_single'


def profile(name):
    return mock.patch.multiple(bench_target, PROFILE=name)


def bmm_info(batches, m, n, k, b_transposed=False):
    notes = {'op': 'bmm', 'batches': batches, 'm': batches * m, 'n': n, 'k': k,
             'batch_rows': m if batches > 1 else 0, 'b_transposed': b_transposed}
    return B.make_info(notes, {'a': ('sa', 0), 'b': ('sb', 0), 'out': ('sc', 0)})


def pv_info():
    b, m, n, k = 8, 16384, 32, 16384
    pv = bmm_info(b, m, n, k)
    pv['per_batch'] = True
    # V as the attention heads leave the projection: [B, K, N] at strides [N, B * N, 1] (#31's stage 8)
    pv['pack'] = {'b': {'shape': [b, k, n], 'stride': [n, b * n, 1]}}
    return pv


def tn(info, tf32=True, plan=None):
    return [p for p in B.moves(info, plan or B.baseline(info), tf32) if p['kind'] == KIND]


def pointwise_index(kernel, i):
    """The word lower.pointwise's single input loads for output word i (its index lines evaluated)."""
    (_, lines, index), = [entry[:3] for entry in kernel.pointwise['inputs']]
    env = {'%i': i, '%zero': 0}
    ops = {'addi': lambda a, b: a + b, 'muli': lambda a, b: a * b, 'divui': lambda a, b: a // b,
           'remui': lambda a, b: a % b}
    value = lambda t: int(t[2:]) if t.startswith('%c') and t[2:].isdigit() else env[t]
    for line in lines:
        name, rest = line.split(' = arith.')
        op, operands = rest.split(' ', 1)
        a, b = (x.strip() for x in operands.split(':')[0].split(','))
        env[name] = ops[op](value(a), value(b))
    return value(index) if index != '%i' else i


START = [{'kind': KIND, 'rows': 128, 'slices': 1, 'grid': 128},
         {'kind': KIND, 'rows': 128, 'slices': 4, 'grid': 512, 'schedule': 'tile-setup', 'reduce': [4, 256]},
         {'kind': KIND, 'rows': 64, 'slices': 1, 'grid': 256, 'schedule': 'small-64x64w2'}]


class Offers(unittest.TestCase):
    def test_offered_on_31_pv(self):
        pv = pv_info()
        with profile('a100@v0'):
            self.assertEqual(tn(pv, plan={'kind': 'bmm_folds', 'block': 64}), START)
            self.assertEqual(tn(pv, tf32=False), [])                              # the strict track
        with profile('h100@v0'):
            self.assertEqual(tn(pv), [])                                           # an sm_80 route
        self.assertEqual(B.numerics(START[0]), 'tf32')

    def test_not_offered(self):
        with profile('a100@v0'):
            self.assertEqual(tn(bmm_info(8, 512, 128, 512)), [])                   # N = 128: bmm_single serves it
            self.assertEqual(tn(bmm_info(16, 512, 48, 512)), [])                   # 64 % 48 != 0
            self.assertEqual(tn(bmm_info(16, 512, 32, 96, True)), [])              # a TN source
            packed_a = dict(pv_info(), pack={'a': {'shape': [8, 16384, 16384], 'stride': [16384, 8 * 16384, 1]}})
            self.assertEqual(tn(packed_a), [])                                     # A not row-major

    def test_moves_from_a_tn_single_plan(self):
        pv = pv_info()
        with profile('a100@v0'):
            s1 = tn(pv, plan=START[0])
            s4 = tn(pv, plan=START[1])
            small = tn(pv, plan=START[2])
        self.assertIn(dict(START[0], grid=108), s1)
        self.assertIn({'kind': KIND, 'rows': 128, 'slices': 2, 'grid': 256, 'reduce': [2, 256]}, s1)
        self.assertNotIn(START[0], s1)
        self.assertIn({'kind': KIND, 'rows': 128, 'slices': 4, 'grid': 512, 'reduce': [4, 256]}, s4)   # no tile-setup
        self.assertIn(dict(START[1], reduce=[2, 256]), s4)
        self.assertIn(dict(START[1], reduce=[4, 512]), s4)
        self.assertIn({'kind': KIND, 'rows': 64, 'slices': 2, 'grid': 512, 'schedule': 'small-64x64w2',
                       'reduce': [2, 256]}, small)
        self.assertIn(dict(START[2], grid=216), small)
        for plan in s1 + s4 + small:                                               # every move is admissible
            self.assertTrue(B.tn_single_valid(pv, plan['rows'], plan['slices'], plan.get('schedule')), plan)


class Kernels(unittest.TestCase):
    def test_plain(self):
        """pack (R / N stacked copies of B[b]^T at B's own strides), one plain TN contraction.tf32_mma_gemm per batch
        into C' [B, R, M], and the transposed copy of C'[b][:N] into the output; the premise check reads the GEMM
        operand views (the packed copies and A[b])."""
        b, m, n, k = 8, 16384, 32, 16384
        pv = pv_info()
        with profile('a100@v0'):
            kernels, workspaces = B.kernels(pv, START[0], [], pv['out'])
        pack, *gemms, back = kernels
        x, c = f'ws:bmm-tns-x:{b * 128 * k}', f'ws:bmm-tns-c:{b * 128 * m}'
        self.assertEqual(workspaces, {x: b * 128 * k, c: b * 128 * m})
        self.assertEqual(len(gemms), b)
        for q, g in enumerate(gemms):
            self.assertEqual(g.policy, B.TF32_POLICY)
            self.assertEqual(g.steps, [('contraction.tf32_mma_gemm', [], [128], [])])
            self.assertEqual(g.arguments, [('buffer', x, q * 128 * k), ('buffer', 'sa', q * m * k), ('buffer', c, q * 128 * m),
                                           ('integer', 128), ('integer', m), ('integer', k)])
            views = premise_check.premised_views(g)
            self.assertEqual([(v['storage'], v['offset'], v['extent']) for v in views],
                             [(x, q * 128 * k, 128 * k), ('sa', q * m * k, m * k)])
        self.assertEqual(len({g.key() for g in gemms}), 1)                        # one build for the eight batches
        self.assertEqual(pack.arguments[:2], [('buffer', 'sb', 0), ('buffer', x, 0)])
        self.assertEqual(back.arguments[:2], [('buffer', c, 0), ('buffer', 'sc', 0)])
        for bb, r, kk in ((0, 0, 0), (3, 37, 5), (7, 127, k - 1), (5, 64, 1234)):
            self.assertEqual(pointwise_index(pack, (bb * 128 + r) * k + kk), n * bb + b * n * kk + r % n)
        for bb, i, j in ((0, 0, 0), (2, 77, 31), (7, m - 1, 5)):
            self.assertEqual(pointwise_index(back, (bb * m + i) * n + j), bb * 128 * m + j * m + i)

    def test_split_k_and_small(self):
        b, m, n, k = 8, 16384, 32, 16384
        pv = pv_info()
        with profile('a100@v0'):
            split, ws_split = B.kernels(pv, START[1], [], pv['out'])
            small, ws_small = B.kernels(pv, START[2], [], pv['out'])
        x, c, w = f'ws:bmm-tns-x:{b * 128 * k}', f'ws:bmm-tns-c:{b * 128 * m}', f'ws:bmm-tns-w:{4 * 128 * m}'
        self.assertEqual(ws_split, {x: b * 128 * k, c: b * 128 * m, w: 4 * 128 * m})
        body = split[1:-1]
        self.assertEqual(len(body), 2 * b)
        for q in range(b):
            gemm, reduce = body[2 * q], body[2 * q + 1]
            self.assertEqual(gemm.steps, [('contraction.tf32_mma_gemm', [], [512], ['tile-setup'])])
            self.assertEqual(gemm.arguments[:3], [('buffer', x, q * 128 * k), ('buffer', 'sa', q * m * k), ('buffer', w, 0)])
            self.assertEqual(gemm.arguments[3:], [('integer', 4 * 128), ('integer', m), ('integer', k // 4)])
            self.assertEqual(reduce.arguments, [('buffer', w, 0), ('buffer', c, q * 128 * m), ('integer', 128)])
            self.assertEqual(reduce.steps[-1], ('loop.map_output_folds', [7], [128 * m // 256, 256], []))
            self.assertNotIn(b'%bias', reduce.source)                             # the bias-free reduce
        x64, c64 = f'ws:bmm-tns-x:{b * 64 * k}', f'ws:bmm-tns-c:{b * 64 * m}'
        self.assertEqual(ws_small, {x64: b * 64 * k, c64: b * 64 * m})
        self.assertEqual(small[1].steps, [('contraction.tf32_mma_gemm', [], [256], ['small-64x64w2'])])
        self.assertEqual(small[1].arguments[3:], [('integer', 64), ('integer', m), ('integer', k)])
        for bb, i, j in ((0, 0, 0), (7, m - 1, 31)):
            self.assertEqual(pointwise_index(small[-1], (bb * m + i) * n + j), bb * 64 * m + j * m + i)
        with profile('a100@v0'):
            with self.assertRaises(lower.Unsupported):                             # 64 rows need the small tile
                B.kernels(pv, {'kind': KIND, 'rows': 64, 'slices': 1, 'grid': 256}, [], pv['out'])
            with self.assertRaises(lower.Unsupported):                             # tile-setup needs S > 1
                B.kernels(pv, dict(START[0], schedule='tile-setup'), [], pv['out'])


if __name__ == '__main__':
    unittest.main()
