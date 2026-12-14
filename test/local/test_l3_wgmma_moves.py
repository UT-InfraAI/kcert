"""CPU checks of the Hopper TF32 WGMMA moves of the Level 3 tuner (#1426, bench/kernelbench/l3).

On the h100@v0 bench profile the tf32 track offers the merged direct-RNE register-A WGMMA GEMM placement of #1384
(wgmma_rne: 'gemm_rne' for addmm, 'bmm_rne' for mm/bmm, 'conv_1x1_rne' for 1x1 convolutions) and the direct TF32
wgmma convolution ('conv_wgmma', conv-premised / conv-pingpong). On every other profile, on the strict track and
with KCERT_L3_WGMMA=0 nothing changes: the a100@v0 moves and kernels are exactly the ones without this module.
No CUDA import, build or execution; the compiler's admission is tested in test/compiler/test_l3_wgmma_source_api.py.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import family_bmm as B  # noqa: E402
import family_conv as F  # noqa: E402
import lower  # noqa: E402
import plans  # noqa: E402
import premise_check  # noqa: E402
import wgmma_rne  # noqa: E402

WGMMA_KINDS = {'gemm_rne', 'bmm_rne', 'bmm_tn_rne', 'conv_1x1_rne', 'conv_wgmma'}


def profile(name, wgmma='1', fp32='0'):
    """The bench profile seen by wgmma_rne.enabled() (bench.common.target.PROFILE) and KCERT_L3_WGMMA. The h100@v0
    strict FP32 moves of hopper_fp32 (#1425, KCERT_L3_HOPPER_FP32) are off here unless asked for: they are not WGMMA
    moves (test_l3_hopper_fp32.py covers them)."""
    return (mock.patch.multiple(wgmma_rne.bench_target, PROFILE=name),
            mock.patch.dict(os.environ, {'KCERT_L3_WGMMA': wgmma, 'KCERT_L3_HOPPER_FP32': fp32}))


class Profile:
    def __init__(self, name, wgmma='1', fp32='0'):
        self.patches = profile(name, wgmma, fp32)

    def __enter__(self):
        for p in self.patches:
            p.__enter__()

    def __exit__(self, *exc):
        for p in reversed(self.patches):
            p.__exit__(*exc)


def gemm_info(m, n, k, b_transposed=True):
    return {'family': 'gemm', 'm': m, 'n': n, 'k': k, 'b_transposed': b_transposed, 'a': ('sa', 0), 'b': ('sb', 0),
            'out': ('sc', 0), 'bias': ('sbias', 0), 'out_elements': m * n}


def bmm_info(batches, m, n, k, b_transposed=False):
    notes = {'op': 'bmm', 'batches': batches, 'm': batches * m, 'n': n, 'k': k,
             'batch_rows': m if batches > 1 else 0, 'b_transposed': b_transposed}
    return B.make_info(notes, {'a': ('sa', 0), 'b': ('sb', 0), 'out': ('sc', 0)})


def conv_info(ic, oc, kernel, padding, spatial=(56, 56)):
    g = F.Geometry(10, ic, oc, spatial, kernel, (1, 1), padding, (1, 1), 1, True)
    view = lambda s: {'storage': s, 'storage_offset': 0}
    return F.info_of(g, view('x'), view('w'), view('b'), view('o'))


GEMM = gemm_info(1024, 4096, 9216)                       # #5's first classifier layer (TN)
BASE = {'kind': 'gemm_tiles', 'tile': list(lower.GEMM_TILE)}
CONV3 = conv_info(96, 32, (3, 3), (1, 1))                # #14's dense-block convolutions
CONV1 = conv_info(480, 192, (1, 1), (0, 0))              # #6's 1x1 branch


def moves_of(info, plan, tf32):
    if info['family'] == 'gemm':
        return plans.plan_moves(info, plan, tf32=tf32)
    module = B if info['family'] == 'bmm' else F
    return module.moves(info, plan, tf32)


def pointwise_index(kernel, i):
    """The word lower.pointwise's single input loads for output word i: its index lines (arith addi/muli/divui/remui
    on %i, %zero and %cN constants) evaluated."""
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


def baseline_of(info):
    return plans.baseline(info) if info['family'] == 'gemm' else (B if info['family'] == 'bmm' else F).baseline(info)


CASES = [GEMM, gemm_info(65536, 3072, 768), gemm_info(1024, 1024, 1024, False), bmm_info(128, 512, 2048, 1024),
         bmm_info(1, 7840, 192, 384, True), CONV3, CONV1]


class A100Unchanged(unittest.TestCase):
    def test_no_wgmma_moves_off_h100(self):
        for name in ('a100@v0',):
            with Profile(name):
                self.assertFalse(wgmma_rne.enabled())
                for info in CASES:
                    for tf32 in (False, True):
                        kinds = {p['kind'] for p in moves_of(info, baseline_of(info), tf32)}
                        self.assertFalse(kinds & WGMMA_KINDS, (name, info['family'], tf32))

    def test_a100_moves_equal_the_disabled_moves(self):
        """On a100@v0 the moves are the ones of h100@v0 with the module switched off (the module only adds)."""
        for info in CASES:
            with Profile('a100@v0'):
                a100 = moves_of(info, baseline_of(info), True)
            with Profile('h100@v0', wgmma='0'):
                off = moves_of(info, baseline_of(info), True)
            with Profile('h100@v0'):
                on = moves_of(info, baseline_of(info), True)
            self.assertEqual(json.dumps(a100, sort_keys=True), json.dumps(off, sort_keys=True))
            self.assertEqual([p for p in on if p['kind'] not in WGMMA_KINDS], off)

    def test_a100_kernels_unchanged(self):
        """Every non-WGMMA plan lowers to the same kernels (sources, contracts, steps: Kernel.key) either way."""
        for info in (GEMM, CONV3, CONV1):
            with Profile('a100@v0'):
                candidates = [p for p in moves_of(info, baseline_of(info), True)][:12]
                keys_a = [[k.key() for k in plans.kernels(info, p, [], info['out'])[0]] for p in candidates]
            with Profile('h100@v0'):
                keys_h = [[k.key() for k in plans.kernels(info, p, [], info['out'])[0]] for p in candidates]
            self.assertEqual(keys_a, keys_h)


class H100Admission(unittest.TestCase):
    def test_gemm_rne_offered_on_the_tf32_track(self):
        with Profile('h100@v0'):
            self.assertTrue(wgmma_rne.enabled())
            tf32 = moves_of(GEMM, BASE, True)
            strict = moves_of(GEMM, BASE, False)
        self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first', 'block': 256}, tf32)
        self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'block': 256}, tf32)       # each selector set starts
        self.assertFalse({p['kind'] for p in strict} & WGMMA_KINDS)

    def test_gemm_rne_moves(self):
        start = {'kind': 'gemm_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first', 'block': 256}
        with Profile('h100@v0'):
            moves = [p for p in moves_of(GEMM, start, True) if p['kind'] == 'gemm_rne']
        self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'block': 256}, moves)          # without the selectors
        self.assertIn(dict(start, grid=132), moves)
        self.assertIn(dict(start, block=512), moves)
        self.assertNotIn(start, moves)

    def test_gemm_rne_kernels(self):
        plan = {'kind': 'gemm_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first', 'block': 256}
        with Profile('h100@v0'):
            kernels, workspaces = plans.kernels(GEMM, plan, ['relu'], GEMM['out'])
        gemm, reduce = kernels
        self.assertIsInstance(gemm, wgmma_rne.RneKernel)
        self.assertIs(gemm.builder, wgmma_rne.RneBuild)
        self.assertEqual(gemm.proposal, {'kind': 'direct-staged', 'producer': 0, 'grid': 128, 'k_unroll': 4,
                                         'raster': 'column-first'})
        self.assertEqual(plans.numerics(plan), 'tf32')
        (name, words), = workspaces.items()
        self.assertEqual(words, 1024 * 4096)
        self.assertEqual(gemm.arguments[:3], [('buffer', 'sa', 0), ('buffer', 'sb', 0), ('buffer', name, 0)])
        self.assertEqual(reduce.arguments[:3], [('buffer', name, 0), ('buffer', 'sc', 0), ('buffer', 'sbias', 0)])
        # the confirmation's premise check reads the two operand views (finite, |x| < 2^54, no subnormal)
        views = premise_check.premised_views(gemm)
        self.assertEqual([(v['storage'], v['extent'], v['kinds'], v['power']) for v in views],
                         [('sa', 1024 * 9216, ['finite-magnitude', 'no-subnormal'], 54),
                          ('sb', 4096 * 9216, ['finite-magnitude', 'no-subnormal'], 54)])
        other = plans.kernels(GEMM, dict(plan, grid=132), ['relu'], GEMM['out'])[0][0]
        self.assertNotEqual(gemm.key(), other.key())

    def test_six_stage_ring_only_at_its_geometries(self):
        """#1425 Wave C: the opt-in six-stage ring (`operand_stages: 6`) is offered for the TN shapes the printer's
        wd_rne_six_stageb admits (M = 128, N = K = 16384 or 32768) and nowhere else; it is a start of its own."""
        six = {'operand_stages': 6}
        with Profile('h100@v0'):
            for m, n, k in ((128, 16384, 16384), (128, 32768, 32768)):
                offered = wgmma_rne.plans_for(m, n, k, 'tn')
                self.assertEqual([p for p in offered if p.get('operand_stages')],
                                 [{'grid': g, **six} for g in wgmma_rne.GRIDS])
                starts = moves_of(gemm_info(m, n, k), BASE, True)
                self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'operand_stages': 6, 'block': 256}, starts)
                self.assertFalse([p for p in moves_of(gemm_info(m, n, k), BASE, False) if p['kind'] in WGMMA_KINDS])
            for m, n, k, layout in ((128, 8192, 16384, 'tn'), (128, 32768, 16384, 'tn'), (256, 16384, 16384, 'tn'),
                                    (1024, 9216, 4096, 'tn'), (128, 16384, 16384, 'nn')):
                self.assertFalse([p for p in wgmma_rne.plans_for(m, n, k, layout) if p.get('operand_stages')],
                                 (m, n, k, layout))
            self.assertFalse([p for p in wgmma_rne.plans_for(128, 16384, 16384, 'nn', batch_rows=64)
                              if p.get('operand_stages')])
        with Profile('a100@v0'):
            self.assertEqual(wgmma_rne.plans_for(128, 16384, 16384, 'tn'), [])

    def test_six_stage_ring_moves_and_kernel(self):
        info = gemm_info(128, 16384, 16384)
        plan = {'kind': 'gemm_rne', 'grid': 128, 'operand_stages': 6, 'block': 256}
        with Profile('h100@v0'):
            moves = [p for p in moves_of(info, plan, True) if p['kind'] == 'gemm_rne']
            gemm = plans.kernels(info, plan, ['relu'], info['out'])[0][0]
            plain = plans.kernels(info, {'kind': 'gemm_rne', 'grid': 128, 'block': 256}, ['relu'], info['out'])[0][0]
        self.assertIn(dict(plan, grid=132), moves)                  # the ring at the other grids
        self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'block': 256}, moves)        # back to the four-stage ring
        self.assertIn({'kind': 'gemm_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first', 'block': 256}, moves)
        self.assertIn(dict(plan, block=1024), moves)
        self.assertNotIn(plan, moves)
        self.assertFalse([p for p in moves if p.get('operand_stages') and 'raster' in p])     # never combined
        self.assertEqual(gemm.proposal, {'kind': 'direct-staged', 'producer': 0, 'grid': 128, 'operand_stages': 6})
        self.assertNotEqual(gemm.key(), plain.key())
        self.assertEqual(plain.proposal, {'kind': 'direct-staged', 'producer': 0, 'grid': 128})   # unchanged

    def test_nn_takes_register_a(self):
        info = gemm_info(1024, 1024, 1024, False)
        with Profile('h100@v0'):
            offered = wgmma_rne.plans_for(1024, 1024, 1024, 'nn')
            kernel = plans.kernels(info, {'kind': 'gemm_rne', **offered[0], 'block': 256}, [], info['out'])[0][0]
        self.assertTrue(all(p.get('k_unroll') == 4 for p in offered))
        self.assertEqual(kernel.proposal['operand_path'], 'register-a')

    def test_bmm_rne(self):
        batched = bmm_info(128, 512, 2048, 1024)            # #3's L1 form: batched NN
        with Profile('h100@v0'):
            moves = [p for p in moves_of(batched, B.baseline(batched), True) if p['kind'] == 'bmm_rne']
            kernel, = B.kernels(batched, moves[0], [], batched['out'])[0]
            transposed = bmm_info(16, 512, 512, 96, True)   # attention q k^T: batched TN, not in the placement
            none = [p for p in moves_of(transposed, B.baseline(transposed), True) if p['kind'] == 'bmm_rne']
        self.assertEqual(kernel.batch_rows, 512)
        self.assertEqual(kernel.proposal['operand_path'], 'register-a')
        self.assertEqual(none, [])
        self.assertEqual(B.numerics(moves[0]), 'tf32')

    def test_bmm_tn_rne_offers(self):
        """#1427: the transposed TN placement for a narrow-N NN bmm (#31's P.V), on the h100@v0 tf32 track only, at
        the TN selector sets of its (128, M, K) GEMM (the six-stage ring at 128 x 16384 x 16384)."""
        pv = bmm_info(8, 16384, 32, 16384)
        pv['per_batch'] = True
        with Profile('h100@v0'):
            tf32 = [p for p in moves_of(pv, B.baseline(pv), True) if p['kind'] == 'bmm_tn_rne']
            strict = [p for p in moves_of(pv, B.baseline(pv), False) if p['kind'] in WGMMA_KINDS]
            wide = [p for p in moves_of(bmm_info(8, 512, 128, 512), B.baseline(bmm_info(8, 512, 128, 512)), True)
                    if p['kind'] == 'bmm_tn_rne']
            odd = [p for p in moves_of(bmm_info(16, 512, 96, 512), B.baseline(bmm_info(16, 512, 96, 512)), True)
                   if p['kind'] == 'bmm_tn_rne']
            tn = [p for p in moves_of(bmm_info(16, 512, 32, 96, True), B.baseline(bmm_info(16, 512, 32, 96, True)),
                                      True) if p['kind'] == 'bmm_tn_rne']
            start = {'kind': 'bmm_tn_rne', 'grid': 128, 'operand_stages': 6}
            moves = [p for p in moves_of(pv, start, True) if p['kind'] == 'bmm_tn_rne']
        self.assertEqual(tf32, [{'kind': 'bmm_tn_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first'},
                                {'kind': 'bmm_tn_rne', 'grid': 128}, start])
        self.assertEqual((strict, wide, odd, tn), ([], [], [], []))     # strict; N = 128, 96 (128 % N); TN source
        self.assertIn(dict(start, grid=256), moves)
        self.assertIn({'kind': 'bmm_tn_rne', 'grid': 128}, moves)
        self.assertNotIn(start, moves)
        self.assertEqual(B.numerics(start), 'tf32')
        with Profile('a100@v0'):
            self.assertFalse([p for p in moves_of(pv, B.baseline(pv), True) if p['kind'] == 'bmm_tn_rne'])

    def test_bmm_tn_rne_kernels(self):
        """pack (128 / N stacked copies of B[b]^T, read at B's own strides), one TN placement per batch into C'
        [B, 128, M], and the transposed copy of C'[b][:N] into the output; the premise check reads the GEMM operand
        views (the packed copies and A[b])."""
        b, m, n, k = 8, 16384, 32, 16384
        pv = bmm_info(b, m, n, k)
        # V as the attention heads leave the projection: [B, K, N] at strides [N, B * 3 * N, 1] (packed for the
        # other plans; this one reads it in place)
        pv['pack'] = {'b': {'shape': [b, k, n], 'stride': [n, b * 3 * n, 1]}}
        plan = {'kind': 'bmm_tn_rne', 'grid': 128, 'operand_stages': 6}
        with Profile('h100@v0'):
            kernels, workspaces = B.kernels(pv, plan, [], pv['out'])
        pack, *gemms, back = kernels
        self.assertEqual(workspaces, {'ws:bmm-tn-x:%d' % (b * 128 * k): b * 128 * k,
                                      'ws:bmm-tn-c:%d' % (b * 128 * m): b * 128 * m})
        self.assertEqual(len(gemms), b)
        for q, g in enumerate(gemms):
            self.assertIsInstance(g, wgmma_rne.RneKernel)
            self.assertEqual((g.layout, g.batch_rows), ('tn', 0))
            self.assertEqual(g.proposal, {'kind': 'direct-staged', 'producer': 0, 'grid': 128, 'operand_stages': 6})
            self.assertEqual(g.notes['m'], 128)
            self.assertEqual((g.notes['n'], g.notes['k']), (m, k))
            self.assertEqual(g.arguments[:3], [('buffer', f'ws:bmm-tn-x:{b * 128 * k}', q * 128 * k),
                                               ('buffer', 'sa', q * m * k),
                                               ('buffer', f'ws:bmm-tn-c:{b * 128 * m}', q * 128 * m)])
            views = premise_check.premised_views(g)
            self.assertEqual([(v['storage'], v['offset'], v['extent']) for v in views],
                             [(f'ws:bmm-tn-x:{b * 128 * k}', q * 128 * k, 128 * k), ('sa', q * m * k, m * k)])
        self.assertEqual(pack.arguments[0], ('buffer', 'sb', 0))
        self.assertEqual(pack.arguments[1], ('buffer', f'ws:bmm-tn-x:{b * 128 * k}', 0))
        self.assertEqual(pack.notes['n'], b * 128 * k)
        self.assertEqual(back.arguments[:2], [('buffer', f'ws:bmm-tn-c:{b * 128 * m}', 0), ('buffer', 'sc', 0)])
        self.assertEqual(back.notes['n'], b * m * n)
        self.assertEqual(pack.source.count(b'memref.load'), 1)
        self.assertEqual(back.source.count(b'memref.load'), 1)
        # the copies' index maps (lower.pointwise's index lines, evaluated): X'[bb, r, kk] = V[bb, kk, r mod N] at
        # V's strides, and out[bb, i, j] = C'[bb, j, i]
        for bb, r, kk in ((0, 0, 0), (3, 37, 5), (7, 127, k - 1), (5, 64, 1234)):
            word = (bb * 128 + r) * k + kk
            self.assertEqual(pointwise_index(pack, word), n * bb + b * 3 * n * kk + r % n)
        for bb, i, j in ((0, 0, 0), (2, 77, 31), (7, m - 1, 5)):
            self.assertEqual(pointwise_index(back, (bb * m + i) * n + j), bb * 128 * m + j * m + i)
        with self.assertRaises(lower.Unsupported):
            B.kernels(bmm_info(8, 512, 96, 512), plan, [], ('sc', 0))
        with self.assertRaises(lower.Unsupported):
            B.kernels(dict(pv, pack={'a': {'shape': [b, m, k], 'stride': [k, b * k, 1]}}), plan, [], pv['out'])

    def test_conv_moves(self):
        with Profile('h100@v0'):
            three = {p['kind'] for p in moves_of(CONV3, F.baseline(CONV3), True)}
            one = {p['kind'] for p in moves_of(CONV1, F.baseline(CONV1), True)}
            strict = {p['kind'] for p in moves_of(CONV3, F.baseline(CONV3), False)}
        self.assertIn('conv_wgmma', three)
        self.assertNotIn('conv_1x1_rne', three)
        self.assertIn('conv_1x1_rne', one)
        self.assertIn('conv_wgmma', one)   # wide pointwise: OC tiles alongside the per-image RNE GEMM
        self.assertFalse(strict & WGMMA_KINDS)

    def test_conv_wgmma_kernels(self):
        plan = {'kind': 'conv_wgmma', 'variant': 'conv-premised', 'grid': 264, 'block': 256}
        with Profile('h100@v0'):
            kernels, workspaces = F.kernels(CONV3, plan, ['relu'], CONV3['out'])
        self.assertEqual([k.family for k in kernels], ['conv_wgmma_nhwc', 'conv_wgmma_krsc', 'conv_wgmma', 'conv_epilogue'])
        conv = kernels[2]
        self.assertEqual(conv.policy, F.TF32_POLICY)
        self.assertEqual(conv.steps, [('contraction.tf32_wgmma', [], [264], ['conv-premised'])])
        self.assertEqual(F.numerics(plan), 'tf32')
        self.assertEqual(sorted(workspaces.values()), sorted([CONV3['batch'] * 96 * 56 * 56, 32 * 96 * 9]))


class ConvWgmmaRequest(unittest.TestCase):
    """#1489: the conv stage is requested as the L2 study requests it, and a fallback emission is refused."""

    PLAN = {'kind': 'conv_wgmma', 'variant': 'conv-premised', 'grid': 264, 'block': 256}

    def conv_kernel(self, info=CONV3, plan=None):
        with Profile('h100@v0'):
            kernels, _ = F.kernels(info, plan or self.PLAN, ['relu'], info['out'])
        return [k for k in kernels if k.family == 'conv_wgmma'][0]

    def test_wide_tiles_share_packed_inputs_and_fuse_bias_relu(self):
        for oc, tile in ((192, 64), (256, 128), (384, 128), (512, 128), (1024, 128)):
            info = conv_info(128, oc, (3, 3), (1, 1))
            info['stride'] = [2, 3]
            info['bias'] = ('b', 17)
            g = F.Geometry.of(info)
            with Profile('h100@v0'):
                kernels, scratch = F.kernels(info, self.PLAN, ['relu'], info['out'])
            transpose, pack, *convs, gather = kernels
            self.assertEqual(len(convs), oc // tile)
            self.assertEqual(len({k.key() for k in convs}), 1)
            for j, k in enumerate(convs):
                oc0 = j * tile
                self.assertEqual(k.arguments[0], transpose.arguments[1])
                self.assertEqual(k.arguments[1], ('buffer', pack.arguments[1][1], oc0 * g.terms))
                self.assertEqual(k.arguments[2], ('buffer', 'b', 17 + oc0))
                self.assertEqual(k.arguments[3][2], oc0 * g.batch * g.plane)
                self.assertEqual(k.arguments[4], ('integer', g.batch * tile))
                self.assertIn(b' = arith.cmpf ole, %biased', k.source)
                self.assertIn(b'%conv_bias[%channel]', k.source)
            self.assertEqual(scratch[gather.arguments[0][1]], g.batch * g.oc * g.plane)
            self.assertIn(b'%dense_h = arith.muli %oh, %c112', gather.source)
            self.assertIn(b'%dense_w = arith.muli %ow, %c3', gather.source)
            self.assertEqual(gather.arguments[-1], ('integer', g.outputs))

    def test_native_stride_tiles_write_only_the_strided_plane(self):
        for stride in ((2, 2), (2, 4), (3, 1)):
            for oc in (64, 256):
                info = conv_info(128, oc, (3, 3), (1, 1))
                info['stride'] = list(stride)
                g = F.Geometry.of(info)
                with Profile('h100@v0'):
                    self.assertEqual(F.wgmma_conv_variants(g)[0], 'conv')
                    kernels, scratch = F.kernels(info, dict(self.PLAN, variant='conv'), ['relu'], info['out'])
                convs = [k for k in kernels if k.family == 'conv_wgmma']
                for j, k in enumerate(convs):
                    self.assertEqual(k.arguments[3][2], j * 128 * g.batch * g.out_plane)
                    self.assertIn(b'%conv_bias[%channel]', k.source)
                    self.assertEqual(k.steps, [('contraction.tf32_wgmma', [], [264], ['conv'])])
                if oc == 64:
                    self.assertEqual(kernels[-1].arguments[3][1:], info['out'])
                else:
                    gather = kernels[-1]
                    self.assertEqual(scratch[gather.arguments[0][1]], g.outputs)
                    self.assertNotIn(b'%dense_h', gather.source)

    def test_wide_weight_map_matches_the_32_word_staging_area(self):
        from runtime.launch.tensor_map import FIXED, SCHEMA, TensorMapRejected, described_maps
        weight = {**FIXED, 'argument': 1, 'view': 0, 'operand': 'W', 'rank': 3, 'layout': 'general',
                  'box': [32, 1, 256], 'element_strides': [1, 1, 1], 'swizzle': '128B', 'l2_promotion': '128B',
                  'shared_offset_bytes': 16384}
        desc = {'argument_abi': ['pointer', 'tensormap'], 'tensor_maps': {'schema': SCHEMA, 'maps': [weight]}}
        self.assertEqual(described_maps(desc), [weight])
        for changes in ({'shared_offset_bytes': 8192}, {'box': [16, 1, 256], 'swizzle': '64B'}):
            with self.assertRaises(TensorMapRejected):
                described_maps({**desc, 'tensor_maps': {'schema': SCHEMA, 'maps': [{**weight, **changes}]}})

    def test_explicit_native_channel_tiles(self):
        for oc, width in ((256, 256), (512, 256), (1024, 256), (384, 64)):
            info = conv_info(128, oc, (3, 3), (1, 1))
            info['bias'] = ('b', 17)
            for stride in ((1, 1), (2, 2)):
                info['stride'] = list(stride)
                g = F.Geometry.of(info)
                variant = 'conv' if width == 256 or stride != (1, 1) else 'conv-premised'
                plan = dict(self.PLAN, variant=variant, oc_tile=width)
                with Profile('h100@v0'):
                    kernels, _ = F.kernels(info, plan, ['relu'], info['out'])
                tiles = [k for k in kernels if k.family == 'conv_wgmma']
                self.assertEqual(len(tiles), oc // width)
                for i, k in enumerate(tiles):
                    self.assertEqual(k.notes['tile_oc'], width)
                    self.assertEqual(k.arguments[1][2], i * width * g.terms)
                    self.assertEqual(k.arguments[2][2], 17 + i * width)

    def test_request_is_the_l2_studys(self):
        from bench.kernelbench.l1.conv.conv_standard import nhwc, wgmma_conv, workload
        for variant in F.WGMMA_VARIANTS:
            for grid in F.WGMMA_GRIDS:
                conv = self.conv_kernel(plan=dict(self.PLAN, variant=variant, grid=grid))
                g = workload.Conv(10 * 32, 32, 96, (56, 56), (3, 3), (1, 1), (1, 1), (1, 1), False)
                self.assertEqual((conv.source, conv.contract, conv.witness), workload.fixture(nhwc.flattened(g)))
                self.assertEqual(conv.contract['schema'], 'kcert.source-contract/v1')
                self.assertEqual(conv.steps, [(wgmma_conv.PASS, [], [grid], [variant])])
                self.assertEqual(conv.policy, workload.POLICY)

    def test_premise_declared_to_the_confirmation_check(self):
        conv = self.conv_kernel()
        self.assertFalse(conv.premise_in_contract)
        self.assertEqual(conv.premise_values, [
            {'argument': a, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': 54} for a in (0, 1)] + [
            {'argument': a, 'kind': 'no-subnormal', 'format': 'f32'} for a in (0, 1)])
        views = premise_check.premised_views(conv)
        self.assertEqual([(v['argument'], v['storage'], v['kinds'], v['power']) for v in views], [
            (0, conv.arguments[0][1], ['finite-magnitude', 'no-subnormal'], 54),
            (1, conv.arguments[1][1], ['finite-magnitude', 'no-subnormal'], 54)])
        self.assertEqual([v['extent'] for v in views], [10 * 96 * 56 * 56, 32 * 96 * 9])

    def test_other_tf32_kernels_keep_the_premise_in_their_contract(self):
        with Profile('h100@v0'):
            kernels, _ = F.kernels(CONV3, {'kind': 'conv_tf32', 'pass': 'contraction.tf32_mma', 'grid': 432,
                                           'block': 128, 'chunk': 32}, [], CONV3['out'])
        premised = [k for k in kernels if k.policy == F.TF32_POLICY]
        self.assertTrue(premised)
        for k in premised:
            self.assertEqual(k.contract['schema'], 'kcert.source-contract/v2')
            self.assertTrue(k.premise_in_contract)
            self.assertEqual(k.premise_values, [])
            self.assertEqual(k.emission_requires, ())

    def test_emission_guard(self):
        import runner as R
        conv = self.conv_kernel()
        self.assertEqual(conv.emission_requires, F.WGMMA_CONV_EMISSION)
        generic = b'gpu.func @conv2d(...) kernel attributes {kcert.wgmma_split = 1 : i32} { scf.for ... }'
        with self.assertRaisesRegex(R.EmissionRefused, 'nvvm.wgmma.mma_async'):
            R.check_emission(conv, generic)
        with self.assertRaisesRegex(R.EmissionRefused, 'nvvm.cp.async.bulk.tensor'):
            R.check_emission(conv, b'nvvm.wgmma.mma_async // kcert.dynamic_smem_bytes = 99504')
        R.check_emission(conv, b' '.join(F.WGMMA_CONV_EMISSION))

    def test_tensor_map_caller(self):
        import engine
        conv = self.conv_kernel()
        abi = ['pointer', 'pointer', 'pointer', 'index64', 'tensormap', 'tensormap']
        values = [0x10000, 0x20000, 0x30000, conv.arguments[3][1]]
        caller, addresses = engine.tensor_map_caller(conv, abi, values)
        self.assertEqual(caller['arguments'], [{'allocation': 0, 'extent': 10 * 96 * 56 * 56},
                                               {'allocation': 1, 'extent': 32 * 96 * 9},
                                               {'allocation': 2, 'extent': 10 * 32 * 56 * 56},
                                               {'integer': conv.arguments[3][1]}])
        self.assertEqual(addresses, {0: 0x10000, 1: 0x20000, 2: 0x30000})
        self.assertEqual([a['size'] for a in caller['allocations']], [4 * 10 * 96 * 56 * 56, 4 * 32 * 96 * 9,
                                                                      4 * 10 * 32 * 56 * 56])
        with self.assertRaises(AssertionError):
            engine.tensor_map_caller(conv, abi[:4] + ['tensormap', 'pointer'], values)


if __name__ == '__main__':
    unittest.main()
