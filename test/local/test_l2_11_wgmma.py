"""L2 #11's wgmma route (bench/problems/kernelbench_l2_11_19/wgmma.py, problem=11), spec construction only (no GPU,
no compiler).

- the stages are the registered prelayout mapping's weight stage (named `prelayout`), the wgmma conv prefix's
  transpose and weight stages (the weight stage reading `packed_w`), the wgmma conv writing `y`, and #11's own later
  stages (BatchNorm moments / combine / stats, pool, GroupNorm), unchanged;
- the allocations are #11's prelayout allocations plus `nhwc` and `krsc`; the scalars gain `pixels`;
- the conv stage requests contraction.tf32_wgmma with the grid, and the premised / pingpong strings under the flags;
- #19's spec is unchanged by the generalization.
"""
import argparse
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l2.l2_11_19 import workload as W, wgmma as M  # noqa: E402
from bench.kernelbench.l2.common import wgmma_conv as WC  # noqa: E402

FLAGS = (WC.PREMISED_ENV, WC.PINGPONG_ENV, WC.GUARD_WARPS_ENV, WC.GUARD_WARPS_ENV.replace('GUARD_WARPS', 'CONV3D'))
LATER = ['bn_moments', 'bn_combine', 'bn_stats', 'pool', 'gn_moments', 'gn_combine', 'gn_stats', 'out']
LATER19 = ['gn_shift', 'gn_moments', 'gn_combine', 'gn_stats', 'out']


def stage_key(s):
    return (s.name, s.source, s.contract, s.bindings, s.steps, s.marker, s.policy, s.producers)


class Wgmma11(unittest.TestCase):
    def setUp(self):
        self.saved = {k: os.environ.pop(k, None) for k in FLAGS}

    def tearDown(self):
        for k, v in self.saved.items():
            os.environ.pop(k, None)
            if v is not None:
                os.environ[k] = v

    def test_direct_conv_is_an_im2col_shape(self):
        s = M.spec(problem=11)
        d = s.direct
        self.assertEqual((d.ic, d.oc, d.kernel, d.padding, d.spatial, d.out), (64, 128, (5, 5), (3, 3), (32, 32), (34, 34)))
        self.assertTrue(WC.im2col_shape(d))
        self.assertEqual(WC.conv_strings(d), ['conv'])

    def test_stages_and_bindings(self):
        base = W.spec(11, mapping='prelayout')
        self.assertEqual([x.name for x in base.stages], ['weight', 'conv'] + LATER)
        s = M.spec(problem=11)
        self.assertEqual([x.name for x in s.stages], ['prelayout', 'transpose', 'weight', 'conv'] + LATER)
        pre, transpose, weight, conv = s.stages[:4]
        self.assertEqual(stage_key(pre)[1:3], stage_key(base.stages[0])[1:3])
        self.assertIn(b'@weight_prelayout', pre.source)
        self.assertEqual(pre.bindings, ['w', 'packed_w'])
        self.assertEqual(transpose.bindings, ['x', 'nhwc', ('scalar', 'pixels')])
        self.assertEqual(weight.bindings, ['packed_w', 'krsc'])
        self.assertEqual(conv.bindings, ['nhwc', 'krsc', 'y', ('scalar', 'rows')])
        self.assertEqual(conv.producers, [{'stage': 1}, {'stage': 2}, None, None])
        self.assertEqual(conv.marker, WC.MARKER)
        for a, b in zip(s.stages[4:], base.stages[2:]):
            self.assertEqual(stage_key(a), stage_key(b))
        self.assertEqual([x.bindings for x in s.stages if x.name == 'bn_stats'][0][4:6], ['rm', 'rv'])
        self.assertFalse(WC.proved_prefix(s.stages))   # the guarded kernel needs no premise proof

    def test_geometry_and_allocations(self):
        base, s = W.spec(11, mapping='prelayout'), M.spec(problem=11)
        g = s.geometry
        self.assertEqual((g.batches, g.ic, g.oc, g.spatial, g.out), (512, 64, 128, (32, 32), (34, 34)))
        names = [a.name for a in s.allocations]
        self.assertEqual(names[:12], ['x', 'w', 'conv_bias', 'bn_gamma', 'bn_beta', 'rm', 'rv', 'gamma', 'beta',
                                      'packed_w', 'nhwc', 'krsc'])
        sizes = {a.name: a.elements for a in s.allocations}
        self.assertEqual((sizes['nhwc'], sizes['krsc']), (g.inputs, g.weights))
        self.assertEqual(sizes['y'], g.rows * g.out_plane)
        self.assertEqual({a.name: a.elements for a in base.allocations},
                         {k: v for k, v in sizes.items() if k not in ('nhwc', 'krsc')})
        for name in ('new_rm', 'new_rv', 'bn_mean', 'bn_denom'):
            self.assertEqual(sizes[name], g.oc)
        self.assertEqual([n for n, _ in s.scalars], [n for n, _ in base.scalars] + ['pixels'])

    def test_active_rows(self):
        s = M.spec(problem=11)
        g = s.geometry
        self.assertEqual(s.full, dict(rows=g.rows, gn_groups=4096, activated_count=g.rows * 17 * 17,
                                      count=g.rows * 17 * 17, bn_groups=128, pixels=512 * 32 * 32))
        full, partial, empty = M.activities(s)
        self.assertEqual(full, s.full)
        # #11 keeps every conv row active (BatchNorm sees the whole batch); only the GroupNorm count is short
        self.assertEqual(partial, dict(full, count=129 * 17 * 17 - 1))
        self.assertEqual((partial['rows'], partial['pixels']), (g.rows, 512 * 32 * 32))
        self.assertEqual(empty, {n: 0 for n in s.full})
        self.assertTrue(all(s.consistent(v) for v in (full, partial, empty)))
        self.assertFalse(s.consistent(dict(full, pixels=32 * 32)))
        self.assertEqual(M.active_words(s, 'nhwc', full), 512 * 32 * 32 * g.ic)
        self.assertEqual(M.active_words(s, 'krsc', full), g.weights)
        self.assertEqual(M.active_words(s, 'y', full), g.rows * g.out_plane)
        self.assertEqual(M.active_words(s, 'packed_w', full), g.weights)
        self.assertEqual(M.active_words(s, 'new_rm', full), g.oc)
        self.assertEqual(M.active_words(s, 'out', full), full['count'])

    def test_conv_request(self):
        s = M.spec(problem=11)
        self.assertEqual(s.stages[3].steps, [('contraction.tf32_wgmma', [], [132], ['conv'])])
        self.assertEqual(M.spec(problem=11, grid=264).stages[3].steps, [('contraction.tf32_wgmma', [], [264], ['conv'])])
        self.assertEqual((s.wgmma, s.grid, s.problem, s.mapping), (132, 132, 11, 'wgmma'))
        os.environ[WC.PREMISED_ENV] = '1'
        p = M.spec(problem=11, grid=264)
        self.assertEqual(p.stages[3].steps, [('contraction.tf32_wgmma', [], [264], ['conv-premised'])])
        self.assertTrue(WC.premised_stage(p.stages))
        self.assertEqual(p.stages[2].bindings[:2], ['packed_w', 'krsc'])
        self.assertIn(b'@to_nhwc', p.stages[2].source)
        self.assertTrue(WC.proved_prefix(p.stages))
        os.environ[WC.PINGPONG_ENV] = '1'
        self.assertEqual(M.spec(problem=11).stages[3].steps, [('contraction.tf32_wgmma', [], [132], ['conv-pingpong'])])

    def test_fused_is_refused_and_unknown_problem(self):
        with self.assertRaises(ValueError):
            M.spec(problem=11, fused=True)
        with self.assertRaises(ValueError):
            M.spec(problem=1)

    def test_19_unchanged(self):
        s, default = M.spec(problem=19), M.spec()
        self.assertEqual([x.name for x in s.stages], ['prelayout', 'transpose', 'weight', 'conv'] + LATER19)
        self.assertEqual([stage_key(a) for a in s.stages], [stage_key(a) for a in default.stages])
        self.assertEqual(s.problem, 19)
        self.assertEqual(M.PROBLEM, 19)
        self.assertEqual([(a.name, a.elements) for a in s.allocations], [(a.name, a.elements) for a in default.allocations])
        self.assertEqual(s.stages[3].steps, [('contraction.tf32_wgmma', [], [132], ['conv'])])


if __name__ == '__main__':
    unittest.main()
