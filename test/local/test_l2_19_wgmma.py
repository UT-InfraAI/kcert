"""L2 #19's wgmma route (bench/problems/kernelbench_l2_11_19/wgmma.py), spec construction only (no GPU, no compiler).

- the stages are the registered prelayout mapping's weight stage (named `prelayout`), the wgmma conv prefix's
  transpose and weight stages (the weight stage reading `packed_w`), the wgmma conv writing `y`, and #19's own later
  stages, unchanged;
- the allocations are #19's plus `nhwc` and `krsc`; the scalars gain `pixels`;
- the conv stage requests contraction.tf32_wgmma with the grid, and the premised / pingpong strings under the flags;
- the activities keep the conv rows and pixel rows consistent;
- the runner's problem names the checked buffers and counts them over the activities.
"""
import argparse
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l2.l2_11_19 import workload as W19, wgmma as M  # noqa: E402
from bench.kernelbench.l2.common import wgmma_conv as WC  # noqa: E402

FLAGS = (WC.PREMISED_ENV, WC.PINGPONG_ENV, WC.GUARD_WARPS_ENV)
LATER = ['gn_shift', 'gn_moments', 'gn_combine', 'gn_stats', 'out']


def stage_key(s):
    return (s.name, s.source, s.contract, s.bindings, s.steps, s.marker, s.policy, s.producers)


class Wgmma19(unittest.TestCase):
    def setUp(self):
        self.saved = {k: os.environ.pop(k, None) for k in FLAGS}

    def tearDown(self):
        for k, v in self.saved.items():
            os.environ.pop(k, None)
            if v is not None:
                os.environ[k] = v

    def test_registered_stages(self):
        base = W19.spec(19)
        self.assertEqual([s.name for s in base.stages], ['weight', 'conv'] + LATER)
        self.assertEqual(base.stages[0].bindings, ['w', 'packed_w'])

    def test_stages_and_bindings(self):
        base, s = W19.spec(19), M.spec()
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
        self.assertEqual(conv.policy, WC.prefix(s.direct)[2].policy)
        for a, b in zip(s.stages[4:], base.stages[2:]):
            self.assertEqual(stage_key(a), stage_key(b))
        self.assertFalse(WC.proved_prefix(s.stages))   # the guarded kernel needs no premise proof

    def test_geometry_and_allocations(self):
        base, s = W19.spec(19), M.spec()
        g = s.geometry
        self.assertEqual((g.batches, g.ic, g.oc, g.spatial, g.out), (128, 64, 64, (256, 256), (258, 258)))
        self.assertEqual((s.direct.padding, s.direct.ic, s.direct.oc), ((2, 2), 64, 64))
        names = [a.name for a in s.allocations]
        self.assertEqual(names[:8], ['x', 'w', 'conv_bias', 'gamma', 'beta', 'packed_w', 'nhwc', 'krsc'])
        sizes = {a.name: a.elements for a in s.allocations}
        self.assertEqual((sizes['nhwc'], sizes['krsc']), (g.inputs, g.weights))
        self.assertEqual(sizes['y'], g.rows * g.out_plane)
        self.assertEqual({a.name: a.elements for a in base.allocations},
                         {k: v for k, v in sizes.items() if k not in ('nhwc', 'krsc')})
        self.assertEqual([n for n, _ in s.scalars], [n for n, _ in base.scalars] + ['pixels'])

    def test_active_rows(self):
        s = M.spec()
        g = s.geometry
        self.assertEqual(s.full, dict(rows=g.rows, gn_groups=1024, count=g.rows * g.out_plane,
                                      pixels=g.batches * 256 * 256))
        full, partial, empty = M.activities(s)
        self.assertEqual(full, s.full)
        self.assertEqual((partial['rows'], partial['pixels']), (65, 2 * 256 * 256))
        self.assertEqual(empty, {n: 0 for n in s.full})
        self.assertTrue(all(s.consistent(v) for v in (full, partial, empty)))
        self.assertFalse(s.consistent(dict(partial, pixels=256 * 256)))
        self.assertEqual(M.active_words(s, 'nhwc', partial), 2 * 256 * 256 * g.ic)
        self.assertEqual(M.active_words(s, 'krsc', partial), g.weights)
        self.assertEqual(M.active_words(s, 'y', partial), 65 * g.out_plane)
        self.assertEqual(M.active_words(s, 'packed_w', partial), g.weights)

    def test_conv_request(self):
        s = M.spec()
        self.assertEqual(s.stages[3].steps, [('contraction.tf32_wgmma', [], [132], ['conv'])])
        self.assertEqual(s.stages[2].bindings, ['packed_w', 'krsc'])
        self.assertEqual(M.spec(grid=264).stages[3].steps, [('contraction.tf32_wgmma', [], [264], ['conv'])])
        self.assertEqual((s.wgmma, s.grid), (132, 132))
        os.environ[WC.PREMISED_ENV] = '1'
        p = M.spec(grid=264)
        self.assertEqual(p.stages[3].steps, [('contraction.tf32_wgmma', [], [264], ['conv-premised'])])
        self.assertTrue(WC.premised_stage(p.stages))
        # the guard-free prefix's weight stage is the rounded transpose, still reading packed_w
        self.assertEqual(p.stages[2].bindings[:2], ['packed_w', 'krsc'])
        self.assertIn(b'@to_nhwc', p.stages[2].source)
        self.assertTrue(WC.proved_prefix(p.stages))
        os.environ[WC.PINGPONG_ENV] = '1'
        self.assertEqual(M.spec().stages[3].steps, [('contraction.tf32_wgmma', [], [132], ['conv-pingpong'])])


if __name__ == '__main__':
    unittest.main()
