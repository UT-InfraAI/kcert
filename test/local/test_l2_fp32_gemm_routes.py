"""CPU checks of the opt-in strict-FP32 GEMM routes of the split-TF32 Level 2 GEMM runners
(#29/#81/#95 activation_gemm, #37/#88/#94 gemm_groupnorm, #66 dropout66; kernelbench_l2_common/fp32_route.py).

- Without the flag every runner builds the pipeline it built before (stage names, requests, policies pinned here).
- With `--fp32-tile` the GEMM (and any split-K partials/join) is the single exact `contraction.ordered_fp32_tiles`
  stage with that tile; every later stage is unchanged, and the pipeline has no split-TF32 stage or split-K buffer.
- The flag parsing rejects the split-route options it contradicts.
No GPU and no compiler are needed.
"""
import argparse
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l2.l2_activation_gemm import workload as A  # noqa: E402
from bench.kernelbench.l2.common import fp32_route  # noqa: E402
from bench.kernelbench.l2.l2_gemm_groupnorm import workload as G  # noqa: E402

TILE = (128, 128, 8, 64, 64, 4, 2)
SPLIT = ('contraction.split_tf32_mma', [], [216], [])
ORDERED = ('contraction.ordered_fp32_tiles', [], list(TILE), [])


def plan(spec):
    return [(s.name, [tuple(r) for r in s.steps], s.policy) for s in spec.stages]


def rest(spec):
    return plan(spec)[1:]


class Default(unittest.TestCase):
    """The no-flag pipelines: unchanged."""

    def test_activation_default(self):
        for p in (29, 81, 95):
            s = A.spec(p)
            self.assertEqual([x.name for x in s.stages], ['gemm', 'epilogue'])
            self.assertEqual(plan(s)[0], ('gemm', [SPLIT], 'a100-tf32-mma/v1'))
            name, (request,), policy = plan(s)[1]
            self.assertEqual((name, request[0], request[2], policy), ('epilogue', 'loop.parallelize', [32768, 256], 'exact'))
            self.assertTrue(s.split)

    def test_groupnorm_default(self):
        tail = ['pre', 'stats', 'out']
        s = G.spec(37)           # one split-TF32 GEMM stage
        self.assertEqual([x.name for x in s.stages], ['gemm'] + tail)
        self.assertEqual(plan(s)[0], ('gemm', [SPLIT], 'a100-tf32-mma/v1'))


class Fp32(unittest.TestCase):
    def test_activation(self):
        for p in (29, 81, 95):
            s, default = A.spec(p, split_grid=0, tile=TILE), A.spec(p)
            self.assertEqual([x.name for x in s.stages], ['gemm', 'epilogue'])
            self.assertEqual(plan(s)[0], ('gemm', [ORDERED], 'exact'))
            self.assertEqual(rest(s), rest(default))
            self.assertFalse(s.split)
            self.assertEqual([a.name for a in s.allocations], [a.name for a in default.allocations])

    def test_groupnorm(self):
        s, default = G.spec(37, split_grid=0, tile=TILE), G.spec(37, slices=1)
        names = [x.name for x in s.stages]
        self.assertEqual(names, ['gemm', 'pre', 'stats', 'out'])
        self.assertEqual(plan(s)[0], ('gemm', [ORDERED], 'exact'))
        self.assertEqual(rest(s), rest(default))
        self.assertIsNone(s.split_k)
        self.assertNotIn('partials', [a.name for a in s.allocations])
        self.assertFalse(s.split)
        with self.assertRaises(ValueError):          # split-K needs the split-TF32 mapping
            G.spec(88, split_grid=0, tile=TILE, slices=4)


class Flags(unittest.TestCase):
    def parse(self, argv, **defaults):
        p = argparse.ArgumentParser()
        p.add_argument('--split-grid', type=int, default=216)
        p.add_argument('--slices', type=int)
        p.add_argument('--presplit-grid', type=int, default=0)
        p.add_argument('--tile', type=int, nargs=7)
        fp32_route.add_arguments(p)
        a = p.parse_args(argv)
        return p, a

    def resolve(self, argv):
        p, a = self.parse(argv)
        return fp32_route.resolve(p, a, (1, 2, 3, 4, 5, 6, 7), grid_default=216)

    def test_selection(self):
        self.assertIsNone(self.resolve([]))
        self.assertEqual(self.resolve(['--fp32']), (1, 2, 3, 4, 5, 6, 7))
        self.assertEqual(self.resolve(['--fp32-tile', *map(str, TILE)]), TILE)
        self.assertIsNone(self.resolve(['--split-grid', '0']))        # the older development spelling is unchanged

    def test_rejections(self):
        for argv in (['--fp32', '--split-grid', '108'], ['--fp32', '--presplit-grid', '114'], ['--fp32', '--slices', '4'],
                     ['--fp32', '--tile', *map(str, TILE)], ['--fp32-tile', '0', '1', '1', '1', '1', '1', '1']):
            with self.subTest(argv=argv), self.assertRaises(SystemExit):
                self.resolve(argv)
        self.assertEqual(self.resolve(['--fp32', '--split-grid', '216']), (1, 2, 3, 4, 5, 6, 7))
        self.assertEqual(self.resolve(['--fp32', '--slices', '1']), (1, 2, 3, 4, 5, 6, 7))


if __name__ == '__main__':
    unittest.main()
