"""CPU checks of the KernelBench L2 conv logsumexp packages #58, #42, #92 and #43 (#498): the stage lists and
bindings at the original shapes, the shape of the shared `channel_lse` and `flat_map` sources, the `_apply`
additions, and the #42 global-mean identity on small FP64 transposed convolutions. The original-shape, modeled and
native checks are the packages' own runners."""
from pathlib import Path
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l2.common import reductions, sources  # noqa: E402
from bench.kernelbench.l2.l2_lse_conv import stages  # noqa: E402

EXP = 'math.exp'
LOG = 'math.log'


class L2LseConvPackages(unittest.TestCase):
    def test_stage_lists(self):
        from bench.kernelbench.l2.l2_58 import workload as w58
        from bench.kernelbench.l2.l2_42 import workload as w42
        from bench.kernelbench.l2.l2_92 import workload as w92
        from bench.kernelbench.l2.l2_43 import workload as w43
        expect = {w58: ['conv', 'lse'], w42: ['partial', 'total', 'taps', 'mean', 'lse'],
                  w92: ['conv', 'shift', 'moments', 'combine', 'stats', 'residual', 'lse'], w43: ['conv', 'poolse']}
        for module, names in expect.items():
            spec = module.spec()
            self.assertEqual([s.name for s in spec.stages], names, module.PROBLEM)
            self.assertEqual(spec.allocations[-1].name, 'out')
            self.assertEqual(spec.allocations[0].name, 'x')
        self.assertEqual(w58.spec().allocations[-1].elements, 128 * 31 * 63 * 63)
        self.assertEqual(w42.spec().allocations[-1].elements, 16)
        self.assertEqual(w92.spec().allocations[-1].elements, 128 * 126 * 126)
        self.assertEqual(w43.spec().allocations[-1].elements, 4 * 16 * 64 * 64)
        self.assertEqual([s.name for s in w92.spec(split=False).stages][-1], 'lse')
        self.assertEqual(getattr(w43.spec().stages[0], 'policy', None), 'a100-tf32-mma/v1')
        # #544: the default requests the 32-bit index convolution and folds the pool into the logsumexp; the earlier
        # form remains available.
        self.assertEqual(w43.spec().stages[0].steps[0][0], 'contraction.tf32_window_narrow')
        self.assertEqual([s.name for s in w43.spec(narrow=False, fused=False).stages], ['conv', 'pool', 'lse'])
        self.assertEqual(w43.spec(narrow=False, fused=False).stages[0].steps[0][0], 'contraction.tf32_mma')
        poolse, info = w43.spec().stages[1], w43.spec().info['poolse']
        self.assertEqual(poolse.steps[:2], [('loop.unroll_hint', info['max_site'], [64], []),
                                            ('loop.unroll_hint', info['sum_site'], [64], [])])

    def test_92_lse_hints_both_folds(self):
        """#532: the default logsumexp schedule hints both 64-trip folds before the static output-fold mapping."""
        from bench.kernelbench.l2.l2_92 import workload
        spec = workload.spec()
        lse, info = spec.stages[-1], spec.info['lse']
        self.assertEqual(lse.steps[:2], [('loop.unroll_hint', info['max_site'], [64], []),
                                         ('loop.unroll_hint', info['sum_site'], [64], [])])
        self.assertEqual(lse.steps[2][0], 'loop.map_output_folds_tiled')
        self.assertEqual(spec.launches['lse'], [128, 128, 125])
        self.assertEqual(workload.spec(lse_unroll=0).stages[-1].source, lse.source)

    def test_92_partial_activity_reaches_the_output(self):
        from bench.kernelbench.l2.l2_92 import workload
        for split in (True, False):
            spec = workload.spec(batch=2, spatial=(10, 10), ic=2, oc=8, groups=2, split=split)
            full, partial, zero = workload.activities(spec)
            self.assertEqual(full, spec.full)
            self.assertEqual(partial['rows'], 9)
            self.assertEqual(partial['slices'], 2)
            self.assertEqual(partial['batches'], 1)
            if split:
                self.assertEqual(partial['count'], 8 * spec.geometry.out_plane)
            self.assertTrue(all(0 < partial[name] < full[name] for name in full))
            self.assertTrue(all(value == 0 for value in zero.values()))

    def test_channel_lse_source(self):
        text, views, info = reductions.channel_lse('t', rows=2, channels=3, plane=5, prologue=[('addf', 'c:b')],
                                                   epilogue=[('mulf', 'ten'), ('subf', 's:k')],
                                                   constants=[('ten', 10.0)])
        source = text.decode()
        self.assertEqual(source.count('iter_args'), 2)                 # the max fold, then the sum fold
        self.assertEqual(source.count(EXP), 1)
        self.assertEqual(source.count(LOG), 1)
        self.assertIn('fp32-exp-approx/v1', source)
        self.assertIn('fp32-log-approx/v1', source)
        self.assertEqual(source.count('memref.store'), 1)
        self.assertEqual(source.count('memref.load %b['), 2)           # the prologue is evaluated in both folds
        self.assertEqual([w for w, _ in views], [30, 3, 1, 10])
        self.assertEqual(info['scalar_views'], ['k'])
        self.assertEqual(info['max_site'][0], info['map_site'][0])
        with self.assertRaises(ValueError):
            reductions.channel_lse('t', rows=1, channels=2, plane=1, epilogue=[('addf', 'c:b')])

    def test_apply_additions(self):
        t = sources.Text(0)
        operands = {'zero': '%z', 'three': '%t', 'six': '%s'}
        value = sources._apply(t, [('save', 'v'), ('hardswish', ('zero', 'three', 'six')), ('addf', 'v'),
                                   ('relu', 'zero')], '%x', operands, 'p')
        text = t.text()
        self.assertEqual(text.count('arith.divf'), 1)
        self.assertEqual(text.count('arith.select'), 3)
        self.assertIn('%p2 = arith.addf %p1, %x : f32', text)       # the saved operand is the input word
        self.assertTrue(value.startswith('%p3'))

    def test_flat_map_source(self):
        text, views, info = stages.flat_map('m', words=24, plane=4, channels=3, ops=[('subf', 'g:mean'), ('mulf', 'c:w')],
                                            group_words=8)
        source = text.decode()
        self.assertIn('arith.divui %i, %group_words', source)
        self.assertEqual([w for w, _ in views], [24, 3, 3, 24])
        self.assertEqual(source.count('memref.store'), 1)

    def test_identity_42(self):
        """mean_p convT(x, W, cb) = cb + sum_ic (sum_taps W) (sum_hw x) / (n + k - 1)^2 (`l2l42_mean_identity`)."""
        rng = np.random.default_rng(42)
        for ic, oc, n, k in ((2, 3, 4, 3), (3, 2, 5, 2), (1, 1, 3, 4)):
            x = rng.random((ic, n, n))
            w = rng.standard_normal((ic, oc, k, k))
            cb = rng.standard_normal(oc)
            out = np.zeros((oc, n + k - 1, n + k - 1))
            for i in range(ic):
                for kh in range(k):
                    for kw in range(k):
                        out[:, kh:kh + n, kw:kw + n] += w[i, :, kh, kw, None, None] * x[i]
            out += cb[:, None, None]
            identity = cb + (w.sum(axis=(2, 3)) * x.sum(axis=(1, 2))[:, None]).sum(axis=0) / (n + k - 1) ** 2
            self.assertTrue(np.allclose(out.mean(axis=(1, 2)), identity, rtol=0, atol=1e-12))

    def test_package_files(self):
        self.assertTrue((ROOT / 'src/policies/kernelbench_l2_lse_conv/ChainPolicy.v').exists())
        for n in (58, 42, 92, 43):
            for name in ('README.md', 'workload.py'):
                self.assertTrue((ROOT / f'bench/kernelbench/l2/l2_{n}/{name}').exists(), (n, name))


if __name__ == '__main__':
    unittest.main()
