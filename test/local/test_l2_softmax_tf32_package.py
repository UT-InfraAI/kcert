"""CPU checks of the #49 combined channel-softmax schedule (#532): the unroll hints and the unchanged source."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))


class L2SoftmaxTf32Package(unittest.TestCase):
    def test_49_combined_stage_hints_both_folds(self):
        from bench.kernelbench.l2.l2_49 import workload
        hinted = workload.spec(fused=True, softmax_unroll=64, stats_block=256, phase_staged=True, grid=323)
        plain = workload.spec(fused=True, stats_block=256, phase_staged=True, grid=323)
        self.assertEqual([s.name for s in hinted.stages], ['conv', 'softmax_finish'])
        stage, reference = hinted.stages[1], plain.stages[1]
        self.assertEqual(stage.source, reference.source)
        self.assertEqual([step[0] for step in stage.steps],
                         ['loop.unroll_hint', 'loop.unroll_hint', 'loop.map_output_folds_tiled'])
        self.assertEqual([step[2] for step in stage.steps[:2]], [[64], [64]])
        self.assertEqual(stage.steps[2], reference.steps[0])
        self.assertEqual(stage.steps[2][2], [16, 256, 512])
        self.assertNotIn('maxima', [a.name for a in hinted.allocations])

    def test_38_constant_shift_drops_the_maximum_folds(self):
        """#542: the shift is the constant word 1; the sum and normalization chains change only in the shift."""
        from bench.kernelbench.l2.l2_38 import workload
        kw = dict(phase_staged=True, grid=323, pool_block=256, finish_block=512, finish_grid=65535)
        shifted = workload.spec(constant_shift=True, finish_vectorize=True, **kw)
        default = workload.spec(**kw)
        self.assertEqual([s.name for s in shifted.stages], ['pool', 'conv', 'rowsum_partial', 'rowsum_final', 'normalize'])
        self.assertEqual([s.name for s in default.stages][:4], ['pool', 'conv', 'rowmax_partial', 'rowmax_final'])
        self.assertNotIn('rowmax', [a.name for a in shifted.allocations])
        self.assertEqual(set(shifted.full), {'rows_pool', 'rows', 'rowsum_partial_outer', 'rowsum_final_outer', 'count'})
        for stage in shifted.stages[2], shifted.stages[4]:
            text = stage.source.decode()
            self.assertNotIn('rowmax', text)
            self.assertIn('arith.subf %v9, %f3f800000 : f32', text)
        self.assertEqual(shifted.stages[4].steps, [('loop.parallelize', [6], [65535, 512], []),
                                                   ('loop.vectorize', [13], [4], [])])
        self.assertEqual(shifted.stages[3].source, default.stages[5].source)
        values = workload.activities(shifted)
        self.assertTrue(all(shifted.consistent(v) for v in values))


if __name__ == '__main__':
    unittest.main()
