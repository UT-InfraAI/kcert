"""Level 3 tuner: the confirmation-time check of the declared TF32 value premise (premise_check.py, #1404).

CPU only. Every readable f32 buffer of a TF32 stage is declared (|x| < 2^54, no-subnormal) by lower.tf32_premised;
beam.py's confirmation launches the configuration one kernel at a time (engine.Executor.premise_checked_run) and
checks the declared view of every premised buffer argument just before its kernel. The tests cover the word test at
the boundaries (least normal, largest subnormal, 2^54 and its predecessor, signed zeros, infinities, NaN), the
views taken from a kernel's contract and memref types, the default premise of lower.py, and the checked run: the
kernels launch in order, a violating input raises after the run, and the check reads the words as they are when
the stage starts (an earlier kernel's output).
"""
import struct
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

try:
    import torch
except ImportError:                       # the tests need torch's CPU tensors only
    torch = None

if torch is not None:
    import engine  # noqa: E402
    import lower  # noqa: E402
    import premise_check as P  # noqa: E402


def word(bits):
    return struct.unpack('<f', struct.pack('<I', bits))[0]


SOURCE = b'''module attributes {gpu.container_module} {
  gpu.module @kernels {
    gpu.func @stage(%a: memref<8xf32>, %b: memref<4xf32>, %c: memref<8xf32>, %n: index) kernel {
      gpu.return
    }
  }
}
'''


def premised_kernel(family='tf32', arguments=None):
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': 0, 'readable': True, 'writable': False},
                            {'argument': 1, 'readable': True, 'writable': False},
                            {'argument': 2, 'readable': False, 'writable': True}]}
    return SimpleNamespace(family=family, notes={}, source=SOURCE,
                           contract=lower.tf32_premised(contract, SOURCE, 'a100-tf32-mma/v1'),
                           arguments=arguments or [('buffer', 'x', 0), ('buffer', 'w', 4), ('buffer', 'y', 0),
                                                   ('integer', 8)])


@unittest.skipIf(torch is None, 'torch is not installed')
class WordTest(unittest.TestCase):
    def check(self, values=(), bits=()):
        words = torch.tensor(list(values) + [word(b) for b in bits], dtype=torch.float32)
        return P.check_words(torch, words, power=54, no_subnormal=True)

    def test_in_range(self):
        r = self.check(values=[0.0, -0.0, 1.0, -3.5, 1e15], bits=[0x00800000, 0x80800000, 0x5A7FFFFF, 0xDA7FFFFF])
        self.assertEqual(P.violations(r), 0)
        self.assertIsNone(r['first'])
        self.assertEqual(r['max_abs'], word(0x5A7FFFFF))         # the largest float32 below 2^54

    def test_subnormal(self):
        r = self.check(values=[1.0], bits=[0x007FFFFF, 0x80000001, 0x00000001])
        self.assertEqual((r['subnormal'], r['magnitude'], r['nonfinite']), (3, 0, 0))
        self.assertEqual(r['first'], {'kind': 'subnormal', 'index': 1, 'bits': '0x007fffff'})

    def test_magnitude(self):
        r = self.check(values=[2.0 ** 54, -2.0 ** 60, 2.0 ** 53])
        self.assertEqual((r['magnitude'], r['subnormal'], r['nonfinite']), (2, 0, 0))

    def test_nonfinite(self):
        r = self.check(values=[float('inf'), float('-inf'), float('nan'), 1.0])
        self.assertEqual((r['nonfinite'], r['magnitude']), (3, 0))
        self.assertEqual(r['max_abs'], 1.0)

    def test_magnitude_only(self):
        words = torch.tensor([word(0x00000001), 1.0], dtype=torch.float32)
        r = P.check_words(torch, words, power=54, no_subnormal=False)
        self.assertEqual(P.violations(r), 0)

    def test_chunks(self):
        saved = P.CHUNK
        try:
            P.CHUNK = 3
            r = self.check(values=[1.0] * 7, bits=[0x00000002])
            self.assertEqual(r['first']['index'], 7)
            self.assertEqual(r['subnormal'], 1)
        finally:
            P.CHUNK = saved


@unittest.skipIf(torch is None, 'torch is not installed')
class FlaggedTest(unittest.TestCase):
    """The pre-rounded G2 convolution's 'tf32-flagged' premise (prerounded.py): vacuous with the flag clear, else
    every data word before the flag a tf32-rna/v1 fixed point with |x| < 2^56."""

    def kernel(self):
        contract = {'schema': 'kcert.source-contract/v2',
                    'values': [{'argument': 0, 'kind': 'tf32-flagged', 'format': 'f32', 'flag_index': 7},
                               {'argument': 1, 'kind': 'tf32-flagged', 'format': 'f32', 'flag_index': 3}]}
        return SimpleNamespace(family='conv_tf32', notes={}, source=SOURCE, contract=contract,
                               arguments=[('buffer', 'x', 0), ('buffer', 'w', 0), ('buffer', 'y', 0), ('integer', 8)])

    def view(self, words):
        view = P.premised_views(self.kernel())[0]
        return P.check_view(torch, torch.tensor([word(b) for b in words], dtype=torch.float32), view)

    def test_views(self):
        views = P.premised_views(self.kernel())
        self.assertEqual([(v['argument'], v['extent'], v['flag_index']) for v in views], [(0, 8, 7), (1, 4, 3)])

    def test_flag_set_in_premise(self):
        r = self.view([0x3F800000, 0xC0402000, 0x00000000, 0x5B7FE000, 0x00002000, 0x80000000, 0x3F802000, P.FLAG_SET])
        self.assertTrue(r['flag_set'])
        self.assertEqual(P.violations(r), 0)

    def test_flag_set_violations(self):
        r = self.view([0x3F800001, 0x5B800000, 0x7F800000, 0, 0, 0, 0, P.FLAG_SET])
        self.assertEqual((r['not_tf32'], r['magnitude'], r['nonfinite']), (1, 1, 1))
        self.assertIsNotNone(r['first'])

    def test_flag_clear_vacuous(self):
        r = self.view([0x3F800001, 0x7F800000, 0, 0, 0, 0, 0, 0x00000000])
        self.assertFalse(r['flag_set'])
        self.assertEqual(P.violations(r), 0)

    def test_flag_with_other_premises_refused(self):
        k = self.kernel()
        k.contract['values'].append({'argument': 0, 'kind': 'no-subnormal', 'format': 'f32'})
        with self.assertRaises(P.PremiseViolation):
            P.premised_views(k)


@unittest.skipIf(torch is None, 'torch is not installed')
class SummaryTest(unittest.TestCase):
    """beam.premise_summary over a confirmation's premise report, flagged views included."""

    def entry(self, **fields):
        base = {'kernel': 0, 'family': 'conv_tf32', 'argument': 0, 'storage': 'x', 'offset': 0, 'extent': 8,
                'kinds': ['finite-magnitude', 'no-subnormal'], 'power': 54, 'words': 8, 'nonfinite': 0,
                'magnitude': 0, 'subnormal': 0, 'max_abs': 3.0, 'first': None}
        return {**base, **fields}

    def test_clear_flag_has_no_max_abs(self):
        import beam
        report = [self.entry(), self.entry(kinds=['tf32-flagged'], flag_set=False, not_tf32=0, max_abs=None)]
        summary = beam.premise_summary(report)
        self.assertEqual(summary['max_abs'], 3.0)
        self.assertEqual((summary['violations'], summary['flagged_views'], summary['flags_set']), (0, 1, 0))
        self.assertEqual(beam.premise_summary([self.entry(kinds=['tf32-flagged'], flag_set=False, not_tf32=0,
                                                          max_abs=None)])['max_abs'], 0.0)

    def test_not_tf32_counts_as_violation(self):
        import beam
        report = [self.entry(kinds=['tf32-flagged'], flag_set=True, not_tf32=2, max_abs=1.5)]
        summary = beam.premise_summary(report)
        self.assertEqual(summary['violations'], 2)
        self.assertIn('tf32-flagged', summary['premise'])


@unittest.skipIf(torch is None, 'torch is not installed')
class ViewTest(unittest.TestCase):
    def test_default_premise(self):
        """lower.py declares (|x| < 2^54, no-subnormal) on every readable f32 buffer by default (#1404)."""
        self.assertTrue(lower.TF32_PREMISE and lower.TF32_NO_SUBNORMAL)
        values = premised_kernel().contract['values']
        self.assertEqual(sorted((v['argument'], v['kind']) for v in values),
                         [(0, 'finite-magnitude'), (0, 'no-subnormal'), (1, 'finite-magnitude'), (1, 'no-subnormal')])

    def test_views(self):
        views = P.premised_views(premised_kernel())
        self.assertEqual([(v['argument'], v['storage'], v['offset'], v['extent'], v['power']) for v in views],
                         [(0, 'x', 0, 8, 54), (1, 'w', 4, 4, 54)])
        self.assertEqual(views[0]['kinds'], ['finite-magnitude', 'no-subnormal'])

    def test_exact_kernel_unchecked(self):
        k = SimpleNamespace(family='exact', notes={}, source=SOURCE, contract={'schema': 'kcert.source-contract/v1'},
                            arguments=[])
        self.assertEqual(P.premised_views(k), [])

    def test_view_bounds(self):
        view = P.premised_views(premised_kernel())[1]
        storage = torch.ones(8, dtype=torch.float32)
        storage[3] = word(0x00000001)                  # outside [4, 8): not read by the stage
        self.assertEqual(P.violations(P.check_view(torch, storage, view)), 0)
        storage[7] = word(0x00000001)
        self.assertEqual(P.check_view(torch, storage, view)['subnormal'], 1)
        with self.assertRaises(P.PremiseViolation):
            P.check_view(torch, torch.ones(7, dtype=torch.float32), view)


class FakeExecutor:
    premise_checked_run = engine.Executor.premise_checked_run if torch is not None else None

    def __init__(self, storage):
        self.torch, self.storage, self.launched = torch, storage, []

    def launcher(self, kernels):
        def run():
            for k in kernels:
                self.launched.append(k.family)
                k.effect(self.storage)
        return run


@unittest.skipIf(torch is None, 'torch is not installed')
class CheckedRunTest(unittest.TestCase):
    def model(self, first_writes):
        """Two kernels: an exact producer writing `first_writes` into x, then a premised TF32 stage reading x and w."""
        producer = SimpleNamespace(family='producer', notes={}, source=SOURCE,
                                   contract={'schema': 'kcert.source-contract/v1'}, arguments=[],
                                   effect=lambda s: s['x'].copy_(torch.tensor(first_writes, dtype=torch.float32)))
        stage = premised_kernel()
        stage.effect = lambda s: s['y'].fill_(1.0)
        outputs = ['y']
        return SimpleNamespace(kernels=[producer, stage], outputs=outputs)

    def storages(self):
        return {'x': torch.zeros(8, dtype=torch.float32), 'w': torch.full((8,), 0.5, dtype=torch.float32),
                'y': torch.zeros(8, dtype=torch.float32)}

    def test_passes_and_orders(self):
        ex = FakeExecutor(self.storages())
        outputs, report = ex.premise_checked_run(self.model([1.0] * 8))
        self.assertEqual(ex.launched, ['producer', 'tf32'])
        self.assertEqual(outputs, ['y'])
        self.assertEqual([(r['argument'], r['words'], r['subnormal']) for r in report], [(0, 8, 0), (1, 4, 0)])
        self.assertEqual(float(ex.storage['y'][0]), 1.0)

    def test_violation_fails_loudly(self):
        """The producer writes a subnormal into the stage's input: the run completes, then raises."""
        ex = FakeExecutor(self.storages())
        with self.assertRaises(P.PremiseViolation) as caught:
            ex.premise_checked_run(self.model([1.0] * 7 + [word(0x00000010)]))
        self.assertIn('subnormal', str(caught.exception))
        self.assertEqual(ex.launched, ['producer', 'tf32'])

    def test_reads_stage_inputs_not_initial(self):
        """x starts with a subnormal that the producer overwrites before the stage reads it: no violation."""
        s = self.storages()
        s['x'][0] = word(0x00000001)
        ex = FakeExecutor(s)
        _, report = ex.premise_checked_run(self.model([2.0] * 8))
        self.assertEqual(sum(P.violations(r) for r in report), 0)


if __name__ == '__main__':
    unittest.main()
