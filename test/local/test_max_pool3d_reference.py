"""Reference checks for selection order, padding, original dimensions and framing."""
import copy
import hashlib
import json
import unittest

from bench.kernelbench.l1.pool_reduce.max_pool3d.reference import output_shape, pool_bits, expected_observation
from bench.kernelbench.l1.pool_reduce.max_pool3d.workload import FULL, SMALL, PACKAGE, fixture, value_cases


class MaxPool3dReferenceTests(unittest.TestCase):
    def test_first_equal_maximum_and_last_nan_bits(self):
        parameters = dict(window=(1, 1, 3), stride=(1, 1, 1), padding=(0, 0, 0), dilation=(1, 1, 1))
        for words, expected in [([0x80000000, 0, 0], 0x80000000),
                ([0, 0x80000000, 0x80000000], 0),
                ([0xBF800000, 0xC0000000, 0xBF800000], 0xBF800000),
                ([0x7FA00001, 0x7F800000, 0xFFC00002], 0xFFC00002),
                ([0xFF800000]*3, 0xFF800000),
                ([1, 0x80000001, 2], 2)]:
            with self.subTest(words=words):
                self.assertEqual(pool_bits(words, (1, 1, 1, 3), **parameters), [expected])

    def test_padding_and_dilation_holes_are_ignored(self):
        shape = (1, 7, 7, 7)
        words = [0x7FA00001]*(7**3)
        # Every valid sample is odd or 2/5; even coordinate zero is a hole.
        for z in (1, 2, 4, 5):
            for y in (1, 2, 4, 5):
                for x in (1, 2, 4, 5):
                    words[(z*7+y)*7+x] = 0xBF800000
        self.assertEqual(pool_bits(words, shape), [0xBF800000]*8)

    def test_framing_and_inactive_prefix(self):
        _, _, caller = fixture()
        caller['arguments'][2]['integer'] = 1
        before = copy.deepcopy(caller)
        actual = expected_observation(caller, SMALL)
        self.assertEqual(caller, before)
        for i in (0, 2):
            self.assertEqual(actual['allocations'][i]['bytes'], caller['allocations'][i]['bytes'])
        active_bytes = 8*4
        self.assertEqual(actual['allocations'][1]['bytes'][active_bytes:], caller['allocations'][1]['bytes'][active_bytes:])
        caller['arguments'][2]['integer'] = 0
        self.assertEqual(expected_observation(caller, SMALL)['allocations'],
                         [{'identity': e['identity'], 'bytes': e['bytes']} for e in caller['allocations']])

    def test_original_dimensions_and_saved_fixtures(self):
        self.assertEqual(output_shape(FULL[1:]), (62, 62, 62))
        source, contract, witness = fixture(FULL, compact=True)
        self.assertIn(b'memref<1073741824xf32>', source)
        self.assertIn(b'memref<122023936xf32>', source)
        self.assertEqual(contract['scalars'][0]['upper'], 512)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', 4294967296])
        self.assertEqual(witness['arguments'][2]['integer'], 0)
        self.assertLess(len(json.dumps(witness)), 4000)
        for directory, shape, compact in [(PACKAGE, SMALL, False), (PACKAGE/'full', FULL, True)]:
            s,c,w = fixture(shape, compact=compact)
            self.assertEqual(s, (directory/'source.mlir').read_bytes())
            self.assertEqual(c, json.loads((directory/'contract.json').read_text()))
            self.assertEqual(w, json.loads((directory/'witness.json').read_text()))

    def test_invalid_reference_inputs(self):
        for words, shape, active in [([0], (1, 7, 7, 7), 1),
                                     ([0]*343, (1, 7, 7, 7), 2)]:
            with self.assertRaises(ValueError):
                pool_bits(words, shape, active)
        for invalid_word in (True, -1, 1 << 32):
            with self.assertRaisesRegex(ValueError, 'unsigned FP32 storage'):
                pool_bits([invalid_word], (1, 1, 1, 1), window=(1, 1, 1),
                          stride=(1, 1, 1), padding=(0, 0, 0), dilation=(1, 1, 1))
        with self.assertRaises(ValueError):
            fixture((0, 7, 7, 7))
        with self.assertRaisesRegex(ValueError, 'compact full-capacity'):
            value_cases(FULL)

    def test_large_oracles_match_independent_scalar_storage_fold(self):
        import numpy as np
        from bench.kernelbench.l1.pool_reduce.max_pool3d.large_reference import finite_oracle, word_oracle
        rng = np.random.default_rng(157)
        for shape in (SMALL, (2, 8, 9, 10), (1, 5, 6, 7)):
            cases = value_cases(shape)
            for i in range(4):
                cases['random-'+str(i)] = rng.integers(0,1 << 32,size=np.prod(shape),dtype=np.uint32).tolist()
            for label, words in cases.items():
                with self.subTest(shape=shape,label=label):
                    actual=word_oracle(np.asarray(words,dtype=np.uint32).reshape(shape)).reshape(-1).tolist()
                    self.assertEqual(actual,pool_bits(words,shape))
            x=rng.random(shape,dtype=np.float32)
            self.assertTrue(np.array_equal(finite_oracle(x).view(np.uint32),word_oracle(x.view(np.uint32))))
        with self.assertRaises(ValueError):
            finite_oracle(np.full(SMALL,-0.0,dtype=np.float32))


if __name__ == '__main__':
    unittest.main()
