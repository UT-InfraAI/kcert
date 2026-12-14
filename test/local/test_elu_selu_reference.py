"""Independent ELU/SELU traces, upstream provenance and the source-bound error budget."""
import hashlib
import json
import math
import random
import struct
import sys
from pathlib import Path
import tempfile
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from bench.kernelbench.l1.activation.elu_selu.workload import (
    CONSTANTS, EDGE_WORDS, FULL, PACKAGE, PROBLEMS, SELU_ALPHA, SELU_SCALE, as_float, bits, fixture,
    reference_word,
)


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def exact(problem, x):
    """The mathematical function at the FP32 input, with the FP32 constants."""
    scale = float(as_float(CONSTANTS[problem]['scale']))
    negcoef = float(as_float(CONSTANTS[problem]['negcoef']))
    return x * scale if x > 0 else math.expm1(x) * negcoef


class EluSeluReferenceTests(unittest.TestCase):
    def test_constants_follow_pytorch_rounding(self):
        self.assertEqual(CONSTANTS['elu'], {'scale': word(1.0), 'negcoef': word(1.0)})
        self.assertEqual(CONSTANTS['selu']['scale'], bits(np.float32(SELU_SCALE)))
        # negcoef = fl32(fl32(alpha) * fl32(scale)), as in the CUDA ELU kernel.
        self.assertEqual(CONSTANTS['selu']['negcoef'], bits(np.float32(SELU_ALPHA) * np.float32(SELU_SCALE)))

    def test_exceptional_inputs(self):
        for problem in PROBLEMS:
            negcoef = CONSTANTS[problem]['negcoef']
            # x = +0 and x = -0 take the exponential branch: (1 - 1) * negcoef = +0.
            self.assertEqual(reference_word(problem, 0), 0)
            self.assertEqual(reference_word(problem, 0x80000000), 0)
            self.assertEqual(reference_word(problem, 0x7F800000), 0x7F800000)
            # exp(-inf) = +0, so the result is -negcoef.
            self.assertEqual(reference_word(problem, 0xFF800000), negcoef ^ 0x80000000)
            for raw in (0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345):
                self.assertEqual(reference_word(problem, raw), 0x7FC00000)
            # Positive inputs use one multiplication only.
            self.assertEqual(reference_word(problem, word(0.5)),
                             bits(np.float32(0.5) * as_float(CONSTANTS[problem]['scale'])))
        self.assertEqual(reference_word('elu', word(0.75)), word(0.75))

    def test_declared_bound_and_evaluator_criterion(self):
        """Source against the exact function.

        For x <= 0 let t = exp(x) <= 1. The declared result E has
        |E - t| <= t/10000 + 2^-150. The subtraction E - 1 is exact for
        E >= 1/2 and rounds by at most 2^-25 otherwise, and the final
        multiplication rounds once.
        """
        generator = random.Random(31)
        samples = [k / 16777216 for k in generator.sample(range(1 << 24), 20000)]
        samples += [-k / 16777216 for k in generator.sample(range(1 << 24), 20000)]
        samples += [float(as_float(generator.getrandbits(32))) for _ in range(20000)]
        samples += [-generator.uniform(0, 110) for _ in range(20000)]
        for problem in PROBLEMS:
            negcoef = float(as_float(CONSTANTS[problem]['negcoef']))
            for x in samples:
                if not math.isfinite(x):
                    continue
                x = float(np.float32(x))
                y = float(as_float(reference_word(problem, word(x))))
                target = exact(problem, x)
                if x > 0:
                    if abs(target) >= 2**128 * (1 - 2**-25):
                        self.assertEqual(y, math.inf)  # Rounds to FP32 overflow.
                        continue
                    self.assertLessEqual(abs(y - target), 2**-24 * abs(target) + 2**-150)
                    continue
                t = math.exp(x)
                bound = negcoef * (t / 1e4 + 2**-150 + 2**-25) + 2**-24 * abs(y) + 2**-149
                self.assertLessEqual(abs(y - target), bound, (problem, x))
                # The declared bound meets the evaluator criterion where its
                # exponential term fits; elsewhere only measured agreement does.
                if negcoef * t / 1e4 + 2**-23 <= 1e-4 + 1e-4 * abs(target):
                    self.assertLessEqual(abs(y - target), 1e-4 + 1e-4 * abs(y))

    def test_declared_bound_coverage_of_the_negative_branch(self):
        """The declared bound alone covers ELU for x <= -6e-4 and SELU for x <= -0.2433."""
        for problem, edge in (('elu', -6e-4), ('selu', -0.2433)):
            negcoef = float(as_float(CONSTANTS[problem]['negcoef']))
            for x in (edge * k for k in (1, 2, 4, 16, 64)):
                t = math.exp(x)
                self.assertLessEqual(negcoef * t / 1e4 + 2**-23, 1e-4 + 1e-4 * negcoef * (1 - t))

    def test_full_fixture(self):
        for problem in PROBLEMS:
            for form in ('guarded', 'select'):
                text, contract, witness = fixture(problem, FULL, form)
                self.assertIn(b'memref<1610612736xf32>', text)
                self.assertIn(b'{kcert.arithmetic = "fp32-exp-software/v2"}', text)
                self.assertEqual(contract['scalars'][0]['upper'], FULL)
                self.assertEqual(witness['arguments'][2]['integer'], 0)


if __name__ == '__main__':
    unittest.main()
