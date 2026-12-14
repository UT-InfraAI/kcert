"""Online Softmax traces, special-value semantics and the source-bound error budget (#238)."""
from decimal import Decimal, localcontext
import random
import shutil
import struct
import sys
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from bench.kernelbench.l1.norm.softmax.online import workload
from fp32_approx_fixtures import exp_trace

import numpy as np

SHAPES = ((3, 64, 4, 4, 2), (3, 256, 2, 16, 2), (2, 512, 4, 16, 2), (1, 6144, 16, 16, 24), (1, 12288, 32, 4, 48))


def families(rows, width):
    """Input families of the #238 correctness gates, as float32 arrays of rows * width."""
    rng = np.random.default_rng(20261025)
    n = rows * width
    index = np.arange(n)
    column = index % width
    row = index // width
    tiny = np.float32(2.0 ** -149)
    uniform = rng.random(n, dtype=np.float32)
    return {
        'uniform': uniform,
        'equal': np.full(n, np.float32(0.3), dtype=np.float32),
        'shifted_scaled': (uniform * np.float32(40) - np.float32(20)).astype(np.float32),
        'peaked': np.where(column == (row * 7 + 3) % width, np.float32(30), uniform).astype(np.float32),
        'large_positive': (np.float32(80) + uniform).astype(np.float32),
        'large_negative': (np.float32(-80) - uniform).astype(np.float32),
        'huge': np.where(index % 3 == 0, np.float32(3.0e38), np.float32(-3.0e38) * uniform).astype(np.float32),
        'increasing': (column.astype(np.float32) * np.float32(2.0 ** -10)).astype(np.float32),
        'decreasing': (-column.astype(np.float32) * np.float32(0.25)).astype(np.float32),
        'wide_range': (rng.uniform(-1, 1, n) * 2.0 ** rng.integers(-40, 8, n)).astype(np.float32),
        'signed_zeros': np.where(index % 2 == 0, 0.0, -0.0).astype(np.float32),
        'subnormals': np.where(rng.random(n) < 0.5, tiny, -tiny * 7).astype(np.float32),
        'negative_infinity': np.where((index % 5 == 0) | (row == 1), -np.inf, uniform).astype(np.float32),
        'positive_infinity': np.where(index % 11 == 4, np.inf, uniform).astype(np.float32),
        'nan': np.where(index % 13 == 6, np.nan, uniform).astype(np.float32),
    }


def exact_softmax(row):
    """80-digit softmax of exact FP32 values (finite rows)."""
    with localcontext() as context:
        context.prec = 80
        values = [Decimal(float(v)) for v in row]
        top = max(values)
        terms = [(v - top).exp() for v in values]
        total = sum(terms, Decimal(0))
        return [t / total for t in terms]


class OnlineSoftmaxTests(unittest.TestCase):
    def test_vectorized_exp_equals_the_shared_fixture_trace(self):
        generator = random.Random(238)
        words = [generator.getrandbits(32) for _ in range(20000)]
        words += [0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00001, 0xFFA00000, 0xC2AE0000, 0xC2AE0001,
                  0x42B17217, 0x42B17218] + list(range(0xBF800000, 0xBF800000 + 4000))
        observed = workload.exp_words(np.array(words, dtype=np.uint32))
        self.assertEqual([int(v) for v in observed], [exp_trace(w) for w in words])

    def test_fma_is_correctly_rounded_on_ties(self):
        # 1 + 2^-24 is a float32 midpoint; the exact product term breaks the tie.
        one = np.float32(1.0)
        half_ulp = np.float32(2.0 ** -24)
        tiny = np.float32(2.0 ** -60)
        self.assertEqual(float(workload.fma(np.array([tiny]), np.array([tiny]), np.array([one + 0]))[0]), 1.0)
        r = workload.fma(np.array([half_ulp]), np.array([np.float32(1) + np.float32(2.0 ** -23)]), np.array([one]))
        self.assertEqual(float(r[0]), float(np.nextafter(one, np.float32(2))))

    def test_special_value_classes_match_pytorch_semantics(self):
        """NaN rows, +inf rows, all -inf rows give NaN outputs; isolated -inf gives zeros."""
        shape = SHAPES[0]
        rows, width = shape[:2]
        data = families(rows, width)
        for name in ('negative_infinity', 'positive_infinity', 'nan', 'huge', 'signed_zeros', 'subnormals'):
            values = data[name].reshape(rows, width)
            y = workload.oracle(data[name].view(np.uint32), shape)[-1].reshape(rows, width)
            for r in range(rows):
                row = values[r]
                expect_nan = bool(np.isnan(row).any() or np.isposinf(row).any() or np.isneginf(row).all())
                self.assertEqual(bool(np.isnan(y[r]).all()), expect_nan, (name, r))
                if not expect_nan:
                    self.assertFalse(np.isnan(y[r]).any(), (name, r))
                    self.assertTrue(np.all(y[r][np.isneginf(row)] == 0), (name, r))

    def test_equal_rows_are_exact(self):
        shape = SHAPES[1]
        y = workload.oracle(np.full(shape[0] * shape[1], 0.3, dtype=np.float32).view(np.uint32), shape)[-1]
        self.assertTrue(np.all(y == np.float32(1) / np.float32(shape[1])))

    def test_source_bound_holds_on_finite_families(self):
        """|Y - y| <= relative * y + absolute against 80-digit softmax, for every finite family."""
        for shape in SHAPES:
            rows, width = shape[:2]
            b = workload.bound(shape)
            for name, values in families(rows, width).items():
                if not np.isfinite(values).all():
                    continue
                if width > 4096 and name not in ('uniform', 'increasing', 'shifted_scaled', 'peaked'):
                    continue
                y = workload.oracle(values.view(np.uint32), shape)[-1].reshape(rows, width)
                for r in range(rows):
                    exact = exact_softmax(values.reshape(rows, width)[r])
                    for observed, e in zip(y[r], exact):
                        error = abs(Decimal(float(observed)) - e)
                        limit = Decimal(b['relative']) * e + Decimal(b['absolute'])
                        self.assertLessEqual(error, limit, (shape, name, r))

    def test_original_bound_uses_under_half_the_criterion(self):
        b = workload.bound(workload.ORIGINAL)
        self.assertEqual((b['exponentials_per_path'], b['roundings_per_path']), (17, 360))
        self.assertLess(b["relative"] + b["absolute"], 4e-5)


if __name__ == '__main__':
    unittest.main()
