"""LogSoftmax traces, special-value semantics and the source-bound error budget (#361)."""
from decimal import Decimal, localcontext
import random
import shutil
import sys
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from bench.kernelbench.l1.norm.logsoftmax import workload
from fp32_approx_fixtures import exp_trace
from fp32_log_fixtures import log_cases, log_trace

import numpy as np

SHAPES = ((3, 64, 4, 4, 2), (3, 256, 2, 16, 2), (2, 512, 4, 16, 2), (1, 6144, 16, 16, 24), (1, 12288, 32, 4, 48))


def families(rows, width):
    """Input families of the #361 correctness gates, as float32 arrays of rows * width."""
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


def exact_log_softmax(row):
    """80-digit log-softmax of exact FP32 values (finite rows)."""
    with localcontext() as context:
        context.prec = 80
        values = [Decimal(float(v)) for v in row]
        top = max(values)
        total = sum(((v - top).exp() for v in values), Decimal(0))
        shift = top + total.ln()
        return [v - shift for v in values]


class LogSoftmaxTests(unittest.TestCase):
    def test_vectorized_exp_equals_the_shared_fixture_trace(self):
        generator = random.Random(361)
        words = [generator.getrandbits(32) for _ in range(20000)]
        words += [0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00001, 0xC2AE0000, 0xC2AE0001, 0x42B17218]
        observed = workload.exp_words(np.array(words, dtype=np.uint32))
        self.assertEqual([int(v) for v in observed], [exp_trace(w) for w in words])

    def test_vectorized_log_equals_the_shared_fixture_trace(self):
        words = log_cases(4000, seed=361) + list(range(0x3F800000 - 2000, 0x3F800000 + 2000))
        words += list(range(0x4B000000, 0x4B000000 + 2000)) + [0x48C00000, 0x48BFFFFF]  # around 393216
        observed = workload.log_words(np.array(words, dtype=np.uint32))
        self.assertEqual([int(v) for v in observed], [log_trace(w) for w in words])

    def test_special_value_classes_match_pytorch_semantics(self):
        """NaN rows, +inf rows and all -inf rows give NaN outputs; isolated -inf gives -inf."""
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
                    self.assertTrue(np.all(np.isneginf(y[r][np.isneginf(row)])), (name, r))

    def test_equal_rows(self):
        """Equal rows: S is the exact width, so y = -log(width) up to the declared log."""
        shape = SHAPES[1]
        y = workload.oracle(np.full(shape[0] * shape[1], 0.3, dtype=np.float32).view(np.uint32), shape)[-1]
        expected = np.float32(0) - workload.log_words(np.array([np.float32(shape[1])]).view(np.uint32)).view(np.float32)
        self.assertTrue(np.all(y == expected[0]))

    def test_source_bound_holds_on_finite_families(self):
        """|Y - y| <= relative * |y| + absolute against 80-digit log-softmax, for every finite family
        whose shifted values round finitely."""
        for shape in SHAPES:
            rows, width = shape[:2]
            b = workload.bound(shape)
            for name, values in families(rows, width).items():
                if not np.isfinite(values).all():
                    continue
                if width > 4096 and name not in ('uniform', 'increasing', 'shifted_scaled', 'peaked'):
                    continue
                matrix = values.reshape(rows, width)
                y = workload.oracle(values.view(np.uint32), shape)[-1].reshape(rows, width)
                for r in range(rows):
                    with np.errstate(over='ignore'):
                        if not np.isfinite((matrix[r] - matrix[r].max()).astype(np.float32)).all():
                            continue
                    exact = exact_log_softmax(matrix[r])
                    for observed, e in zip(y[r], exact):
                        error = abs(Decimal(float(observed)) - e)
                        limit = Decimal(b['relative']) * abs(e) + Decimal(b['absolute'])
                        self.assertLessEqual(error, limit, (shape, name, r))

    def test_original_bound_uses_under_half_the_criterion(self):
        b = workload.bound(workload.ORIGINAL)
        self.assertEqual((b['exponentials_per_path'], b['roundings_per_path']), (17, 360))
        self.assertLess(b['absolute'], 4.5e-5)
        self.assertLess(b['relative'], 1.2e-7)


if __name__ == '__main__':
    unittest.main()
