"""The FP32 Winograd F(2x2, 3x3) source of #466: the generated Rocq programs are current, and the vectorized
oracle equals a scalar transliteration of the source's operations and stays close to the exact convolution."""
from pathlib import Path
import random
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_transpose_common import winograd
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose

f32 = np.float32


def add(a, b):
    return f32(f32(a) + f32(b))


def sub(a, b):
    return f32(f32(a) - f32(b))


def scalar_output(g, x, w, r, oh, ow):
    """One output word, with the operations of the source in the order the source writes them."""
    H, W = g.spatial
    P = g.equivalent_padding
    b, oc = divmod(r, g.oc)
    ti, tj, p, q = oh // 2, ow // 2, oh % 2, ow % 2
    half = f32(0.5)
    m = [[f32(0)] * 4 for _ in range(4)]
    for ic in range(g.ic):
        def d(i, j):
            rr, cc = 2 * ti + i - P[0], 2 * tj + j - P[1]
            return x[((b * g.ic + ic) * H + rr) * W + cc] if 0 <= rr < H and 0 <= cc < W else f32(0)

        def gk(k, l):
            return w[ic * g.oc * 9 + oc * 9 + 8 - (3 * k + l)]
        v = [[None] * 4 for _ in range(4)]
        for a, (ia1, ia2, sa) in enumerate(winograd.BT_ROWS):
            for bb, (jb1, jb2, sb) in enumerate(winograd.BT_ROWS):
                op_a, op_b = (sub if sa else add), (sub if sb else add)
                v[a][bb] = op_b(op_a(d(ia1, jb1), d(ia2, jb1)), op_a(d(ia1, jb2), d(ia2, jb2)))
        t = [[None] * 3 for _ in range(4)]
        for l in range(3):
            t[0][l], t[3][l] = gk(0, l), gk(2, l)
            e = add(gk(0, l), gk(2, l))
            t[1][l] = f32(add(e, gk(1, l)) * half)
            t[2][l] = f32(sub(e, gk(1, l)) * half)
        for a in range(4):
            u = [t[a][0], None, None, t[a][2]]
            e = add(t[a][0], t[a][2])
            u[1], u[2] = f32(add(e, t[a][1]) * half), f32(sub(e, t[a][1]) * half)
            for bb in range(4):
                m[a][bb] = winograd.fma(np.array([v[a][bb]], f32), np.array([u[bb]], f32), np.array([m[a][bb]], f32))[0]
    rows = [[add(add(m[0][j], m[1][j]), m[2][j]) for j in range(4)], [sub(sub(m[1][j], m[2][j]), m[3][j]) for j in range(4)]]
    rr = rows[p]
    return add(add(rr[0], rr[1]), rr[2]) if q == 0 else sub(sub(rr[1], rr[2]), rr[3])


class WinogradSource(unittest.TestCase):
    def test_rocq_programs_are_current(self):
        actual = (ROOT / winograd.ROCQ_PROGRAMS).read_text().replace(
            'bench/problems/kernelbench_conv_transpose_common/',
            'bench/kernelbench/l1/conv/conv_transpose_common/',
        )
        self.assertEqual(actual, winograd.rocq_programs())

    def test_oracle_is_the_scalar_source(self):
        rng = random.Random(466)
        for g, rows in ((ConvTranspose(2 * 32, 32, 3, (3, 5), (3, 3)), 64), (ConvTranspose(2 * 32, 32, 2, (4, 3), (3, 3), None, (1, 1)), 35),
                        (ConvTranspose(32, 32, 2, (5, 4), (3, 3), None, (2, 2)), 32)):
            x = np.array([rng.uniform(-2, 2) for _ in range(g.inputs)], f32)
            w = np.array([rng.uniform(-1, 1) for _ in range(g.weights)], f32)
            y = winograd.oracle(g, x, w, rows=rows)
            self.assertEqual(y.shape[0], rows)
            OH, OW = g.out
            for r in range(rows):
                for oh in range(OH):
                    for ow in range(OW):
                        expected = scalar_output(g, x, w, r, oh, ow)
                        self.assertEqual(y[r, oh * OW + ow].view(np.uint32), expected.view(np.uint32), (g.spatial, r, oh, ow))

    def test_oracle_is_close_to_the_exact_convolution(self):
        rng = np.random.default_rng(466)
        g = ConvTranspose(2 * 32, 32, 8, (6, 10), (3, 3))
        x = rng.random(g.inputs, dtype=np.float32)
        w = (rng.random(g.weights, dtype=np.float32) - 0.5).astype(f32)
        y = winograd.oracle(g, x, w).astype(np.float64)
        H, W = g.spatial
        xs = x.astype(np.float64).reshape(g.rows // g.oc, g.ic, H, W)
        ws = w.astype(np.float64).reshape(g.ic, g.oc, 3, 3)
        OH, OW = g.out
        exact = np.zeros((g.rows // g.oc, g.oc, OH, OW))
        for i in range(H):
            for j in range(W):
                exact[:, :, i:i + 3, j:j + 3] += np.einsum('bc,cokl->bokl', xs[:, :, i, j], ws)
        self.assertLess(np.abs(y.reshape(exact.shape) - exact).max(), 1e-5)

    def test_source_is_deterministic(self):
        g = ConvTranspose(2 * 32, 32, 8, (4, 8), (3, 3))
        self.assertEqual(winograd.source(g), winograd.source(g))
        self.assertEqual(winograd.source(g).count(b'math.fma'), 16)


if __name__ == '__main__':
    unittest.main()
