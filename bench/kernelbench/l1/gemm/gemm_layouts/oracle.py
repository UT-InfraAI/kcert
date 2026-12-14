"""Independent ordered-FMA CPU oracle for the GEMM layouts (#411); no KDSL/MLIR code is reused.

The irregular package's C++ oracle (each output from +0, one IEEE FP32 std::fma per increasing K) runs
once per batch on row-major copies of the operands: a transposed A or B is first copied into row-major
order by numpy. The copies move words only, so every output is the k-ascending chain of the layout's
own words A[ia(r,k)] and B[ib(r,k,c)].
"""
import numpy as np

from bench.kernelbench.l1.gemm.irregular_matmul.native_oracle import NativeOracle


class LayoutOracle:
    def __init__(self, directory):
        self.native = NativeOracle(directory)
        self.identity = dict(self.native.identity,
                             layouts='transposed operands copied to row-major by numpy (word moves only); one call per batch')

    def __call__(self, shape, a, b, output):
        if output.shape != (shape.m, shape.n) or output.dtype != np.dtype('<f4'):
            raise ValueError('oracle output type/shape differs')
        a = np.asarray(a, dtype='<f4').reshape(-1)
        b = np.asarray(b, dtype='<f4').reshape(-1)
        if a.size * 4 != shape.sizes[0] or b.size * 4 != shape.sizes[1]:
            raise ValueError('oracle inputs differ from the layout sizes')
        rows = shape.batch_rows or shape.m
        span = shape.k * shape.n
        for batch in range(shape.batches):
            ab = a[batch * rows * shape.k:(batch + 1) * rows * shape.k]
            ab = np.ascontiguousarray(ab.reshape(shape.k, rows).T) if shape.a_transposed else np.ascontiguousarray(ab.reshape(rows, shape.k))
            bb = b[batch * span:(batch + 1) * span]
            bb = np.ascontiguousarray(bb.reshape(shape.n, shape.k).T) if shape.b_transposed else np.ascontiguousarray(bb.reshape(shape.k, shape.n))
            out = np.zeros((rows, shape.n), dtype='<f4')
            self.native.function(rows, shape.n, shape.k, ab.ctypes.data, bb.ctypes.data, out.ctypes.data)
            output[batch * rows:(batch + 1) * rows] = out
            del ab, bb, out
