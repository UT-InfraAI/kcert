"""KernelBench L1 #10: torch.matmul(A, B) with A [16,1024,2048] and B [2048,768] (#411).

The leading dimensions of A are flattened into 16,384 rows: A is the row-major [16384, 2048] matrix of the same
words and C is [16384, 768]. This is the original row-major template (#252) at this shape.
Every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K
(bench/kernelbench/l1/gemm/gemm_layouts/workload.py).
"""
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape, GPU  # noqa: F401

NAME = 'kernelbench_3d_tensor_matmul'
SHAPE = LayoutShape(16 * 1024, 768, 2048, NAME, a_shape=(16, 1024, 2048))
SMALL = LayoutShape(6, 3, 5, NAME, a_shape=(2, 3, 5))
