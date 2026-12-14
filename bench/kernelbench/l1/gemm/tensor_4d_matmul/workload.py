"""KernelBench L1 #11: torch.einsum("bijl,lk->bijk", A, B) with A [8,256,512,256] and B [256,768] (#411).

The leading dimensions of A are flattened into 1,048,576 rows: A is the row-major [1048576, 256] matrix of the same
words and C is [1048576, 768] (K = 256). This is the original row-major template (#252) at this shape.
Every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K
(bench/kernelbench/l1/gemm/gemm_layouts/workload.py).
"""
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape, GPU  # noqa: F401

NAME = 'kernelbench_4d_tensor_matmul'
SHAPE = LayoutShape(8 * 256 * 512, 768, 256, NAME, a_shape=(8, 256, 512, 256))
SMALL = LayoutShape(12, 3, 5, NAME, a_shape=(2, 2, 3, 5))
