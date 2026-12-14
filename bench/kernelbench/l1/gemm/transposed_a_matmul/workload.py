"""KernelBench L1 #16: torch.matmul(A.T, B) with A [8192,2048] and B [8192,4096] (#411).

A is stored [K, M] = [8192, 2048], so output row r reads A[k*2048 + r].
Every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K
(bench/kernelbench/l1/gemm/gemm_layouts/workload.py).
"""
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape, GPU  # noqa: F401

NAME = 'kernelbench_transposed_a_matmul'
SHAPE = LayoutShape(2048, 4096, 8192, NAME, a_transposed=True)
SMALL = LayoutShape(2, 3, 5, NAME, a_transposed=True)
