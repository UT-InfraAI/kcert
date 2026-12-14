"""KernelBench L1 #18: torch.matmul(A.T, B.T) with A [8192,2048] and B [4096,8192] (#411).

A is stored [K, M] = [8192, 2048] and B [N, K] = [4096, 8192]: output (r, c) reads A[k*2048 + r] and B[c*8192 + k].
Every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K
(bench/kernelbench/l1/gemm/gemm_layouts/workload.py).
"""
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape, GPU  # noqa: F401

NAME = 'kernelbench_transposed_both_matmul'
SHAPE = LayoutShape(2048, 4096, 8192, NAME, a_transposed=True, b_transposed=True)
SMALL = LayoutShape(2, 3, 5, NAME, a_transposed=True, b_transposed=True)
