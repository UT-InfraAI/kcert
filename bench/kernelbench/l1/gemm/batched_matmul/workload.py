"""KernelBench L1 #3: torch.bmm(A, B) with A [128,512,1024] and B [128,1024,2048] (#411).

The 128 batches are flattened into 65,536 output rows: A and C are row-major [65536, 1024] and [65536, 2048], and
row r reads the B words of batch r / 512 at offset (r / 512) * (1024 * 2048).
Every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K
(bench/kernelbench/l1/gemm/gemm_layouts/workload.py).
"""
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape, GPU  # noqa: F401

NAME = 'kernelbench_batched_matmul'
SHAPE = LayoutShape(128 * 512, 2048, 1024, NAME, batch_rows=512, a_shape=(128, 512, 1024))
SMALL = LayoutShape(6, 3, 5, NAME, batch_rows=2, a_shape=(3, 2, 5))
