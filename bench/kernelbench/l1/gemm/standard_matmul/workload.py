"""KernelBench L1 #2: standard FP32 GEMM, A [2048,8192] @ B [8192,4096] (#387).

The source is the ordered GEMM template of the irregular package (#240) at this shape: each output
starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K.
"""
from bench.kernelbench.l1.gemm.irregular_matmul.workload import Shape, GPU  # noqa: F401

NAME = 'kernelbench_standard_matmul'
SHAPE = Shape(2048, 4096, 8192, NAME)
SMALL = Shape(2, 3, 5, NAME)
