"""KernelBench L1 #1: square FP32 GEMM, A [4096,4096] @ B [4096,4096] (#386).

The source is the ordered GEMM template of the irregular package (#240) at this shape: each output
starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K.
"""
from bench.kernelbench.l1.gemm.irregular_matmul.workload import Shape, GPU  # noqa: F401

NAME = 'kernelbench_square_matmul'
SHAPE = Shape(4096, 4096, 4096, NAME)
# The modeled fixture: a small neighbouring shape of the same source.
SMALL = Shape(2, 3, 5, NAME)
