"""KernelBench L1 #14: triu(A @ B) of upper-triangular FP32 [4096,4096] inputs (CPU-prepared, awaiting GPU).

The source is the ordered GEMM template of the irregular package (#240) at this shape: each output
starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K. The shared definitions
(pin, input generator, fixture) are in `kernelbench_gemm_preload/workload.py`.
"""
from bench.kernelbench.l1.gemm.gemm_preload.workload import GPU, PROBLEMS, shape, small  # noqa: F401

NAME = 'kernelbench_upper_triangular_matmul'
SHAPE = shape(NAME)
SMALL = small(NAME)
