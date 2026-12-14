"""KernelBench L1 #13: FP32 GEMM of two [4096,4096] matrices described as symmetric (#388).

The computation and shape are those of #1 (`kernelbench_square_matmul`), so the source, contract and
schedule are shared; only the kernel name differs. The contract does not assume symmetry: A and B are
arbitrary initialized FP32 words. The pinned `get_inputs` symmetrizes `torch.rand` inputs as
`(X + X.T) / 2`; `symmetric_inputs` reproduces that call sequence for the measured inputs.
"""
from bench.kernelbench.l1.gemm.irregular_matmul.workload import Shape, GPU  # noqa: F401

NAME = 'kernelbench_symmetric_matmul'
SHAPE = Shape(4096, 4096, 4096, NAME)
SMALL = Shape(2, 3, 5, NAME)
GENERATION = ('actual pinned get_inputs sequence on CPU: A = torch.rand(N, N); A = (A + A.T) / 2; '
              'B = torch.rand(N, N); B = (B + B.T) / 2; one seeded generator; FP32')


def symmetric_inputs(generator, shape):
    import torch
    a = torch.rand(shape.m, shape.k, generator=generator, dtype=torch.float32)
    a = (a + a.T) / 2
    b = torch.rand(shape.k, shape.n, generator=generator, dtype=torch.float32)
    b = (b + b.T) / 2
    return [a, b]
