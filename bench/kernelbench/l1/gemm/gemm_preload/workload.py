"""The five CPU-prepared KernelBench L1 GEMM problems: #6, #7, #9, #14 and #15.

Each problem's source is the ordered GEMM template of the irregular package (#240) at its pinned
shape: every output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K. The
contracts accept arbitrary initialized FP32 words in A and B and a write-only C separated from both.

#14 and #15 compute `triu(A @ B)` and `tril(A @ B)` of triangular inputs. The template source computes
the full product. On the pinned inputs it equals the Model bit for bit, because every product that
reaches a zero-triangle output is an exact +0 (the inputs are finite and non-negative). For other
inputs it is not the Model, and the v1 contract cannot state the triangles. `masked_source` prints the
faithful source: the same chain, with `arith.select` storing +0 in the zero triangle. Public intake
admits it, and `contraction.ordered_fp32_tiles` refuses it (see the package READMEs).
"""
from pathlib import Path

from bench.kernelbench.l1.gemm.irregular_matmul.workload import Shape, GPU  # noqa: F401

BENCH = Path(__file__).resolve().parents[3]
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'


def rand_inputs(generator, shape):
    """The pinned get_inputs of #6, #7 and #9: A = torch.rand(M, K); B = torch.rand(K, N)."""
    import torch
    return [torch.rand((shape.m, shape.k), generator=generator, dtype=torch.float32),
            torch.rand((shape.k, shape.n), generator=generator, dtype=torch.float32)]


def upper_inputs(generator, shape):
    """The pinned get_inputs of #14: A = torch.triu(torch.rand(N, N)); B = torch.triu(torch.rand(N, N))."""
    import torch
    a = torch.triu(torch.rand((shape.m, shape.k), generator=generator, dtype=torch.float32))
    b = torch.triu(torch.rand((shape.k, shape.n), generator=generator, dtype=torch.float32))
    return [a, b]


def lower_inputs(generator, shape):
    """The pinned get_inputs of #15: A = torch.rand(M, M); B = torch.rand(M, M); A = torch.tril(A); B = torch.tril(B)."""
    import torch
    a = torch.rand((shape.m, shape.k), generator=generator, dtype=torch.float32)
    b = torch.rand((shape.k, shape.n), generator=generator, dtype=torch.float32)
    return [torch.tril(a), torch.tril(b)]


RAND = 'actual full CPU torch.rand shapes; one seeded generator; A then B; FP32'
PROBLEMS = {
    'kernelbench_large_k_matmul': dict(
        level1=6, file='6_Matmul_with_large_K_dimension_.py',
        sha256='18287323c43d000af0eaf384d8e142424182fb48e17cc317fc7009bb345bd7b0',
        expression='torch.matmul(A, B), A = torch.rand(256, 524288), B = torch.rand(524288, 256)',
        shape=(256, 256, 524288), generate=rand_inputs, generation=RAND, triangle=None),
    'kernelbench_small_k_matmul': dict(
        level1=7, file='7_Matmul_with_small_K_dimension_.py',
        sha256='66b12b830db873ab706900ffb52abd9fa43321829eee40a27d395441db2f2966',
        expression='torch.matmul(A, B), A = torch.rand(32768, 64), B = torch.rand(64, 32768)',
        shape=(32768, 32768, 64), generate=rand_inputs, generation=RAND, triangle=None),
    'kernelbench_tall_skinny_matmul': dict(
        level1=9, file='9_Tall_skinny_matrix_multiplication_.py',
        sha256='06a133f60f0d704b70014b210031e3937d7a183c90ea11800357ce6b55c89c18',
        expression='torch.matmul(A, B), A = torch.rand(32768, 32), B = torch.rand(32, 32768)',
        shape=(32768, 32768, 32), generate=rand_inputs, generation=RAND, triangle=None),
    'kernelbench_upper_triangular_matmul': dict(
        level1=14, file='14_Matmul_for_upper_triangular_matrices.py',
        sha256='b661589687579a277b660c781f6f1e65921f7005e5fe85fb3de87e4cf9ea73aa',
        expression='torch.triu(torch.matmul(A, B)), A = torch.triu(torch.rand(4096, 4096)), '
                   'B = torch.triu(torch.rand(4096, 4096))',
        shape=(4096, 4096, 4096), generate=upper_inputs, triangle='upper',
        generation='actual pinned get_inputs sequence on CPU: A = torch.triu(torch.rand(N, N)); '
                   'B = torch.triu(torch.rand(N, N)); one seeded generator; FP32'),
    'kernelbench_lower_triangular_matmul': dict(
        level1=15, file='15_Matmul_for_lower_triangular_matrices.py',
        sha256='eb1491ef5450d332f680c390e23fb6bed47bb09702f0027168ce5b121b6077d3',
        expression='torch.tril(torch.matmul(A, B)), A = torch.tril(torch.rand(4096, 4096)), '
                   'B = torch.tril(torch.rand(4096, 4096))',
        shape=(4096, 4096, 4096), generate=lower_inputs, triangle='lower',
        generation='actual pinned get_inputs sequence on CPU: A = torch.rand(M, M); B = torch.rand(M, M); '
                   'A = torch.tril(A); B = torch.tril(B); one seeded generator; FP32'),
}


def shape(name):
    m, n, k = PROBLEMS[name]['shape']
    return Shape(m, n, k, name)


def small(name):
    """The modeled fixture: a small neighbouring shape of the same source (square for the triangles)."""
    return Shape(4, 4, 4, name) if PROBLEMS[name]['triangle'] else Shape(2, 3, 5, name)


def model_path(name):
    return BENCH / name / 'upstream' / PROBLEMS[name]['file']


# The faithful triu/tril store: keep the chain where column >= row (upper) or column <= row (lower), else +0.
_STORE = '''          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{size}xf32>'''
_MASKED = '''          %keep = arith.cmpi {predicate}, %column, %row : index
          %value = arith.select %keep, %dot, %initial : f32
          %c_index = arith.addi %c_base, %column : index
          memref.store %value, %c[%c_index] : memref<{size}xf32>'''


def masked_source(s, triangle):
    """The template source with the Model's triu/tril applied to the result before the store."""
    predicate = {'upper': 'uge', 'lower': 'ule'}[triangle]
    text = s.source().decode()
    old = _STORE.format(size=s.m * s.n)
    if text.count(old) != 1:
        raise ValueError('template store not found')
    return text.replace(old, _MASKED.format(predicate=predicate, size=s.m * s.n)).encode()


def save_package(name):
    """Write the modeled fixture and the original-capacity source, contract and zero-active witness."""
    directory = BENCH / name
    small(name).save(directory)
    shape(name).save(directory / 'full')
    triangle = PROBLEMS[name]['triangle']
    if triangle:
        for target, s in ((directory / 'masked', small(name)), (directory / 'masked' / 'full', shape(name))):
            s.save(target)
            (target / 'source.mlir').write_bytes(masked_source(s, triangle))


if __name__ == '__main__':
    for problem in PROBLEMS:
        save_package(problem)
