"""Triangular-mask single-TF32 GEMM sources (#1334) for contraction.tf32_mma_gemm.

`Tf32MaskedShape` is the single-TF32 `Tf32Shape` whose store is the source's own triangle predicate, as in
kernelbench_gemm_masked (#425):

    %in_triangle = arith.cmpi uge|ule, %column, %row : index
    %value = arith.select %in_triangle, %dot, %initial : f32
    memref.store %value, %c[%c_index]

that is `triu` (keep `column >= row`) or `tril` (keep `column <= row`) of the single-TF32 chain: the sources of
KernelBench L1 #14 and #15 in the TF32-on cell. Every discarded output is +0.0.
"""
from dataclasses import dataclass

from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

PREDICATES = {'upper': 'uge', 'lower': 'ule'}
_STORE = '''          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{size}xf32>
'''
_MASKED = '''          %in_triangle = arith.cmpi {predicate}, %column, %row : index
          %value = arith.select %in_triangle, %dot, %initial : f32
          %c_index = arith.addi %c_base, %column : index
          memref.store %value, %c[%c_index] : memref<{size}xf32>
'''


@dataclass(frozen=True)
class Tf32MaskedShape(Tf32Shape):
    triangle: str = 'upper'

    def __post_init__(self):
        super().__post_init__()
        if self.triangle not in PREDICATES:
            raise ValueError('triangle must be upper or lower')

    def source(self, *, arith='tf32'):
        text = Tf32Shape.source(self, arith=arith).decode()
        old = _STORE.format(size=self.m * self.n)
        if text.count(old) != 1:
            raise AssertionError('template store not found')
        return text.replace(old, _MASKED.format(predicate=PREDICATES[self.triangle], size=self.m * self.n)).encode()

    def keep(self, r, c):
        return c >= r if self.triangle == 'upper' else c <= r


def zero_tile(row0, col0, bm, bn, triangle):
    """The machine's zero tile (gt_zero_tileb): every owned output of the tile is discarded."""
    return col0 + bn <= row0 if triangle == 'upper' else row0 + bm <= col0
