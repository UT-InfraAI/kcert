"""Masked ordered GEMM sources (#425): the template chain, then the source's own triangle predicate.

`MaskedShape` is the irregular package's `Shape` (#240) whose store is

    %keep = arith.cmpi uge|ule, %column, %row : index
    %value = arith.select %keep, %dot, %initial : f32
    memref.store %value, %c[%c_index]

that is `triu` (keep `column >= row`) or `tril` (keep `column <= row`) of the k-ascending FMA chain,
the faithful sources of KernelBench L1 #14 and #15. `contraction.ordered_fp32_tiles` maps it exactly
and its kernel skips the tiles the predicate discards entirely (docs/ORDERED_TILE_GEMM.md).
"""
from dataclasses import dataclass

from bench.kernelbench.l1.gemm.irregular_matmul.workload import Shape, GPU  # noqa: F401

PREDICATES = {'upper': 'uge', 'lower': 'ule'}
_STORE = '''          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{size}xf32>'''
_MASKED = '''          %keep = arith.cmpi {predicate}, %column, %row : index
          %value = arith.select %keep, %dot, %initial : f32
          %c_index = arith.addi %c_base, %column : index
          memref.store %value, %c[%c_index] : memref<{size}xf32>'''


@dataclass(frozen=True)
class MaskedShape(Shape):
    triangle: str = 'upper'

    def __post_init__(self):
        super().__post_init__()
        if self.triangle not in PREDICATES:
            raise ValueError('triangle must be upper or lower')

    def source(self, *, partial_columns=False):
        text = super().source(partial_columns=partial_columns).decode()
        old = _STORE.format(size=self.m * self.n)
        if text.count(old) != 1:
            raise ValueError('template store not found')
        return text.replace(old, _MASKED.format(predicate=PREDICATES[self.triangle], size=self.m * self.n)).encode()

    def keep(self, r, c):
        return c >= r if self.triangle == 'upper' else c <= r


def zero_tiles(m, n, bm, bn, triangle):
    """Tiles of an M x N grid that every owned output of which the predicate discards."""
    count = 0
    for tr in range((m + bm - 1) // bm):
        for tc in range((n + bn - 1) // bn):
            row0, col0 = tr * bm, tc * bn
            count += (col0 + bn <= row0) if triangle == 'upper' else (row0 + bm <= col0)
    return count
