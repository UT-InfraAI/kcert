"""Batched single-TF32 GEMM sources for contraction.tf32_mma_gemm (#425 batched rows; no new pass or printer).

Both forms are ordered GEMM sources of the checked template (analyses/ordered_gemm/GemmSourceTemplate.v) with the
single-TF32 body of kernelbench_tf32_wgmma (ar = rna(a), br = rna(b), acc = fma(ar, br, acc) from +0, k
ascending). The pass admits them as written and prints the pipelined A100 kernel of emit/Tf32MmaGemmPrinter.v,
whose tiles never cross a batch: the rows per batch RB must be a multiple of the printed BM = 128 and N >= 128;
with per-batch tile rows (compiler branch claude/tf32-gemm-batch-rows, gt_batch_shift) any RB >= 128.

- Tf32BatchedB (bmm): row r < B*M of the flattened batches reads A[r*K + k] (A [B, M, K] contiguous) and
  B[(r/M)*K*N + k*N + c] (row-major [K, N] per batch) or B[(r/M)*K*N + c*K + k] (transposed [N, K] per batch);
  C is [B*M, N] = [B, M, N]. The #411 batched-B layout (LayoutShape, batch_rows=M) with the single-TF32 body.
- Tf32SharedA (the batch fold of a 1x1 convolution): row r = n*OC + o reads A[(r/OC)*0 + (r mod OC)*K + k] (one
  shared weight [OC, K]: the #425 batched-A layout at batch stride 0) and B[(r/OC)*K*P + k*P + c] (X[n], row-major
  [K, P]); C is [B*OC, P] = the NCHW output [B, OC, P].
"""
from dataclasses import dataclass
import struct

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.split_tf32.workload import CONSTANTS, rna_lines

BM = 128
_BODY_AB = rna_lines('av', 'ar') + rna_lines('bv', 'br') + ['%next = math.fma %ar, %br, %carry : f32']
# the batched-A row prefix defines %ar: the shared-A body keeps clear of it (as Tf32SplitK does)
_BODY_XY = rna_lines('av', 'xa') + rna_lines('bv', 'xb') + ['%next = math.fma %xa, %xb, %carry : f32']


def _indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


def batch_fits(rows_per_batch, n, per_batch_rows=False):
    """The printed tile admits the batched layout: BM divides the rows of a batch and N >= BN; with per-batch tile
    rows (a compiler with gt_batch_shift; others refuse the build), any rows per batch >= BM."""
    return rows_per_batch >= BM and n >= BM and (per_batch_rows or rows_per_batch % BM == 0)


@dataclass(frozen=True)
class Tf32BatchedB(LayoutShape):
    """m: rows of all batches (B*M); batch_rows: M (required)."""

    def __post_init__(self):
        LayoutShape.__post_init__(self)
        if not self.batch_rows or self.a_transposed:
            raise ValueError('a batched B with a row-major A over whole batches')

    def source(self, *, arith='tf32'):
        if arith != 'tf32':
            return LayoutShape.source(self, arith=arith)
        text = LayoutShape.source(self, arith='fma').decode()
        fma = '            %next = math.fma %av, %bv, %carry : f32\n'
        if text.count(fma) != 1:
            raise AssertionError('unexpected layout source')
        text = text.replace(fma, _indent(_BODY_AB, 12))
        anchor = '      %initial = arith.constant 0.0 : f32\n'
        return text.replace(anchor, _indent(CONSTANTS, 6) + anchor).encode()


@dataclass(frozen=True)
class Tf32SharedA:
    oc: int          # rows per batch (output channels)
    p: int           # columns (output positions)
    ic: int          # K
    batch: int
    name: str = 'conv1x1_tf32_batched'

    def __post_init__(self):
        if any(type(x) is not int or x <= 0 for x in (self.oc, self.p, self.ic, self.batch)):
            raise ValueError('positive integer dimensions required')

    m = property(lambda self: self.batch * self.oc)
    n = property(lambda self: self.p)
    k = property(lambda self: self.ic)
    b_transposed = False

    @property
    def sizes(self):
        return (4 * self.oc * self.ic, 4 * self.batch * self.ic * self.p, 4 * self.m * self.p)

    def a_index(self, r, k):
        return (r % self.oc) * self.ic + k

    def b_index(self, r, k, c):
        return (r // self.oc) * self.ic * self.p + k * self.p + c

    def source(self):
        a, b, c = (s // 4 for s in self.sizes)
        constants = [f'%k = arith.constant {self.ic} : index', f'%n = arith.constant {self.p} : index',
                     f'%rb = arith.constant {self.oc} : index', f'%sb = arith.constant {self.ic * self.p} : index',
                     '%sa = arith.constant 0 : index'] + CONSTANTS
        row = ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index',
               '%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index',
               '%arp = arith.muli %ar, %k : index', '%a_base = arith.addi %abat, %arp : index',
               '%c_base = arith.muli %row, %n : index']
        body = ['%a_index = arith.addi %a_base, %inner : index', '%b_base = arith.muli %inner, %n : index',
                '%b_in = arith.addi %b_base, %column : index', '%b_index = arith.addi %bbat, %b_in : index',
                f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>']
        return ('module attributes {gpu.container_module} {\n  gpu.module @device {\n' + f'''    gpu.func @{self.name}(%a: memref<{a}xf32>,
        %b: memref<{b}xf32>, %c: memref<{c}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
''' + _indent(constants, 6) + '''      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {
''' + _indent(row, 8) + '''        scf.for %column = %zero to %n step %one {
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
''' + _indent(body + _BODY_XY, 12) + f'''            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{c}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
''').encode()

    def contract(self):
        a, b, _ = self.sizes
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.m}, {'argument': 4, 'lower': self.p, 'upper': self.p},
                            {'argument': 5, 'lower': 0, 'upper': self.ic}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', a]}]},
                            {'argument': 1, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 1], 'length': ['constant', b]}]},
                            {'argument': 2, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 2], [1, 2]]}

    def caller(self, m=None, k=None):
        """A pattern caller (the witness of the source) of the active extents (default: full)."""
        m = self.m if m is None else m
        k = self.ic if k is None else k
        allocations = []
        for i, size in enumerate(self.sizes):
            allocations.append({'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                                'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2,
                                'buffer': {'kind': 'segments', 'segments': [
                                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', 0.5 if i == 0 else 0.25))}
                                     if i < 2 else {'kind': 'holes'}},
                                    {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}})
        return {'arguments': [{'allocation': i} for i in range(3)] + [{'integer': v} for v in (m, self.p, k)],
                'allocations': allocations,
                'windows': [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.sizes)]}
