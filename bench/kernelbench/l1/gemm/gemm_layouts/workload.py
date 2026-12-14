"""Ordered FP32 GEMM sources with operand layouts (#411): transposed A, transposed B and batched B.

Every output row r < rows (the rows of all batches, flattened) and column c < N starts at +0 and
receives one nearest-even FP32 `math.fma` per increasing K, on the words
  A[r*K + k]  (row-major A [rows, K])   or  A[k*M + r]  (transposed: A is [K, M]),
  B[k*N + c]  (row-major B [K, N])      or  B[c*K + k]  (transposed: B is [N, K]),
where a batched B adds (r / RB) * (K*N), RB being the rows of one batch. C is [rows, N] row-major.
A shared A (#1517, a 1x1 convolution's weight: the batched-A form with batch stride 0) reads A[(r mod RB)*K + k]
from one [RB, K] A for every batch.
These are the forms the contraction.ordered_fp32_tiles template accepts (analyses/ordered_gemm/GemmSourceTemplate.v).
"""
from dataclasses import dataclass
import json
from pathlib import Path
import struct

from bench.kernelbench.l1.gemm.irregular_matmul.workload import GPU  # noqa: F401


@dataclass(frozen=True)
class LayoutShape:
    m: int                 # output rows: all batches, flattened
    n: int
    k: int
    name: str
    a_transposed: bool = False
    b_transposed: bool = False
    batch_rows: int = 0    # rows of one batch; 0 when unbatched
    a_shape: tuple = ()    # the Model's tensor shapes (defaults: the 2D layouts)
    b_shape: tuple = ()
    shared_a: bool = False # one A [RB, K] for every batch (#1517); batched, row-major A and B only

    def __post_init__(self):
        if any(type(x) is not int or x <= 0 for x in (self.m, self.n, self.k)):
            raise ValueError('positive integer dimensions required')
        if self.batch_rows and (self.m % self.batch_rows or self.a_transposed):
            raise ValueError('a batched source has whole batches and a row-major A')
        if self.shared_a and (not self.batch_rows or self.b_transposed):
            raise ValueError('a shared A needs a batched source with a row-major B')

    @property
    def batches(self):
        return self.m // self.batch_rows if self.batch_rows else 1

    @property
    def sizes(self):
        a_rows = self.batch_rows if self.shared_a else self.m
        return (a_rows * self.k * 4, self.batches * self.k * self.n * 4, self.m * self.n * 4)

    @property
    def model_a_shape(self):
        if self.shared_a:
            return tuple(self.a_shape) or (self.batch_rows, self.k)
        return tuple(self.a_shape) or ((self.k, self.m) if self.a_transposed else (self.m, self.k))

    @property
    def model_b_shape(self):
        if self.b_shape:
            return tuple(self.b_shape)
        inner = (self.n, self.k) if self.b_transposed else (self.k, self.n)
        return ((self.batches,) + inner) if self.batch_rows else inner

    def a_index(self, r, k):
        if self.shared_a:
            return (r % self.batch_rows) * self.k + k
        return k * self.m + r if self.a_transposed else r * self.k + k

    def b_index(self, r, k, c):
        inner = c * self.k + k if self.b_transposed else k * self.n + c
        return (r // self.batch_rows) * self.k * self.n + inner if self.batch_rows else inner

    def source(self, *, arith='fma'):
        sa, sb, sc = (s // 4 for s in self.sizes)
        constants = ['%k = arith.constant {} : index'.format(self.k) if not self.a_transposed else
                     '%pa = arith.constant {} : index'.format(self.m),
                     '%n = arith.constant {} : index'.format(self.n)]
        if self.b_transposed:
            constants.append('%pb = arith.constant {} : index'.format(self.k))
        if self.batch_rows:
            constants += ['%rb = arith.constant {} : index'.format(self.batch_rows),
                          '%sb = arith.constant {} : index'.format(self.k * self.n)]
        if self.shared_a:
            constants.append('%sa = arith.constant 0 : index')
        row = []
        if self.batch_rows:
            row += ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index']
        if self.shared_a:     # the batched-A row prefix (GemmSourceTemplate gf_ab) at A batch stride 0
            row += ['%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index',
                    '%arp = arith.muli %ar, %k : index', '%a_base = arith.addi %abat, %arp : index']
        elif not self.a_transposed:
            row.append('%a_base = arith.muli %row, %k : index')
        row.append('%c_base = arith.muli %row, %n : index')
        if self.a_transposed:
            body = ['%a_base = arith.muli %inner, %pa : index', '%a_index = arith.addi %a_base, %row : index']
        else:
            body = ['%a_index = arith.addi %a_base, %inner : index']
        b_in = '%b_in' if self.batch_rows else '%b_index'
        if self.b_transposed:
            body += ['%b_base = arith.muli %column, %pb : index', f'{b_in} = arith.addi %b_base, %inner : index']
        else:
            body += ['%b_base = arith.muli %inner, %n : index', f'{b_in} = arith.addi %b_base, %column : index']
        if self.batch_rows:
            body.append('%b_index = arith.addi %bbat, %b_in : index')
        body += [f'%av = memref.load %a[%a_index] : memref<{sa}xf32>', f'%bv = memref.load %b[%b_index] : memref<{sb}xf32>']
        body += (['%next = math.fma %av, %bv, %carry : f32'] if arith == 'fma' else
                 ['%product = arith.mulf %av, %bv : f32', '%next = arith.addf %carry, %product : f32'])
        indent = lambda lines, spaces: ''.join(' ' * spaces + line + '\n' for line in lines)
        return (f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{self.name}(%a: memref<{sa}xf32>,
        %b: memref<{sb}xf32>, %c: memref<{sc}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
''' + indent(constants, 6) + '''      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {
''' + indent(row, 8) + '''        scf.for %column = %zero to %n step %one {
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
''' + indent(body, 12) + f'''            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{sc}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
''').encode()

    def contract(self):
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.m}, {'argument': 4, 'lower': self.n, 'upper': self.n},
                            {'argument': 5, 'lower': 0, 'upper': self.k}],
                'buffers': [{'argument': i, 'alignment': 4, 'readable': i < 2, 'writable': i == 2,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i < 2 else []}
                            for i, size in enumerate(self.sizes)],
                'separations': [[0, 2], [1, 2]]}

    def caller(self, m=0, k=None, *, words=None):
        """A caller with pattern inputs, or with the explicit FP32 input words [A, B] when [words] is given."""
        if k is None:
            k = self.k
        if not (0 <= m <= self.m and 0 <= k <= self.k):
            raise ValueError('active dimensions outside capacity')
        allocations = []
        for i, size in enumerate(self.sizes):
            entry = {'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                     'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2}
            if words is not None:
                payload = struct.pack('<%df' % (size // 4), *words[i]) if i < 2 else bytes([0xa5]) * size
                entry['bytes'] = list(payload + bytes([0xd0 + i]) * 16)
            else:
                entry['buffer'] = {'kind': 'segments', 'segments': [
                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', 0.5 if i == 0 else 0.25))}
                     if i < 2 else {'kind': 'holes'}},
                    {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}
            allocations.append(entry)
        result = {'arguments': [{'allocation': i} for i in range(3)] + [{'integer': v} for v in (m, self.n, k)],
                  'allocations': allocations}
        if words is None:
            result['windows'] = [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.sizes)]
        return result

    def save(self, directory):
        directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
        (directory / 'source.mlir').write_bytes(self.source())
        for name, data in [('contract.json', self.contract()), ('witness.json', self.caller())]:
            (directory / name).write_text(json.dumps(data, indent=2) + '\n')
