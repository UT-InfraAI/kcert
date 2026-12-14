"""Split-K partials sources with the single-TF32 body for contraction.tf32_mma_gemm (batched A).

The #425 split-K partials layout (study/compiler_requests/l3-autotune/splitk.py, LinearSplit) with the single-TF32
body of kernelbench_tf32_wgmma: workspace row r = q*M + i (slice q, output row i) is the k-ascending chain over
the slice, reading A[(r/M)*KS + (r mod M)*K + k] and either:
- TN (`b_transposed=True`, default): B[(r/M)*KS + c*K + k] (B [N, K] row-major, SB = KS)
- NN (`b_transposed=False`): B[(r/M)*(KS*N) + k*N + c] (B [K, N] row-major, SB = KS*N)
with ar = rna(a), br = rna(b), acc = fma(ar, br, acc) from +0. The source is a batched GEMM whose
batches are the slices: RB = M rows per batch, an A batch stride SA = KS and a B batch stride SB.
"""
from dataclasses import dataclass
import copy
import json
import math
import struct
from pathlib import Path

from bench.kernelbench.l1.gemm.split_tf32.workload import CONSTANTS, rna_lines

# The single-TF32 step of kernelbench_tf32_wgmma, with result names that keep clear of the row prefix (%ar).
TF32_BODY = rna_lines('av', 'xa') + rna_lines('bv', 'xb') + ['%next = math.fma %xa, %xb, %carry : f32']

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'
REDUCE_SITE = 6
REDUCE_BLOCK = 256


def indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


def choose_split_k_slices(
    m: int,
    n: int,
    k: int,
    *,
    k_limit: int = 16384,
    target_tiles: int = 256,
    max_slices: int = 512,
) -> int:
    """Choose a verified Split-K slice count S dividing K such that K // S <= k_limit
    and S * ceil(M/128) * ceil(N/128) reaches at least `target_tiles` when possible."""
    if k <= 0 or k_limit <= 0:
        raise ValueError('positive k and k_limit required')
    tiles_per_slice = max(1, math.ceil(m / 128) * math.ceil(n / 128))
    min_slices = max(1, math.ceil(k / k_limit))
    if min_slices == 1 and tiles_per_slice >= target_tiles:
        return 1
    wanted = max(min_slices, math.ceil(target_tiles / tiles_per_slice))
    divisors = sorted(
        d for d in range(min_slices, min(k, max_slices) + 1) if k % d == 0
    )
    if not divisors:
        # Fallback: find the smallest divisor of k >= min_slices even if > max_slices
        for d in range(min_slices, k + 1):
            if k % d == 0:
                return d
        raise ValueError(f'no divisor of K={k} satisfies K/S <= {k_limit}')
    for d in divisors:
        if d >= wanted:
            return d
    return divisors[-1]


def reduce_plan(m: int, n: int, slices: int, block: int = REDUCE_BLOCK):
    """Exact ordered reduction schedule for `split_reduce` (one block per row)."""
    fold = [REDUCE_SITE, 1, 0]
    unroll = min(slices, 16)
    return [
        ('index.narrow_readonly', fold, [32], []),
        ('loop.unroll_hint', fold, [unroll], []),
        ('loop.map_output_folds', [REDUCE_SITE], [m, block], []),
    ]


@dataclass(frozen=True)
class Tf32SplitK:
    m: int           # output rows (one slice)
    n: int
    k: int           # the full K: the row pitch of A (and B when b_transposed=True)
    slices: int
    name: str = 'split_partials'
    b_transposed: bool = True

    def __post_init__(self):
        if self.k % self.slices:
            raise ValueError('whole slices required')

    @property
    def ks(self):
        return self.k // self.slices

    @property
    def rows(self):
        return self.slices * self.m

    @property
    def words(self):
        return {'a': self.m * self.k, 'b': self.n * self.k, 'w': self.rows * self.n, 'c': self.m * self.n}

    @property
    def sizes(self):
        return (4 * self.words['a'], 4 * self.words['b'], 4 * self.words['w'])

    def a_index(self, r, k):
        return (r // self.m) * self.ks + (r % self.m) * self.k + k

    def b_index(self, r, k, c):
        if self.b_transposed:
            return (r // self.m) * self.ks + c * self.k + k
        return (r // self.m) * (self.ks * self.n) + k * self.n + c

    def source(self):
        a, b, w = self.words['a'], self.words['b'], self.words['w']
        if self.b_transposed:
            body = ['%a_index = arith.addi %a_base, %inner : index', '%b_base = arith.muli %column, %pb : index',
                    '%b_in = arith.addi %b_base, %inner : index', '%b_index = arith.addi %bbat, %b_in : index',
                    f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>']
            constants = [f'%k = arith.constant {self.k} : index', f'%n = arith.constant {self.n} : index',
                         f'%pb = arith.constant {self.k} : index', f'%rb = arith.constant {self.m} : index',
                         f'%sb = arith.constant {self.ks} : index', f'%sa = arith.constant {self.ks} : index'] + CONSTANTS
        else:
            body = ['%a_index = arith.addi %a_base, %inner : index', '%b_base = arith.muli %inner, %n : index',
                    '%b_in = arith.addi %b_base, %column : index', '%b_index = arith.addi %bbat, %b_in : index',
                    f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>']
            constants = [f'%k = arith.constant {self.k} : index', f'%n = arith.constant {self.n} : index',
                         f'%rb = arith.constant {self.m} : index',
                         f'%sb = arith.constant {self.ks * self.n} : index', f'%sa = arith.constant {self.ks} : index'] + CONSTANTS
        body += TF32_BODY
        row = ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index',
               '%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index',
               '%arp = arith.muli %ar, %k : index', '%a_base = arith.addi %abat, %arp : index',
               '%c_base = arith.muli %row, %n : index']
        return (HEADER + f'''    gpu.func @{self.name}(%a: memref<{a}xf32>,
        %b: memref<{b}xf32>, %c: memref<{w}xf32>,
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
          memref.store %dot, %c[%c_index] : memref<{w}xf32>
        }}
      }}
''' + FOOTER).encode()

    def reduce_source(self, name: str = 'split_reduce'):
        w, c = self.words['w'], self.words['c']
        return (HEADER + f'''    gpu.func @{name}(%w: memref<{w}xf32>, %out: memref<{c}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %slices = arith.constant {self.slices} : index
      %n = arith.constant {self.n} : index
      %slice_pitch = arith.constant {self.m * self.n} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %n : index
        scf.for %column = %zero to %n step %one {{
          %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %slice, %slice_pitch : index
            %slice_base = arith.addi %base, %offset : index
            %index = arith.addi %slice_base, %column : index
            %x = memref.load %w[%index] : memref<{w}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %base, %column : index
          memref.store %total, %out[%out_index] : memref<{c}xf32>
        }}
      }}
''' + FOOTER).encode()

    def contract(self):
        a, b = 4 * self.words['a'], 4 * self.words['b']
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.rows}, {'argument': 4, 'lower': self.n, 'upper': self.n},
                            {'argument': 5, 'lower': 0, 'upper': self.ks}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', a]}]},
                            {'argument': 1, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 1], 'length': ['constant', b]}]},
                            {'argument': 2, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 2], [1, 2]]}

    def premised_contract(self, power: int = 54):
        ct = copy.deepcopy(self.contract())
        ct['schema'] = 'kcert.source-contract/v2'
        ct['values'] = [
            {'argument': 0, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': power},
            {'argument': 1, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': power},
            {'argument': 0, 'kind': 'no-subnormal', 'format': 'f32'},
            {'argument': 1, 'kind': 'no-subnormal', 'format': 'f32'},
        ]
        return ct

    def reduce_contract(self):
        w = 4 * self.words['w']
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 2, 'lower': 0, 'upper': self.m}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', w]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}

    def caller(self):
        """A pattern caller of the full extents (the witness of the source)."""
        allocations = []
        for i, size in enumerate(self.sizes):
            allocations.append({'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                                'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2,
                                'buffer': {'kind': 'segments', 'segments': [
                                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', 0.5 if i == 0 else 0.25))}
                                     if i < 2 else {'kind': 'holes'}},
                                    {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}})
        return {'arguments': [{'allocation': i} for i in range(3)] + [{'integer': v} for v in (self.rows, self.n, self.ks)],
                'allocations': allocations,
                'windows': [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.sizes)]}

    def save(self, directory):
        directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
        (directory / 'source.mlir').write_bytes(self.source())
        for name, data in [('contract.json', self.contract()), ('witness.json', self.caller())]:
            (directory / name).write_text(json.dumps(data, indent=2) + '\n')
