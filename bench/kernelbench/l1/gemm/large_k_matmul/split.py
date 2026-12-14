"""KernelBench L1 #6 as a fixed split-K source pipeline (#425).

The pinned operator is `torch.matmul(A, B)` with FP32 `A [M, K] = [256, 524288]` and
`B [K, N] = [524288, 256]`. K is split into `S` fixed slices of `KS = K/S` positions. The source
trace is:

1. `partials` (the tiled GEMM template with a batched A and a batched B, #425): for slice `q` and
   row `i`, output row `r = q*M + i` of the workspace `W [S*M, N]` is the k-ascending FMA chain
   from +0 over the slice: `W[r, c] = fma-chain_k<KS (A[i*K + q*KS + k], B[(q*KS + k)*N + c])`.
   The template reads `A[(r/M)*KS + (r mod M)*K + k]` and `B[(r/M)*(KS*N) + k*N + c]`.
   With a transposed A [K, M] (#457) it reads `A[k*M + ((r/M)*(KS*M) + r mod M)]`, the batched transposed
   A; with a transposed B [N, K] as well, `B[(r/M)*KS + c*K + k]`.
2. `reduce` (an ordered output fold): `C[i, c] = (((+0 + W[0, i, c]) + W[1, i, c]) + ...) + W[S-1, i, c]`,
   one FP32 addition per slice in increasing order.

Every output is therefore a fixed function of the inputs: S strict FMA chains of KS steps, joined
left to right. `numerical_policy` states the bound proved in `NumericalPolicy.v`.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import struct

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'
GUARD = 16


@dataclass(frozen=True)
class Split:
    m: int = 256
    n: int = 256
    k: int = 524288
    slices: int = 512
    a_transposed: bool = False   # A is [K, M] (#457)
    b_transposed: bool = False   # B is [N, K] (#457), with a transposed A

    def __post_init__(self):
        if min(self.m, self.n, self.k, self.slices) < 1 or self.k % self.slices:
            raise ValueError('positive dimensions and whole slices required')
        if self.b_transposed and not self.a_transposed:
            raise ValueError('a transposed B is served with a transposed A only')

    @property
    def model_a_shape(self):
        return (self.k, self.m) if self.a_transposed else (self.m, self.k)

    @property
    def model_b_shape(self):
        return (self.n, self.k) if self.b_transposed else (self.k, self.n)

    def a_index(self, q, i, k):
        """The A word of slice q, output row i and slice position k."""
        return (q * self.ks + k) * self.m + i if self.a_transposed else i * self.k + q * self.ks + k

    def b_index(self, q, k, c):
        return c * self.k + q * self.ks + k if self.b_transposed else (q * self.ks + k) * self.n + c

    @property
    def ks(self):
        return self.k // self.slices

    @property
    def rows(self):
        """Workspace rows: one per slice and output row."""
        return self.slices * self.m

    @property
    def sizes(self):
        """Allocation bytes: A, B, the partial workspace W, C."""
        return [self.m * self.k * 4, self.k * self.n * 4, self.rows * self.n * 4, self.m * self.n * 4]

    def transposed_partials_source(self):
        """The batched transposed A (#457): workspace row r = q*M + i of slice q reads A[(q*KS + k)*M + i]
        and B[(q*KS + k)*N + c], or B[c*K + q*KS + k] when B is transposed."""
        a, b, w = (size // 4 for size in self.sizes[:3])
        constants = [f'%pa = arith.constant {self.m} : index', f'%n = arith.constant {self.n} : index']
        if self.b_transposed:
            constants.append(f'%pb = arith.constant {self.k} : index')
        constants += [f'%rb = arith.constant {self.m} : index',
                      f'%sb = arith.constant {self.ks if self.b_transposed else self.ks * self.n} : index',
                      f'%sa = arith.constant {self.ks * self.m} : index']
        row = ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index',
               '%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index',
               '%a_base = arith.addi %abat, %ar : index', '%c_base = arith.muli %row, %n : index']
        body = ['%a_kp = arith.muli %inner, %pa : index', '%a_index = arith.addi %a_kp, %a_base : index']
        if self.b_transposed:
            body += ['%b_base = arith.muli %column, %pb : index', '%b_in = arith.addi %b_base, %inner : index']
        else:
            body += ['%b_base = arith.muli %inner, %n : index', '%b_in = arith.addi %b_base, %column : index']
        body += ['%b_index = arith.addi %bbat, %b_in : index',
                 f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>',
                 '%next = math.fma %av, %bv, %carry : f32']
        indent = lambda lines, spaces: ''.join(' ' * spaces + line + '\n' for line in lines)
        return (HEADER + f'''    gpu.func @split_partials(%a: memref<{a}xf32>,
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

    def partials_source(self):
        if self.a_transposed:
            return self.transposed_partials_source()
        a, b, w = (s // 4 for s in self.sizes[:3])
        return (HEADER + f'''    gpu.func @split_partials(%a: memref<{a}xf32>,
        %b: memref<{b}xf32>, %c: memref<{w}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %k = arith.constant {self.k} : index
      %n = arith.constant {self.n} : index
      %rb = arith.constant {self.m} : index
      %sb = arith.constant {self.ks * self.n} : index
      %sa = arith.constant {self.ks} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {{
        %bq = arith.divui %row, %rb : index
        %bbat = arith.muli %bq, %sb : index
        %ar = arith.remui %row, %rb : index
        %abat = arith.muli %bq, %sa : index
        %arp = arith.muli %ar, %k : index
        %a_base = arith.addi %abat, %arp : index
        %c_base = arith.muli %row, %n : index
        scf.for %column = %zero to %n step %one {{
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {{
            %a_index = arith.addi %a_base, %inner : index
            %b_base = arith.muli %inner, %n : index
            %b_in = arith.addi %b_base, %column : index
            %b_index = arith.addi %bbat, %b_in : index
            %av = memref.load %a[%a_index] : memref<{a}xf32>
            %bv = memref.load %b[%b_index] : memref<{b}xf32>
            %next = math.fma %av, %bv, %carry : f32
            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{w}xf32>
        }}
      }}
''' + FOOTER).encode()

    def reduce_source(self):
        w, c = self.sizes[2] // 4, self.sizes[3] // 4
        return (HEADER + f'''    gpu.func @split_reduce(%w: memref<{w}xf32>, %out: memref<{c}xf32>, %rows: index) kernel {{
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

    def partials_contract(self):
        a, b, w = self.sizes[:3]
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.rows}, {'argument': 4, 'lower': self.n, 'upper': self.n},
                            {'argument': 5, 'lower': 0, 'upper': self.ks}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', a]}]},
                            {'argument': 1, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 1], 'length': ['constant', b]}]},
                            {'argument': 2, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 2], [1, 2]]}

    def reduce_contract(self):
        w = self.sizes[2]
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 2, 'lower': 0, 'upper': self.m}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', w]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}

    def bindings(self):
        """Pipeline bindings: the shared allocations A, B, W, C and the immutable scalars."""
        return ([{'argument': 0}, {'argument': 1}, {'argument': 2}, {'index': self.rows}, {'index': self.n},
                 {'index': self.ks}],
                [{'argument': 2}, {'argument': 3}, {'index': self.m}])

    def shared_caller(self, *, words=None):
        """A, B, the workspace W and C. Inputs are patterns, or the explicit FP32 words [A, B]; the
        workspace is pattern-initialized (the pipeline checker requires every read region at setup)."""
        patterns = (list(struct.pack('<f', 0.5)), list(struct.pack('<f', 0.25)), [0x5a], [0xa5])
        allocations = []
        for identity, size in enumerate(self.sizes):
            entry = {'identity': identity, 'base': (identity + 1) << 40, 'virtual_base': (identity + 1) << 40,
                     'size': size + GUARD, 'live': True, 'readable': True, 'writable': identity >= 2}
            if words is not None and identity < 2:
                entry['bytes'] = list(struct.pack('<%df' % (size // 4), *words[identity]) + bytes([0xd0 + identity]) * GUARD)
            else:
                entry['buffer'] = {'kind': 'segments', 'segments': [
                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': patterns[identity]}},
                    {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}
            allocations.append(entry)
        return {'arguments': [{'allocation': i} for i in range(4)], 'allocations': allocations}

    def stage_witness(self, caller, stage):
        """The caller of one stage: its allocations of the shared caller, renumbered, and its scalars."""
        result = {'arguments': [], 'allocations': []}
        for binding in self.bindings()[stage]:
            if 'index' in binding:
                result['arguments'].append({'integer': binding['index']})
                continue
            old = caller['arguments'][binding['argument']]['allocation']
            entry = json.loads(json.dumps(caller['allocations'][old]))
            entry['identity'] = len(result['allocations'])
            entry['writable'] = (stage == 0 and old == 2) or (stage == 1 and old == 3)
            result['arguments'].append({'allocation': entry['identity']})
            result['allocations'].append(entry)
        return result

    def save(self, directory):
        directory = Path(directory)
        caller = self.shared_caller()
        for stage, (name, source, contract) in enumerate((('partials', self.partials_source(), self.partials_contract()),
                                                         ('reduce', self.reduce_source(), self.reduce_contract()))):
            target = directory / name
            target.mkdir(parents=True, exist_ok=True)
            (target / 'source.mlir').write_bytes(source)
            (target / 'contract.json').write_text(json.dumps(contract, indent=2) + '\n')
            (target / 'witness.json').write_text(json.dumps(self.stage_witness(caller, stage), indent=2) + '\n')
        (directory / 'pipeline.witness.json').write_text(json.dumps(caller, indent=2) + '\n')


ORIGINAL = Split()


def gamma(n, u=2.0 ** -24):
    return n * u / (1 - n * u)


def numerical_policy(split=ORIGINAL):
    """The proved bound (NumericalPolicy.v): every output path has at most KS + S - 1 roundings."""
    n = split.ks + split.slices - 1
    return {'order': f'{split.slices} slices of {split.ks} k-ascending FMAs from +0, joined left to right from +0',
            'roundings_per_path': n, 'gamma': gamma(n),
            'bound': '|C - sum_k a_k b_k| <= gamma_n * sum_k |a_k b_k| + n * 2^-150, for all finite FP32 inputs '
                     'whose output is finite',
            'criterion': 'atol = rtol = 1e-4: met when sum_k |a_k b_k| = |sum_k a_k b_k| (non-negative words, as '
                         'torch.rand gives), since gamma_n < 1e-4; the agreement with the cuBLAS Model is measured'}
