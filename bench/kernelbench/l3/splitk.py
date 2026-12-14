"""Split-K sources for a Linear-layout addmm (A [M, K] row-major, B = W^T with W [N, K] row-major).

The #425 split-K source pipeline (bench/kernelbench/l1/gemm/large_k_matmul/split.py) with the batched
transposed B of #457 over a row-major batched A, and an optional straight-line tail in the reduce stage:

1. `partials`: workspace row r = q*M + i (slice q, output row i) is the k-ascending chain over the slice,
   reading A[(r/M)*KS + (r mod M)*K + k] and B[(r/M)*KS + c*K + k]. Body: the strict FP32 FMA (pass
   `contraction.ordered_fp32_tiles`) or the split-TF32 body of #433 (pass `contraction.split_tf32_mma`, a
   `a100-tf32-mma/v1` budget stage).
3. `TransposedSplit` (few rows M, e.g. a batch of 10): the partials compute C^T = W A^T with LinearSplit(m=N,
   n=M), so the tiles cover the N features and split-K applies; workspace row q*N + j holds slice q of output
   column j. Its reduce reads the workspace transposed and stores C row-major with the same tail.
2. `reduce`: C[i, c] = tail(((+0 + W[0, i, c]) + ...) + W[S-1, i, c]), mapped by `loop.map_output_folds`.
   The tail is the addmm bias (`+ bias[c]`) and the stages fused after it (for example ReLU), written with the
   construction kernels' FP32 operations.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from bench.kernelbench.l1.gemm.split_tf32.workload import SPLIT_BODY, CONSTANTS

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


@dataclass(frozen=True)
class LinearSplit:
    m: int
    n: int
    k: int
    slices: int
    body: str = 'fma'                  # 'fma' (strict) or 'split' (3xTF32)
    tail: tuple = ('bias',)            # reduce tail: 'bias', then elementwise names of TAILS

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
        """Elements of A, B, the workspace W, C and the bias."""
        return {'a': self.m * self.k, 'b': self.n * self.k, 'w': self.rows * self.n, 'c': self.m * self.n, 'bias': self.n}

    def partials_source(self):
        a, b, w = self.words['a'], self.words['b'], self.words['w']
        body = ['%a_index = arith.addi %a_base, %inner : index', '%b_base = arith.muli %column, %pb : index',
                '%b_in = arith.addi %b_base, %inner : index', '%b_index = arith.addi %bbat, %b_in : index',
                f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>']
        body += SPLIT_BODY if self.body == 'split' else ['%next = math.fma %av, %bv, %carry : f32']
        constants = [f'%k = arith.constant {self.k} : index', f'%n = arith.constant {self.n} : index',
                     f'%pb = arith.constant {self.k} : index', f'%rb = arith.constant {self.m} : index',
                     f'%sb = arith.constant {self.ks} : index', f'%sa = arith.constant {self.ks} : index']
        if self.body == 'split':
            constants += CONSTANTS
        row = ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index',
               '%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index',
               '%arp = arith.muli %ar, %k : index', '%a_base = arith.addi %abat, %arp : index',
               '%c_base = arith.muli %row, %n : index']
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

    def partials_contract(self):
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

    def tail_lines(self):
        """The reduce tail over %total, ending in %value; and whether it reads the bias."""
        lines, value, bias = [], '%total', False
        for i, step in enumerate(self.tail):
            if step == 'bias':
                bias = True
                lines += [f'%bias_v = memref.load %bias[%column] : memref<{self.n}xf32>',
                          f'%t{i} = arith.addf {value}, %bias_v : f32']
            elif step == 'relu':
                lines += [f'%p{i} = arith.cmpf ole, {value}, %f0 : f32', f'%t{i} = arith.select %p{i}, %f0, {value} : f32']
            elif step in ('tanh', 'sigmoid') or str(step).startswith('hardtanh'):
                # the elementwise stage's operations (lower.unary_body: the declared fp32-exp-approx/v1 forms),
                # its constants defined in place so the root (and the reduce's row-loop site) is unchanged
                import re
                import lower
                body, constants = lower.unary_body(*lower.tail_kind(step))
                names = {name: f'%u{i}_{name[1:]}' for name in constants}

                def rename(match, i=i, value=value, names=names):
                    token = match.group(0)
                    return names.get(token) or (value if token == '%x0' else f'%t{i}' if token == '%r' else f'%u{i}_{token[1:]}')
                lines += [f'{names[name]} = arith.constant 0x{word:08X} : f32' for name, word in constants.items()]
                lines += [re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', rename, line) for line in body]
            else:
                raise ValueError(f'unknown tail step {step}')
            value = f'%t{i}'
        return lines, value, bias

    def reduce_source(self):
        w, c = self.words['w'], self.words['c']
        lines, value, bias = self.tail_lines()
        extra = f', %bias: memref<{self.n}xf32>' if bias else ''
        return (HEADER + f'''    gpu.func @split_reduce(%w: memref<{w}xf32>, %out: memref<{c}xf32>{extra}, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %slices = arith.constant {self.slices} : index
      %n = arith.constant {self.n} : index
      %slice_pitch = arith.constant {self.m * self.n} : index
      %initial = arith.constant 0.0 : f32
      %f0 = arith.constant 0x00000000 : f32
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
''' + indent(lines, 10) + f'''          %out_index = arith.addi %base, %column : index
          memref.store {value}, %out[%out_index] : memref<{c}xf32>
        }}
      }}
''' + FOOTER).encode()

    def reduce_contract(self):
        w = 4 * self.words['w']
        _, _, bias = self.tail_lines()
        buffers = [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                    'initialized': [{'start': ['view_offset', 0], 'length': ['constant', w]}]},
                   {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}]
        separations = [[0, 1]]
        if bias:
            buffers.append({'argument': 2, 'alignment': 4, 'readable': True, 'writable': False,
                            'initialized': [{'start': ['view_offset', 2], 'length': ['constant', 4 * self.n]}]})
            separations.append([1, 2])
        return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': len(buffers), 'lower': 0, 'upper': self.m}],
                'buffers': buffers, 'separations': separations}


def _lower():
    import lower          # lower imports nothing from here; imported late to keep this module standalone
    return lower


@dataclass(frozen=True)
class TransposedSplit:
    m: int
    n: int
    k: int
    slices: int
    tail: tuple = ('bias',)

    @property
    def inner(self):            # the partials of C^T: rows = slices * N, columns = M
        return LinearSplit(self.n, self.m, self.k, self.slices)

    def partials_kernel(self, tile, a, w, ws):
        s = self.inner
        words = s.words
        return _lower().Kernel(
            family='gemm_partials', source=s.partials_source(), contract=s.partials_contract(),
            witness=_lower().witness([(4 * words['a'], False), (4 * words['b'], False), (4 * words['w'], True)], [s.rows, s.n, s.ks]),
            steps=[('contraction.ordered_fp32_tiles', [], list(tile), [])],
            arguments=[('buffer', *w), ('buffer', *a), ('buffer', ws, 0), ('integer', s.rows), ('integer', s.n), ('integer', s.ks)],
            notes={'m': self.m, 'n': self.n, 'k': self.k, 'slices': self.slices, 'transposed': True})

    def reduce_source(self):
        w, c, m, n = self.slices * self.m * self.n, self.m * self.n, self.m, self.n
        lines, value, bias = LinearSplit(m, n, self.k, self.slices, tail=self.tail).tail_lines()
        extra = f', %bias: memref<{n}xf32>' if bias else ''
        return (HEADER + f'''    gpu.func @split_reduce_t(%w: memref<{w}xf32>, %out: memref<{c}xf32>{extra}, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %slices = arith.constant {self.slices} : index
      %n = arith.constant {n} : index
      %m = arith.constant {m} : index
      %slice_pitch = arith.constant {m * n} : index
      %initial = arith.constant 0.0 : f32
      %f0 = arith.constant 0x00000000 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %n : index
        scf.for %column = %zero to %n step %one {{
          %cm = arith.muli %column, %m : index
          %ws_base = arith.addi %cm, %row : index
          %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %slice, %slice_pitch : index
            %index = arith.addi %ws_base, %offset : index
            %x = memref.load %w[%index] : memref<{w}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
''' + indent(lines, 10) + f'''          %out_index = arith.addi %base, %column : index
          memref.store {value}, %out[%out_index] : memref<{c}xf32>
        }}
      }}
''' + FOOTER).encode()

    def reduce_kernel(self, steps, ws, out, bias):
        # same contract shape as LinearSplit.reduce_contract (workspace words, out, bias, rows <= M)
        contract = LinearSplit(self.m, self.n, self.k, self.slices, tail=self.tail).reduce_contract()
        words = self.slices * self.m * self.n
        return _lower().Kernel(
            family='gemm_reduce', source=self.reduce_source(), contract=contract,
            witness=_lower().witness([(4 * words, False), (4 * self.m * self.n, True), (4 * self.n, False)], [self.m]),
            steps=steps, arguments=[('buffer', ws, 0), ('buffer', *out), ('buffer', *bias), ('integer', self.m)],
            notes={'m': self.m, 'n': self.n, 'slices': self.slices, 'tail': list(self.tail[1:]), 'transposed': True})
