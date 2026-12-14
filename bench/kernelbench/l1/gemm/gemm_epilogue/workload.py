"""Ordered FP32 GEMM sources with a general scalar epilogue (contraction.ordered_fp32_tiles_epilogue).

The source is the row-major-A ordered GEMM of kernelbench_gemm_layouts with straight-line FP32 operations
between the fold and the single store (analyses/ordered_gemm/GemmEpilogueTemplate.v). Extra read-only views
follow C in the argument list; an epilogue loads them at the column, the row or the output index.

An epilogue is a list of steps over named values. ``dot`` is the accumulator; literals are floats:
  ('load', name, view, 'column' | 'row' | 'output')
  ('add' | 'sub' | 'mul' | 'div', name, a, b)
  ('fma', name, a, b, c)
  ('cmp', name, predicate, a, b)     (predicate: ogt, ole or uno, as source intake admits)
  ('select', name, condition, a, b)
The stored value is the last step's name.
"""
from dataclasses import dataclass, field
import struct

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

PASS = 'contraction.ordered_fp32_tiles_epilogue'
MARK = b'%kgt_'


def f32_word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


@dataclass(frozen=True)
class EpilogueShape:
    m: int
    n: int
    k: int
    name: str
    views: tuple = ()            # (view name, 'column' | 'row' | 'output') in argument order after C
    steps: tuple = ()
    b_transposed: bool = True
    a_transposed: bool = field(default=False, kw_only=True)
    batch_rows: int = field(default=0, kw_only=True)

    @property
    def layout(self):
        return LayoutShape(self.m, self.n, self.k, self.name, a_transposed=self.a_transposed,
                           b_transposed=self.b_transposed, batch_rows=self.batch_rows)

    def view_words(self, kind):
        return {'column': self.n, 'row': self.m, 'output': self.m * self.n}[kind]

    @property
    def sizes(self):
        return self.layout.sizes + tuple(4 * self.view_words(kind) for _, kind in self.views)

    def epilogue_lines(self):
        literals = {}
        lines = []
        names = {'dot': '%dot'}

        def operand(value):
            if isinstance(value, str):
                return names[value]
            word = f32_word(value)
            literals.setdefault(word, f'%lit{word:08x}')
            return literals[word]

        outputs = 0
        for step in self.steps:
            op, name = step[0], step[1]
            result = f'%e_{name}'
            if op == 'load':
                view, kind = step[2], step[3]
                words = 4 * self.view_words(dict(self.views)[view]) // 4
                if kind == 'output':
                    outputs += 1
                    index = f'%o{outputs}'
                    lines.append(f'{index} = arith.addi %c_base, %column : index')
                else:
                    index = {'column': '%column', 'row': '%row'}[kind]
                lines.append(f'{result} = memref.load %{view}[{index}] : memref<{words}xf32>')
            elif op in ('add', 'sub', 'mul', 'div'):
                lines.append(f'{result} = arith.{op}f {operand(step[2])}, {operand(step[3])} : f32')
            elif op == 'fma':
                lines.append(f'{result} = math.fma {operand(step[2])}, {operand(step[3])}, {operand(step[4])} : f32')
            elif op == 'cmp':
                lines.append(f'{result} = arith.cmpf {step[2]}, {operand(step[3])}, {operand(step[4])} : f32')
            elif op == 'select':
                lines.append(f'{result} = arith.select {operand(step[2])}, {operand(step[3])}, {operand(step[4])} : f32')
            else:
                raise ValueError(f'unknown epilogue step {op}')
            names[name] = result
        constants = [f'{n} = arith.constant 0x{w:08X} : f32' for w, n in literals.items()]
        return constants, lines, names[self.steps[-1][1]]

    def source(self, *, arith='fma'):
        text = self.layout.source(arith=arith).decode()
        constants, lines, value = self.epilogue_lines()
        sc = self.m * self.n
        extra = ''.join(f', %{view}: memref<{self.view_words(kind)}xf32>' for view, kind in self.views)
        text = text.replace(f'%c: memref<{sc}xf32>,', f'%c: memref<{sc}xf32>{extra},', 1)
        text = text.replace('      %initial = arith.constant 0.0 : f32\n',
                            '      %initial = arith.constant 0.0 : f32\n' + ''.join(f'      {c}\n' for c in constants), 1)
        store = f'          %c_index = arith.addi %c_base, %column : index\n          memref.store %dot, %c[%c_index]'
        assert store in text
        text = text.replace(store, ''.join(f'          {line}\n' for line in lines) +
                            f'          %c_index = arith.addi %c_base, %column : index\n          memref.store {value}, %c[%c_index]', 1)
        return text.encode()

    def contract(self):
        count = 3 + len(self.views)
        buffers = [{'argument': i, 'alignment': 4, 'readable': i != 2, 'writable': i == 2,
                    'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i != 2 else []}
                   for i, size in enumerate(self.sizes)]
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': count, 'lower': 0, 'upper': self.m},
                            {'argument': count + 1, 'lower': self.n, 'upper': self.n},
                            {'argument': count + 2, 'lower': 0, 'upper': self.k}],
                'buffers': buffers,
                'separations': [[i, 2] if i < 2 else [2, i] for i in range(count) if i != 2]}

    def caller(self, m=None, k=None, *, words=None):
        m = self.m if m is None else m
        k = self.k if k is None else k
        allocations = []
        for i, size in enumerate(self.sizes):
            entry = {'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                     'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2}
            if words is not None and i != 2:
                payload = struct.pack('<%df' % (size // 4), *words[i if i < 2 else i - 1])
            elif words is not None:
                payload = bytes([0xa5]) * size
            if words is not None:
                entry['bytes'] = list(payload + bytes([0xd0 + i]) * 16)
            else:
                entry['buffer'] = {'kind': 'segments', 'segments': [
                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', 0.5 if i != 2 else 0.0))}
                     if i != 2 else {'kind': 'holes'}},
                    {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}
            allocations.append(entry)
        count = 3 + len(self.views)
        result = {'arguments': [{'allocation': i} for i in range(count)] + [{'integer': v} for v in (m, self.n, k)],
                  'allocations': allocations}
        if words is None:
            result['windows'] = [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.sizes)]
        return result


# Epilogues of Level 2 and Level 3 linear layers.
BIAS_RELU = ((('bias', 'column'),),
             (('load', 'b', 'bias', 'column'), ('add', 'v', 'dot', 'b'), ('cmp', 'p', 'ogt', 'v', 0.0),
              ('select', 'r', 'p', 'v', 0.0)))
BIAS_SCALE_RESIDUAL = ((('bias', 'column'), ('residual', 'output')),
                       (('load', 'b', 'bias', 'column'), ('add', 'v', 'dot', 'b'), ('mul', 's', 'v', 0.5),
                        ('load', 'x', 'residual', 'output'), ('add', 'r', 's', 'x')))
CLAMP_DIVIDE = ((),
                (('sub', 'v', 'dot', 0.25), ('cmp', 'low', 'ole', 'v', -1.0), ('select', 'a', 'low', -1.0, 'v'),
                 ('cmp', 'high', 'ogt', 'a', 1.0), ('select', 'b', 'high', 1.0, 'a'), ('div', 'r', 'b', 3.0)))
