"""The pre-split split-TF32 wgmma GEMM with a scalar epilogue fused into its accumulator store (#1013).

The source is the pre-split GEMM of presplit_gemm.py with a straight-line epilogue between its fold and its store
(analyses/ordered_gemm/GemmPresplitEpilogueTemplate.v): a Linear bias loaded at the output's column, then the chain
of elementwise steps, each one strict FP32 operation or selection (the epilogue language of
analyses/epilogue/ScalarEpilogue.v):

    dot = <the pre-split chain of output (r, c)>
    v = dot + bias[c];  v = <step>(v); ...
    C[r*N + c] = v

Steps: ('relu',) is max(v, +0) as `cmpf ogt` and `select`; ('mul', s) multiplies by the FP32 literal s; ('add', s)
adds it. With `contraction.tf32_wgmma [grid] ["presplit"]` the pass maps the stage as the plain pre-split GEMM
(forms/tf32_wgmma/Extension.v `wgpe_source_plan`) and native emission prints the pre-split kernel with the epilogue at
its accumulator store (emit/WgmmaPresplitEpiloguePrinter.v). The stage relation is
`presplit-tf32-wgmma-epilogue-output-budget/v1` (Tf32PipelineStage.wpe_mixed_stage_sound): the epilogue of words within
the pre-split budget of the declared chain.

The arguments are those of presplit_gemm.py with the bias after C: a, b, c, bias, active_m, active_n, active_k.

`PresplitEpiloguePipeline` is presplit_pipeline.py's pipeline with this GEMM: presplit(A), presplit(B), the fused GEMM,
which reads W_A and W_B through {'stage': 0} and {'stage': 1} and the caller's bias (argument 7).
"""
from __future__ import annotations

from dataclasses import dataclass
import struct

from bench.kernelbench.l1.gemm.tf32_wgmma import presplit
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit_gemm import PresplitGemmShape
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit_pipeline import (
    PresplitPipeline, A, B, W_A, W_B, C, ACTIVE_M, ACTIVE_K, POLICY, PASS, PROFILE)

STEPS = ('relu', 'mul', 'add')
BIAS = 7                    # the caller argument of the bias in the pipeline (allocation 5)
BIAS_ALLOCATION = 5
GEMM_PRODUCERS = [{'stage': 0}, {'stage': 1}, None, 'caller', None, None, None]
RELATION = 'presplit-tf32-wgmma-epilogue-output-budget/v1'


def f32_literal(x: float) -> str:
    """A decimal FP32 literal; only values FP32 holds exactly."""
    if struct.unpack('<f', struct.pack('<f', x))[0] != x:
        raise ValueError(f'{x!r} is not an FP32 value')
    return repr(float(x))


@dataclass(frozen=True)
class PresplitEpilogueShape(PresplitGemmShape):
    """The pre-split GEMM with `dot + bias[c]` and then `steps` before its store."""
    steps: tuple = (('relu',),)
    name: str = 'kernelbench_tf32_wgmma_presplit_epilogue'

    def __post_init__(self):
        super().__post_init__()
        if self.batch_rows:
            raise ValueError('the epilogue form is unbatched here')
        for step in self.steps:
            if not step or step[0] not in STEPS or (step[0] == 'relu') != (len(step) == 1):
                raise ValueError(f'unknown epilogue step {step!r}')

    @property
    def buffers(self):
        """Bytes of the A workspace, the B workspace, C and the bias."""
        return self.sizes + (4 * self.n,)

    def epilogue_lines(self):
        """The epilogue and the literals it reads (root constants)."""
        literals, lines, value = [], [f'%ep_bias = memref.load %bias[%column] : memref<{self.n}xf32>',
                                      '%ep_v0 = arith.addf %dot, %ep_bias : f32'], '%ep_v0'
        for i, step in enumerate(self.steps, start=1):
            out = f'%ep_v{i}'
            if step[0] == 'relu':
                lines += [f'%ep_k{i} = arith.cmpf ogt, {value}, %initial : f32',
                          f'{out} = arith.select %ep_k{i}, {value}, %initial : f32']
            else:
                literals.append(f'%ep_s{i} = arith.constant {f32_literal(step[1])} : f32')
                op = 'mulf' if step[0] == 'mul' else 'addf'
                lines.append(f'{out} = arith.{op} {value}, %ep_s{i} : f32')
            value = out
        return literals, lines, value

    def source(self, **variants):
        text = super().source(**variants).decode()
        sa, sb, sc = (s // 4 for s in self.sizes)
        literals, lines, value = self.epilogue_lines()
        replacements = [
            (f'%c: memref<{sc}xf32>,\n        %active_m',
             f'%c: memref<{sc}xf32>, %bias: memref<{self.n}xf32>,\n        %active_m'),
            ('      %initial = arith.constant 0.0 : f32\n',
             '      %initial = arith.constant 0.0 : f32\n' + ''.join('      ' + line + '\n' for line in literals)),
            ('          %c_index = arith.addi %c_base, %column : index\n'
             f'          memref.store %dot, %c[%c_index] : memref<{sc}xf32>\n',
             ''.join('          ' + line + '\n' for line in lines) +
             '          %c_index = arith.addi %c_base, %column : index\n'
             f'          memref.store {value}, %c[%c_index] : memref<{sc}xf32>\n')]
        for before, after in replacements:
            if text.count(before) != 1:
                raise AssertionError('pre-split GEMM template changed')
            text = text.replace(before, after)
        return text.encode()

    def contract(self, *, k_upper=None):
        sizes = self.buffers
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 4, 'lower': 0, 'upper': self.m}, {'argument': 5, 'lower': self.n, 'upper': self.n},
                            {'argument': 6, 'lower': 0, 'upper': self.k if k_upper is None else k_upper}],
                'buffers': [{'argument': i, 'alignment': 16, 'readable': i != 2, 'writable': i == 2,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i != 2 else []}
                            for i, size in enumerate(sizes)],
                'separations': [[0, 2], [1, 2], [3, 2]]}

    def caller(self, m=None, k=None, *, words=None):
        m = self.m if m is None else m
        k = self.k if k is None else k
        if not (0 <= m <= self.m and 0 <= k <= self.k):
            raise ValueError('active dimensions outside capacity')
        allocations = []
        for i, size in enumerate(self.buffers):
            entry = {'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                     'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2}
            value = {0: 0.5, 1: 0.25, 3: -0.125}.get(i)
            entry['buffer'] = {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', value))}
                 if value is not None else {'kind': 'holes'}},
                {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}
            allocations.append(entry)
        return {'arguments': [{'allocation': i} for i in range(4)] + [{'integer': v} for v in (m, self.n, k)],
                'allocations': allocations,
                'windows': [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.buffers)]}


@dataclass(frozen=True)
class PresplitEpiloguePipeline(PresplitPipeline):
    """presplit_pipeline.py's three stages with the fused-epilogue GEMM, and the caller's bias (argument 7)."""
    steps: tuple = (('relu',),)

    def __post_init__(self):
        super().__post_init__()
        if self.batched or self.b_chunk:
            raise ValueError('the epilogue pipeline is unbatched')

    @property
    def gemm(self) -> PresplitEpilogueShape:
        return PresplitEpilogueShape(self.rows, self.n, self.terms, steps=self.steps)

    def words(self) -> list[int]:
        return super().words() + [self.n]

    def gemm_bindings(self) -> list[dict]:
        return [{'argument': W_A}, {'argument': W_B}, {'argument': C}, {'argument': BIAS}, {'argument': ACTIVE_M},
                {'index': self.n}, {'argument': ACTIVE_K}]

    def caller(self, a_words=None, b_words=None, m=None, k=None, bias_words=None) -> dict:
        base = super().caller(a_words, b_words, m, k)
        counts = self.words()
        if bias_words is not None:
            if len(bias_words) != self.n:
                raise ValueError('bias word count differs')
            entry = presplit.dense(BIAS_ALLOCATION, bias_words, True, False)
        else:
            entry = presplit.pattern(BIAS_ALLOCATION, counts[BIAS_ALLOCATION], 0, True, False)
        # words() lists the bias last, so the base caller made its allocation: replace it by the read-only bias
        if base['allocations'][BIAS_ALLOCATION]['identity'] != BIAS_ALLOCATION:
            raise AssertionError('caller allocation layout changed')
        base['allocations'][BIAS_ALLOCATION] = entry
        base['arguments'].append({'allocation': BIAS_ALLOCATION, 'extent': counts[BIAS_ALLOCATION]})
        return base

    def stages(self, sessions) -> list[tuple]:
        first, second, gemm = sessions
        return [(first, self.a.bindings(A, W_A)), (second, self.b.bindings(B, W_B)),
                (gemm, self.gemm_bindings(), {'producers': GEMM_PRODUCERS})]
