"""L2 #1 and #31 with the epilogue fused into the row-run TF32 convolution (contraction.tf32_row_conv_epilogue), as a
shared-framework spec.

The pipeline of workload.py has four stages: the NHWC transpose, the KRSC gather, the bias-free row-run TF32
convolution into the CONV workspace `y`, then the exact per-channel epilogue (`add b0`, relu or `min 0.5`, `add b1`,
for #31 `mul 2`). Here the last two are one stage: the convolution source with the same epilogue instructions between
its fold and its single store,

    sum = for t < TERMS iter_args(acc = +0.0) { ... }        (the bias-free NHWC convolution of nhwc.flattened)
    e0 = b0[channel]; v1 = sum + e0; ...                     (workload.epilogue_source's ops, in order)
    out[out_base + position] = vN

bound to the same NHWC and KRSC workspaces and to the caller's b0, b1 and output. Its relation is
`tf32-row-conv-epilogue-output-budget/v1` (Tf32PipelineStage.tre_mixed_stage_sound): the epilogue, with the IR's
strict FP32 semantics, of words each within tg_output_budget of the TF32 source chain, under the same v2 value premises
as the plain row-run stage. That is the composition of the unfused pipeline's stage relations, so ChainPolicy.v's
certificate (l2_conv1_chain_error, l2_conv31_chain_error) applies to the fused output word for word.

The native kernel is the row-run kernel of the plain stage (same tiles, same grid) whose stores print the epilogue on
each published word (emit/Tf32RowConvEpiloguePrinter.v), so the CONV workspace and the epilogue pass disappear.

Shared caller: allocations x, w, b0, b1, nhwc, krsc, out; scalars rows and pixels.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as conv
from bench.kernelbench.l2.l2_conv_epilogue import workload as P
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.gemm import stages as G

PASS = 'contraction.tf32_row_conv_epilogue'
RELATION = 'tf32-row-conv-epilogue-output-budget/v1'
MARKER = b'%ktr_'
HOOK_MARKER = b'ech_oc = arith.constant'
GRID = 216


def epilogue_lines(g, ops):
    """The epilogue instructions (between the fold and the output index) and the root literals they read."""
    words, relu = P.epilogue_constants(ops)
    literals = []
    if relu:
        literals.append(f'      %ep_zero = arith.constant {P.hex_word(P.F32_ZERO)} : f32\n')
    for k, word in enumerate(words):
        literals.append(f'      %ep_c{k} = arith.constant {P.hex_word(word)} : f32\n')
    body, value = [], 'sum'
    for step, op in enumerate(ops, 1):
        out = f'ep_v{step}'
        if op[0] == 'bias':
            body.append(f'%ep_p{step} = memref.load %b{op[1]}[%channel] : memref<{g.oc}xf32>')
            body.append(f'%{out} = arith.addf %{value}, %ep_p{step} : f32')
        elif op[0] == 'relu':
            body.append(f'%ep_n{step} = arith.cmpf ole, %{value}, %ep_zero : f32')
            body.append(f'%{out} = arith.select %ep_n{step}, %ep_zero, %{value} : f32')
        elif op[0] == 'min':
            c = f'ep_c{words.index(op[1])}'
            body.append(f'%ep_n{step} = arith.cmpf ole, %{c}, %{value} : f32')
            body.append(f'%{out} = arith.select %ep_n{step}, %{c}, %{value} : f32')
        elif op[0] == 'mul':
            c = f'ep_c{words.index(op[1])}'
            body.append(f'%{out} = arith.mulf %{value}, %{c} : f32')
        else:
            raise ValueError(op)
        value = out
    return ''.join(literals), ''.join(f'          {line}\n' for line in body), value


fused_source_text = nhwc.fused_source_text


def fused_source(g, ops) -> bytes:
    """The bias-free NHWC convolution source of nhwc.flattened(g) with the problem's epilogue before its store."""
    literals, body, value = epilogue_lines(g, ops)
    return fused_source_text(g, [('b0', g.oc), ('b1', g.oc)], literals, body, value)


def fused_contract(g, power=conv.PREMISE_POWER, views=None):
    """The v2 contract of the plain row-run stage with the parameter views (default b0 and b1): input 0, weight 1,
    the views 2.., then the output and rows. The value premises are on the input and weight, as for the plain
    stage."""
    flat = nhwc.flattened(g)
    words = [g.oc, g.oc] if views is None else list(views)
    output = 2 + len(words)

    def readable(argument, elements):
        return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}
    return {'schema': 'kcert.source-contract/v2',
            'scalars': [{'argument': output + 1, 'lower': 0, 'upper': flat.rows}],
            'buffers': [readable(0, flat.inputs), readable(1, flat.weights)] +
                       [readable(2 + k, n) for k, n in enumerate(words)] +
                       [{'argument': output, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[k, output] for k in range(output)],
            'values': [{'argument': argument, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': power}
                       for argument in (0, 1)] +
                      [{'argument': argument, 'kind': 'no-subnormal', 'format': 'f32'} for argument in (0, 1)]}


HW_EXP = ' {kcert.arithmetic = "fp32-exp-hw/v1"}'
HW_DIV = ' {kcert.arithmetic = "fp32-div-hw/v1"}'


class EpilogueEmitter(G.Emitter):
    """The value-chain emitter of kernelbench_l2_gemm.stages for an epilogue inside the convolution source: its
    names (`%ep_*`) and its root literals (`%ep_f<word>`) cannot meet the convolution's, and it reads no index
    constant of its own."""

    def fresh(self, base):
        self.counter += 1
        return f'%ep_{base}{self.counter}'

    def f32(self, value):
        word = G.bits(value)
        if word not in self.float_constants:
            self.float_constants[word] = f'%ep_f{word:08x}'
        return self.float_constants[word]

    def index(self, value):
        raise ValueError('an epilogue reads no index constant of its own')

    def literal_lines(self):
        return ''.join(f'      {n} = arith.constant 0x{w:08X} : f32\n' for w, n in self.float_constants.items())


def activation_epilogue(chain, bias_words, bias='conv_bias'):
    """The epilogue of an activation chain on the fold result: `v = sum + bias[channel]`, then each op of `chain` with
    the word graphs of kernelbench_l2_gemm.stages (the ones the unfused activation stages print, in the same order):
    - ('mish',): `v * tanh(log1p(exp(v)))`, exp and log1p the declared fp32-exp-approx/v1 and fp32-log1p-approx/v1,
      tanh the stable form of #485 (stages.emit_mish);
    - ('softplus_tanh_product', threshold): L2 #52's `tanh(softplus(v)) * v` with PyTorch's softplus threshold, as
      kernelbench_l2_conv_norm.workload.activation prints it;
    - ('gelu',): the exact GELU with the declared fp32-erf-approx/v1 (stages.emit_gelu);
    - ('mish_hw',): the rational mish of #47 with the declared hardware words (kernelbench_l2_25_87.workload
      .emit_rational_mish with fp32-exp-hw/v1 and fp32-div-hw/v1): e = exp(min(v, 20)), q = (e*e + e*2) /
      (e*e + e*2 + 2), v * q, and v itself above 20 (where PyTorch's softplus threshold and tanh give v too).
    Returns (literal lines, body lines, stored value name without its %)."""
    e, lines = EpilogueEmitter(), []
    word = e.fresh('bias')
    lines.append(f'{word} = memref.load %{bias}[%channel] : memref<{bias_words}xf32>')
    v = e.fresh('biased')
    lines.append(f'{v} = arith.addf %sum, {word} : f32')
    for op in chain:
        if op[0] in ('mish', 'mish_tanh'):
            v = G.emit_mish(e, v, lines, hardware=op[0] == 'mish_tanh')
        elif op[0] == 'gelu':
            v = G.emit_gelu(e, v, lines)
        elif op[0] == 'gelu_tanh':
            v = G.emit_gelu_tanh(e, v, lines)
        elif op[0] == 'mish_hw':
            from bench.kernelbench.l2.l2_25_87.workload import emit_rational_mish
            start = len(lines)
            v = emit_rational_mish(e, v, lines)
            lines[start:] = [line.replace(' : f32', HW_DIV + ' : f32') if 'arith.divf ' in line
                             else line.replace(G.EXP, HW_EXP.strip()) for line in lines[start:]]
        elif op[0] == 'softplus_tanh_product':
            high, bounded, exp, soft, selected = (e.fresh(n) for n in ('high', 'bounded', 'exp', 'soft', 'select'))
            threshold = e.f32(op[1])
            lines += [f'{high} = arith.cmpf ogt, {v}, {threshold} : f32',
                      f'{bounded} = arith.select {high}, {threshold}, {v} : f32',
                      f'{exp} = math.exp {bounded} {G.EXP} : f32',
                      f'{soft} = math.log1p {exp} {G.LOG1P} : f32',
                      f'{selected} = arith.select {high}, {v}, {soft} : f32']
            th = G.emit_tanh(e, selected, lines)
            result = e.fresh('activated')
            lines.append(f'{result} = arith.mulf {v}, {th} : f32')
            v = result
        else:
            raise ValueError(op)
    return e.literal_lines(), lines, v[1:]


def activation_source(g, chain, bias='conv_bias'):
    """The fused source of an activation chain (`activation_epilogue`) with one parameter view, the conv bias."""
    literals, lines, value = activation_epilogue(chain, g.oc, bias)
    body = ''.join(f'          {line}\n' for line in lines)
    return fused_source_text(g, [(bias, g.oc)], literals, body, value)


def fused_stage(g, ops, grid=GRID):
    return Stage('conv', fused_source(g, ops), fused_contract(g), ['nhwc', 'krsc', 'b0', 'b1', 'out', ('scalar', 'rows')],
                 [(PASS, [], [grid], [])], marker=MARKER, policy=conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', 'caller', None, None])


def prefix(g, transpose_tile=nhwc.TRANSPOSE_TILE):
    """The exact NHWC transpose and KRSC gather of the mma.sync prefix (kernelbench_l2_conv_norm.conv_prefix)."""
    tiles = lambda n, b: -(-n // b)
    return [
        Stage('transpose', nhwc.transpose_source(g), nhwc.transpose_contract(g), ['x', 'nhwc', ('scalar', 'pixels')],
              [(nhwc.TRANSPOSE_PASS, [], [transpose_tile, min(65535, tiles(nhwc.transpose_rows(g), transpose_tile))], [])]),
        Stage('weight', nhwc.weight_source(g), nhwc.copy_contract(g.weights), ['w', 'krsc'],
              [('loop.parallelize', [nhwc.weight_site(False)], [tiles(g.weights, 256), 256], [])]),
    ]


def spec(problem=1, batch=None, grid=GRID, geometry=None):
    """`geometry` (a bias-free 2D Conv of the row-run class) replaces the problem's for small checks."""
    if problem not in P.VARIANTS:
        raise ValueError(problem)
    g = geometry or P.geometry(batch or P.BATCH)
    ops = P.VARIANTS[problem]['ops']
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('b1', g.oc), Allocation('nhwc', g.inputs), Allocation('krsc', g.weights),
                   Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0)], prefix(g) + [fused_stage(g, ops, grid)])
    s.problem, s.geometry, s.rows_capacity, s.grid, s.ops = problem, g, g.rows, grid, ops
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane}
    s.consistent = lambda v: v['pixels'] % g.plane == 0 and v['pixels'] // g.plane >= -(-v['rows'] // g.oc)
    return s


def activities(s):
    """The full caller, one image plus one row, and zero active rows."""
    g = s.geometry
    rows = min(g.rows, g.oc + 1)
    return [dict(s.full), {'rows': rows, 'pixels': min(g.batches, 2) * g.plane}, {'rows': 0, 'pixels': 0}]
