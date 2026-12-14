"""L2 #2, #5 and #16 with epilogues fused into the two phase row-run convolutions.

The stages store their epilogue words at their interleaved output positions
(`contraction.tf32_row_conv_interleave`).

The aligned pipeline (aligned.py) runs the transpose, the dual-view pad, two weight packs, two pair row-runs into the
phase workspaces `y0`, `y1`, then the `out` pass, which reads both phase planes, applies #2's tail and interleaves
them into the NCHW output. Here the `out` pass and the phase workspaces disappear: each phase stage is the bias-free
NHWC row-run convolution of the aligned pipeline with #2's tail between its fold and its store, and its store index is
the source's interleave (analyses/tf32conv/Tf32ConvInterleaveTemplate.v):

    sum = for t < TERMS iter_args(acc = +0.0) { ... }             (the pair row-run of aligned.paired_conv)
    e0 = b0p[channel]; v = sum + e0; e1 = biasp[channel]; ...     (workload.clamp2_tail, word for word)
    wp = channel / OC; c = channel % OC; img = r / 2OC; qh = position / WQ; qw = position % WQ;
    out_index = ((((img*OC + c)*HQ + qh)*2 + HP)*WQ + qw)*2 + wp
    out[out_index] = v

Phase stage `hp` writes the output rows `2*qh + hp`; the two stages together write every output word once
(Tf32ConvInterleaveIndex.v proves each stage's map injective; the two stages' images are the even and the odd rows).
The epilogue loads its two per-channel parameters at the stage's channel `r % 2OC`, so a small exact stage lays out
`b0p[k] = b0[k % OC]` and `biasp[k] = bias[k % OC]` (2*OC words each). Pair 0 reads a pad view of `H` rows (so its
plane is exactly `HQ x WQ`), pair 1 the `H + 1`-row view; each view is written by its own pad stage (a flat stage
stores at its own index).

For #5, packed slots cover 260 x 260 phase planes at the original shape. Each lane checks both spatial
coordinates before storing the signed tanh into the compact 513 x 513 output. With `exact=True` (#1051) the padded
phase planes are 257 x 257, so the printer selects the coalesced store of the predicated route while the row runs
still read the padded views (the "padded input, fused tanh store" split of #1056).

The stage relation is `tf32-row-conv-interleave-output-budget/v1` (`tri_mixed_stage_sound`). It applies the
epilogue to words within `tg_output_budget` of the TF32 chain and stores the results at the injective index.
The source tails match the aligned gather tails, so `l2ph2_aligned_original` and `l2ph16_aligned_original`
apply to their respective outputs under the existing premises.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.common import target as bench_target
from bench.kernelbench.l2.l2_activation_conv.workload import hardware_mish
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, TARGET, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_activations import aligned, paired5, workload as W
from runtime import profiles

PASS = 'contraction.tf32_row_conv_interleave'
RELATION = 'tf32-row-conv-interleave-output-budget/v1'
MARKER = b'%ktr_'
GRID = 215
PROBLEMS = (2,)
HARDWARE_PROFILE = 'h100@v0'
TAIL_PLAIN = '          %out_index = arith.addi %out_base, %position : index\n'


class InterleaveSpec(PipelineSpec):
    def compilers(self, *, device=TARGET, **kwargs):
        if self.words == 'hardware':
            architecture = device == f'cuda-arch:{HARDWARE_PROFILE}'
            selected_device = bench_target.PROFILE == HARDWARE_PROFILE and device == TARGET
            if profiles.environment_profile() != HARDWARE_PROFILE or not (architecture or selected_device):
                raise ValueError(f'#{self.problem} hardware words require h100@v0')
        return super().compilers(device=device, **kwargs)


def pad_view(g, rows, name, words, count, block, vector):
    """`name[i]`: the NHWC input zero-padded to `rows` rows (H or H + 1) and W + 1 columns, one word per index (the
    flat mapping stores at its own index, so each view is its own stage)."""
    h, w = g.spatial
    plane = rows * (w + 1)
    views = G.Views([('nhwc', g.inputs), (name, words)], ['count'])
    e = G.Emitter()
    body = [
        f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
        f'%channel = arith.remui %i, {e.index(g.ic)} : index',
        f'%batch = arith.divui %pixel, {e.index(plane)} : index',
        f'%pos = arith.remui %pixel, {e.index(plane)} : index',
        f'%h = arith.divui %pos, {e.index(w + 1)} : index',
        f'%w = arith.remui %pos, {e.index(w + 1)} : index',
        f'%wh = arith.remui %h, {e.index(h)} : index',
        f'%ww = arith.remui %w, {e.index(w)} : index',
        f'%b_base = arith.muli %batch, {e.index(h * w)} : index',
        f'%h_off = arith.muli %wh, {e.index(w)} : index',
        '%row = arith.addi %b_base, %h_off : index',
        '%local = arith.addi %row, %ww : index',
        f'%base = arith.muli %local, {e.index(g.ic)} : index',
        '%addr = arith.addi %base, %channel : index',
        views.load('nhwc', '%addr', '%original'),
        f'%inside_h = arith.cmpi ult, %h, {e.index(h)} : index',
        f'%inside_w = arith.cmpi ult, %w, {e.index(w)} : index',
        '%inside = arith.andi %inside_h, %inside_w : i1',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        views.store(name, '%i', '%word'),
    ]
    stage = flat_stage(f'pad{name[-1]}', views, e, body, ['nhwc', name], count, words, block, vector)
    stage.contract = buffer_contract([(g.inputs, False), (words, True)], words)
    return stage


def channel_parameters(g, block, *, problem=2):
    """b0p[k] = b0[k % OC] and biasp[k] = bias[k % OC]: the parameters of the paired channel rows."""
    names = list(W.INPUTS[problem][2:])
    packed_names = [name + 'p' for name in names]
    bufs = [(name, g.oc) for name in names] + [(name, 2 * g.oc) for name in packed_names]
    views = G.Views(bufs, ['count'])
    e = G.Emitter()
    body = [f'%c = arith.remui %i, {e.index(g.oc)} : index']
    for i, (name, packed) in enumerate(zip(names, packed_names)):
        word = f'%p{i}'
        body.extend((views.load(name, '%c', word), views.store(packed, '%i', word)))
    stage = flat_stage('parameters', views, e, body, names + packed_names, 'parameter_count', 2 * g.oc, block, 0)
    stage.contract = buffer_contract([(g.oc, False)] * len(names) + [(2 * g.oc, True)] * len(names), 2 * g.oc)
    return stage


def hex_word(value):
    return f'0x{G.bits(value):08X}'


def interleaved_source(g, d, hp, *, problem=2, words=None) -> bytes:
    """The pair row-run source with the activation tail and a store into the full output."""
    flat = nhwc.flattened(d)
    text = standard.source(flat).decode()
    oc = g.oc
    hq, wq = d.out
    if (problem != 5 and (hq * 2, wq * 2) != tuple(g.out)) or d.oc != 2 * oc:
        raise AssertionError('the phase plane does not tile the output')
    signature = f'%weight: memref<{flat.weights}xf32>, %output: memref<{flat.outputs}xf32>,'
    store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>\n'
    anchor = '      %zero_float = arith.constant 0.0 : f32\n'
    for piece in (signature, TAIL_PLAIN + store, anchor):
        if text.count(piece) != 1:
            raise AssertionError('unexpected convolution source text')
    body = [
        f'%ep_b0 = memref.load %b0p[%channel] : memref<{2 * oc}xf32>',
        '%ep_o = arith.addf %sum, %ep_b0 : f32',
    ]
    if problem == 5:
        from bench.kernelbench.l2.l2_conv_epilogue.fused import HW_DIV, HW_EXP
        if words != 'hardware':
            raise ValueError('#5 interleave requires hardware words')
        extra_parameter = f'%subtractp: memref<{2 * oc}xf32>, '
        body += [f'%ep_s = memref.load %subtractp[%channel] : memref<{2 * oc}xf32>',
                 '%ep_shift = arith.subf %ep_o, %ep_s : f32']
        emitter = G.Emitter()
        result = G.emit_tanh(emitter, '%ep_shift', body, exp_profile=HW_EXP.strip(), div_profile=HW_DIV)
        literals = G.indent(emitter.root()[2:], 6)
    elif problem == 16:
        emitter = G.Emitter()
        if words == 'hardware':
            mish = hardware_mish(emitter, '%ep_o', body, 1)
        else:
            mish = G.emit_mish(emitter, '%ep_o', body)
        chain = [('given', mish), ('add', W.ADD), ('hardtanh', *W.LIMITS), ('mul', W.SCALE)]
        result = G.emit_chain(emitter, None, chain, '%position', d.out_plane, body)
        literals = G.indent(emitter.root()[2:], 6)  # the convolution source declares %zero and %one
        extra_parameter = ''
    else:
        low, high = W.CLAMP2
        constants = [('ep_low', low), ('ep_high', high), ('ep_two', W.SCALING2)]
        literals = ''.join(f'      %{name} = arith.constant {hex_word(v)} : f32\n' for name, v in constants)
        extra_parameter = f'%biasp: memref<{2 * oc}xf32>, '
        result = '%ep_v7'
        body.extend([
            f'%ep_b1 = memref.load %biasp[%channel] : memref<{2 * oc}xf32>',
            '%ep_v1 = arith.addf %ep_o, %ep_b1 : f32',
            '%ep_l2 = arith.cmpf ogt, %ep_low, %ep_v1 : f32',
            '%ep_v2 = arith.select %ep_l2, %ep_low, %ep_v1 : f32',
            '%ep_h3 = arith.cmpf ogt, %ep_v2, %ep_high : f32',
            '%ep_v3 = arith.select %ep_h3, %ep_high, %ep_v2 : f32',
            '%ep_v4 = arith.mulf %ep_v3, %ep_two : f32',
            '%ep_l5 = arith.cmpf ogt, %ep_low, %ep_v4 : f32',
            '%ep_v5 = arith.select %ep_l5, %ep_low, %ep_v4 : f32',
            '%ep_h6 = arith.cmpf ogt, %ep_v5, %ep_high : f32',
            '%ep_v6 = arith.select %ep_h6, %ep_high, %ep_v5 : f32',
            '%ep_v7 = arith.divf %ep_v6, %ep_two : f32',
        ])
    literals += ''.join(f'      %il_{name} = arith.constant {v} : index\n'
                        for name, v in (('oct', oc), ('wq', wq), ('hq', hq), ('sh', 2), ('hp', hp), ('sw', 2)))
    body += [
        '%il_wp = arith.divui %channel, %il_oct : index',
        '%il_c = arith.remui %channel, %il_oct : index',
        '%il_img = arith.divui %r, %out_channels : index',
        '%il_qh = arith.divui %position, %il_wq : index',
        '%il_qw = arith.remui %position, %il_wq : index',
        '%il_t1 = arith.muli %il_img, %il_oct : index',
        '%il_t2 = arith.addi %il_t1, %il_c : index',
        '%il_t3 = arith.muli %il_t2, %il_hq : index',
        '%il_t4 = arith.addi %il_t3, %il_qh : index',
        '%il_t5 = arith.muli %il_t4, %il_sh : index',
        '%il_t6 = arith.addi %il_t5, %il_hp : index',
        '%il_t7 = arith.muli %il_t6, %il_wq : index',
        '%il_t8 = arith.addi %il_t7, %il_qw : index',
        '%il_t9 = arith.muli %il_t8, %il_sw : index',
        '%out_index = arith.addi %il_t9, %il_wp : index',
    ]
    if problem == 5:
        h, w = g.out
        literals += ''.join(f'      %crop_{key} = arith.constant {v} : index\n'
                            for key, v in [('ph', hq * 2), ('pw', wq * 2), ('h', h), ('w', w), ('cap', g.outputs)])
        body += [
            '%crop_row = arith.divui %out_index, %crop_pw : index',
            '%crop_n = arith.divui %crop_row, %crop_ph : index',
            '%crop_y = arith.remui %crop_row, %crop_ph : index',
            '%crop_x = arith.remui %out_index, %crop_pw : index',
            '%crop_hin = arith.cmpi ult, %crop_y, %crop_h : index',
            '%crop_win = arith.cmpi ult, %crop_x, %crop_w : index',
            '%crop_live = arith.andi %crop_hin, %crop_win : i1',
            '%crop_nh = arith.muli %crop_n, %crop_h : index',
            '%crop_r = arith.addi %crop_nh, %crop_y : index',
            '%crop_base = arith.muli %crop_r, %crop_w : index',
            '%crop_raw = arith.addi %crop_base, %crop_x : index',
            '%crop_addr = arith.remui %crop_raw, %crop_cap : index',
            'scf.if %crop_live {',
            f'  memref.store {result}, %output[%crop_addr] : memref<{g.outputs}xf32>',
            '  scf.yield', '} else {', '  scf.yield', '}',
        ]
    else:
        body.append(f'memref.store {result}, %output[%out_index] : memref<{g.outputs}xf32>')
    text = text.replace(signature, f'%weight: memref<{flat.weights}xf32>, %b0p: memref<{2 * oc}xf32>, '
                                   f'{extra_parameter}%output: memref<{g.outputs}xf32>,')
    text = text.replace(anchor, anchor + literals)
    text = text.replace(TAIL_PLAIN + store, ''.join(f'          {line}\n' for line in body))
    return text.encode()


def interleaved_contract(g, d, power=standard.PREMISE_POWER, *, problem=2):
    """The v2 contract with bounded inputs and weights and readable channel parameters."""
    flat = nhwc.flattened(d)
    output = len(W.INPUTS[problem])

    def readable(argument, elements):
        return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}
    return {'schema': 'kdsl.source-contract/v2',
            'scalars': [{'argument': output + 1, 'lower': 0, 'upper': flat.rows}],
            'buffers': [readable(0, flat.inputs), readable(1, flat.weights),
                        *(readable(arg, 2 * g.oc) for arg in range(2, output)),
                        {'argument': output, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[arg, output] for arg in range(output)],
            'values': [{'argument': argument, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': power}
                       for argument in (0, 1)] +
                      [{'argument': argument, 'kind': 'no-subnormal', 'format': 'f32'} for argument in (0, 1)]}


def interleaved_stage(g, d, hp, grid, input_producer, weight_producer, parameter_producer, *, problem=2, words=None, input_name=None):
    parameters = [name + 'p' for name in W.INPUTS[problem][2:]]
    return Stage(f'pair{hp}', interleaved_source(g, d, hp, problem=problem, words=words),
                 interleaved_contract(g, d, problem=problem),
                 [input_name or f'x{hp}', f'w{hp}', *parameters, 'out', ('scalar', 'packed_rows')],
                 [(PASS, [], [grid], [])], marker=MARKER, policy=standard.POLICY,
                 producers=[{'stage': input_producer}, {'stage': weight_producer},
                            *({'stage': parameter_producer} for _ in parameters), None, None])


def spec(problem=2, batch=None, spatial=None, ic=W.CHANNELS, oc=W.CHANNELS, *, grid=None, block=128, words=None, predicated=False,
         exact=False):
    if (problem, words) not in ((2, None), (5, 'hardware'), (16, 'software'), (16, 'hardware')):
        raise ValueError('select #2, hardware words for #5, or software or hardware words for #16')
    g = W.spec(problem, batch=batch, spatial=spatial, ic=ic, oc=oc).geometry
    h, w = g.spatial
    if predicated:
        if problem != 5:
            raise ValueError('predicated pairs are the #5 schedule')
        if exact:
            raise ValueError('predicated pairs already use the exact phase planes')
        return predicated5_spec(g, grid, block)
    if problem == 5:
        return packed5_spec(g, grid, block, exact=exact)
    if exact:
        raise ValueError('exact phase planes are the #5 schedule')
    pairs = [standard.Conv(g.batches * 2 * oc, 2 * oc, ic, (h + kh - 1, w + 1), (kh, 2)) for kh in (1, 2)]
    selected_grid = GRID if grid is None else grid
    layout = standard.Conv(g.rows, g.oc, g.ic, g.spatial, (1, 1))
    x0_words, x1_words = pairs[0].inputs, pairs[1].inputs
    stages = [
        Stage('transpose', nhwc.transpose_source(layout), nhwc.transpose_contract(layout),
              ['x', 'nhwc', ('scalar', 'pixels')], [(nhwc.TRANSPOSE_PASS, [], [128, nhwc.transpose_grid(layout)], [])]),
        pad_view(g, h, 'x0', x0_words, 'padded0', block, 4),        # 1
        pad_view(g, h + 1, 'x1', x1_words, 'padded1', block, 4),    # 2
        aligned.pack_weight(g, pairs[0], 0, block),                  # 3
        aligned.pack_weight(g, pairs[1], 1, block),                  # 4
        channel_parameters(g, block, problem=problem),               # 5
        interleaved_stage(g, pairs[0], 0, selected_grid, 1, 3, 5, problem=problem, words=words),   # 6
        interleaved_stage(g, pairs[1], 1, selected_grid, 2, 4, 5, problem=problem, words=words),   # 7
    ]
    parameters = W.INPUTS[problem][2:]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights),
                   *(Allocation(name, g.oc) for name in parameters),
                   Allocation('nhwc', g.inputs), Allocation('x0', x0_words),
                   Allocation('x1', x1_words), Allocation('w0', pairs[0].weights), Allocation('w1', pairs[1].weights),
                   *(Allocation(name + 'p', 2 * oc) for name in parameters),
                   Allocation('out', g.outputs)]
    scalars = ('pixels', 'padded0', 'padded1', 'weight0_count', 'weight1_count', 'parameter_count', 'packed_rows')
    s = InterleaveSpec(allocations, [(name, 0) for name in scalars], stages)
    s.words = words
    s.problem, s.geometry, s.pairs, s.rows_capacity, s.grid = problem, g, pairs, g.rows, selected_grid
    s.full = active(s, g.rows)

    def consistent(values):
        images, remainder = divmod(values['packed_rows'], 2 * oc)
        return remainder == 0 and values == active(s, images * oc)
    s.consistent = consistent
    return s


def packed5_spec(g, grid, block, *, exact=False):
    control = paired5.spec(batch=g.batches, spatial=g.spatial, ic=g.ic, oc=g.oc, block=block, exact=exact)
    selected_grid = GRID if grid is None else grid
    d = control.pairs[0]
    stages = [control.stages[0], control.stages[1], control.stages[2], control.stages[4],
              channel_parameters(g, block, problem=5)]
    for hp in (0, 1):
        stages.append(interleaved_stage(g, d, hp, selected_grid, 1, 2 + hp, 4, problem=5, words='hardware'))
    allocations = [a for a in control.allocations if a.name not in ('y0', 'y1')]
    allocations += [Allocation(name + 'p', 2 * g.oc) for name in W.INPUTS[5][2:]]
    scalars = ('pixels', 'padded_count', 'weight0_count', 'weight1_count', 'parameter_count', 'packed_rows')
    s = InterleaveSpec(allocations, [(name, 0) for name in scalars], stages)
    s.words, s.problem, s.geometry, s.pairs, s.rows_capacity, s.grid = 'hardware', 5, g, [d, d], g.rows, selected_grid
    s.full = active(s, g.rows)
    s.consistent = lambda values: (values['packed_rows'] % d.oc == 0 and
                                    values == active(s, values['packed_rows'] // d.oc * g.oc))
    return s


def predicated5_spec(g, grid, block):
    """The original #5 output with predicated NHWC reads and coalesced phase stores."""
    if g.oc != 64 or g.ic % 4 or g.spatial[0] < 2 or g.spatial[1] < 3:
        raise ValueError('#5 coalesced phase stores require OC=64, IC divisible by four, H>=2, W>=3')
    selected_grid = GRID if grid is None else grid
    pairs = paired5.predicated_pairs(g)
    layout = standard.Conv(g.rows, g.oc, g.ic, g.spatial, (1, 1))
    transpose_steps = [(nhwc.TRANSPOSE_PASS, [], [128, nhwc.transpose_grid(layout)], [])]
    if nhwc.transpose_rows(layout) < 128 or g.ic < 32:
        transpose_steps = [('loop.map_output_folds_tiled', [7],
                            [nhwc.transpose_rows(layout), 32, tiles(g.ic, 32)], ['static_launch'])]
    stages = [
        Stage('transpose', nhwc.transpose_source(layout), nhwc.transpose_contract(layout),
              ['x', 'nhwc', ('scalar', 'pixels')], transpose_steps),
        paired5.pack_predicated(g, pairs[0], 0, block),
        paired5.pack_predicated(g, pairs[1], 1, block),
        channel_parameters(g, block, problem=5),
        *(interleaved_stage(g, d, hp, selected_grid, 0, 1 + hp, 3, problem=5, words='hardware',
                            input_name='nhwc') for hp, d in enumerate(pairs)),
    ]
    parameters = W.INPUTS[5][2:]
    allocations = [
        Allocation('x', g.inputs), Allocation('w', g.weights),
        *(Allocation(name, g.oc) for name in parameters),
        Allocation('nhwc', g.inputs),
        *(Allocation(f'w{hp}', d.weights) for hp, d in enumerate(pairs)),
        *(Allocation(name + 'p', 2 * g.oc) for name in parameters),
        Allocation('out', g.outputs),
    ]
    scalars = ('pixels', 'weight0_count', 'weight1_count', 'parameter_count', 'packed_rows')
    s = InterleaveSpec(allocations, [(name, 0) for name in scalars], stages)
    s.words, s.problem, s.geometry, s.pairs, s.rows_capacity, s.grid = 'hardware', 5, g, pairs, g.rows, selected_grid
    s.predicated = True
    s.full = active(s, g.rows)
    s.consistent = lambda values: (values['packed_rows'] % pairs[0].oc == 0 and
                                    values == active(s, values['packed_rows'] // pairs[0].oc * g.oc))
    return s


def active(s, rows):
    """The scalars of `rows` active output channel rows (whole images)."""
    g = s.geometry
    images = tiles(rows, g.oc)
    if s.problem == 5:
        values = paired5.active(s, rows, 0)  # without padded_count for predicated reads
        del values['count']
        values['parameter_count'] = 2 * g.oc if rows else 0
        return values
    h, w = g.spatial
    return dict(pixels=images * g.plane, padded0=images * h * (w + 1) * g.ic, padded1=images * (h + 1) * (w + 1) * g.ic,
                weight0_count=s.pairs[0].weights if rows else 0, weight1_count=s.pairs[1].weights if rows else 0,
                parameter_count=2 * g.oc if rows else 0, packed_rows=images * 2 * g.oc)


def activities(s):
    """The full caller, one image plus one row (two images), and zero active rows."""
    g = s.geometry
    return [dict(s.full), active(s, min(g.oc + 1, g.rows)), active(s, 0)]


def active_words(s, name, values):
    g = s.geometry
    images = values['packed_rows'] // (2 * g.oc)
    h, w = g.spatial
    if name == 'out':
        return images * g.oc * g.out_plane
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name in ('x0', 'x1'):
        return values['padded_count'] if s.problem == 5 else values['padded' + name[-1]]
    if name in ('b0p', 'biasp', 'subtractp'):
        return values['parameter_count']
    return values[f'weight{name[-1]}_count']
