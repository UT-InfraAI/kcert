"""Pass-order candidates for the FP32-eager Conv2d chains #25 and #87."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.l2_32 import workload as channel_min
from bench.kernelbench.l2.common import convs
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

IC = {25: 16, 87: 8}
TILE = (32, 64, 40, 16, 64, 2, 1)
SUBTRACT = (.5, .2)
FUSED_PASS = 'contraction.ordered_fp32_conv_epilogue'
# The registered #71 tile: 77 registers fused, against 127 for TILE.
FUSED_TILE = (64, 64, 40, 16, 64, 2, 1)
# Binary32 words of the subtraction constants, the Mish guard 20 and 2.
FUSED_CONSTANTS = (('first', '0x3F000000'), ('second', '0x3E4CCCCD'),
                   ('cutoff', '0x41A00000'), ('two', '0x40000000'))


def minimum(g, block, unroll, pair=False):
    """#25's channel minimum (scale 1.0). `pair` (the pair route, #1065): the same fold re-indexed to read the pair
    layout of the conv words (wgmma_pair.pair_min_source)."""
    source = channel_min.min_source(g)
    old = b'arith.constant 0x40000000 : f32'
    assert source.count(old) == 1
    source = source.replace(old, b'arith.constant 0x3F800000 : f32')
    site = channel_min.MIN_PREFIX
    if pair:
        from bench.kernelbench.l2.common import wgmma_pair
        source = wgmma_pair.pair_min_source(g, source)
        site += wgmma_pair.MIN_SITE_SHIFT
    steps = []
    if unroll:
        steps.append(('loop.unroll_hint', [site, 2, 0], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', [site], [g.batches, block, tiles(g.out_plane, block)], ['static_launch']))
    return Stage('minimum', source, channel_min.min_contract(g), ['y', 'bias', 'minimum', ('scalar', 'images')], steps)


def emit_rational_mish(emitter, value, body):
    """Evaluate x*(e²+2e)/(e²+2e+2) with e=exp(x) and an upper-tail guard."""
    cutoff, two = emitter.f32(20.0), emitter.f32(2.0)
    high, bounded, e, square, doubled, num, den, ratio, mish, result = (
        emitter.fresh(name) for name in ('high', 'bounded', 'e', 'e2', 'twice', 'num', 'den', 'ratio', 'mish', 'result'))
    body.extend([
        f'{high} = arith.cmpf ogt, {value}, {cutoff} : f32',
        f'{bounded} = arith.select {high}, {cutoff}, {value} : f32',
        f'{e} = math.exp {bounded} {G.EXP} : f32',
        f'{square} = arith.mulf {e}, {e} : f32',
        f'{doubled} = arith.mulf {e}, {two} : f32',
        f'{num} = arith.addf {square}, {doubled} : f32',
        f'{den} = arith.addf {num}, {two} : f32',
        f'{ratio} = arith.divf {num}, {den} : f32',
        f'{mish} = arith.mulf {value}, {ratio} : f32',
        f'{result} = arith.select {high}, {value}, {mish} : f32',
    ])
    return result


def fused_tail():
    """#87's subtraction and rational Mish words, in the activation stage's operation order."""
    return [
        '%m0 = arith.subf %biased, %ep_first : f32',
        '%m1 = arith.subf %m0, %ep_second : f32',
        '%m2 = arith.cmpf ogt, %m1, %ep_cutoff : f32',
        '%m3 = arith.select %m2, %ep_cutoff, %m1 : f32',
        f'%m4 = math.exp %m3 {G.EXP} : f32',
        '%m5 = arith.mulf %m4, %m4 : f32',
        '%m6 = arith.mulf %m4, %ep_two : f32',
        '%m7 = arith.addf %m5, %m6 : f32',
        '%m8 = arith.addf %m7, %ep_two : f32',
        '%m9 = arith.divf %m7, %m8 : f32',
        '%m10 = arith.mulf %m1, %m9 : f32',
        '%m11 = arith.select %m2, %m1, %m10 : f32',
    ]


def fused_source(g):
    """The strict ordered fold, channel bias and #87 tail before the single output store."""
    text = standard.source(g, rounded=False).decode()
    constants = ''.join(f'      %ep_{name} = arith.constant {word} : f32\n' for name, word in FUSED_CONSTANTS)
    index = '%out_index = arith.addi %out_base, %position : index\n          '
    publication = 'memref.store %biased, %output[%out_index]'
    assert text.count(index + publication) == 1
    operations = ''.join(operation + '\n          ' for operation in fused_tail())
    return (text.replace('      scf.for %r =', constants + '      scf.for %r =', 1)
            .replace(index + publication, operations + index + publication.replace('%biased', '%m11')).encode())


def fused_spec(batch, side, ic, oc, tile):
    g = Conv(batch * oc, oc, IC[87] if ic is None else ic, (side, side), (3, 3), bias=True)
    allocations = [Allocation(name, size) for name, size in
                   [('x', g.inputs), ('w', g.weights), ('bias', g.oc), ('out', g.outputs)]]
    stage = Stage('fused_conv_mish', fused_source(g), standard.contract(g),
                  ['x', 'w', 'bias', 'out', ('scalar', 'rows')], [(FUSED_PASS, [], list(tile), [])], b'%kce_cutoff')
    full = dict(rows=g.rows)
    s = PipelineSpec(allocations, list(full.items()), [stage])
    s.problem, s.geometry, s.rows_capacity, s.full = 87, g, g.rows, full
    s.rational, s.tf32, s.fused = True, False, True
    s.split_slots = 0
    return s


def finish(problem, g, words, block, vector, rational):
    if problem == 25:
        inputs = [('minimum', words)]
        chain = [('load', 'minimum'), ('tanh',), ('tanh',)]
    else:
        inputs = [('y', g.outputs), ('bias', g.oc)]
        chain = [('load', 'y'), ('add_channel', 'bias', g.oc, g.out_plane),
                 ('sub', SUBTRACT[0]), ('sub', SUBTRACT[1])]
    buffers = [*inputs, ('out', words)]
    emitter, views, body = G.Emitter(), G.Views(buffers, ['count']), []
    value = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    if problem == 87:
        emit_mish = emit_rational_mish if rational else G.emit_mish
        value = emit_mish(emitter, value, body)
    body.append(views.store('out', '%i', value))
    return flat_stage('activation', views, emitter, body, [name for name, _ in buffers], 'count', words, block, vector)


def spec(problem, batch=128, side=256, ic=None, oc=64, *, tile=TILE, block=256, vector=4,
         min_block=256, min_unroll=4, word_fixture=False, tf32=False, grid=216, rational=False, fused=False, split_slots=0,
         wgmma=0, pair=False, fold=False, padded=False):
    """wgmma (h100@v0, #25): a nonzero grid replaces the conv stage by the wgmma prefix at that grid
    (kernelbench_l2_common/wgmma_conv.py: rounded NHWC transpose, rounded KRSC gather, wgmma conv into the same y).
    pair (#1065, with wgmma): the pair route (kernelbench_l2_common/wgmma_pair.py): the same transpose, the rounded
    pair KRSC gather and the 32-channel, 128-output-channel wgmma conv over the pair view, which selects the im2col
    form; y holds the pair layout and the minimum reads it re-indexed.
    fold (#1064 on the pair route, with pair; needs the guard-free kernel, KCERT_WGMMA_CONV_PREMISED=1 or
    KCERT_WGMMA_CONV_PINGPONG=1): the channel minimum folded into the pair stage (wgmma_pair.fold_stage, two groups):
    transpose, the pair KRSC gather, the fused pair stage into `minimum`, then the activation; no `y`, no minimum
    stage."""
    if wgmma and (problem != 25 or fused or word_fixture or split_slots):
        raise ValueError('the wgmma prefix serves #25 in place of its TF32 conv stage')
    if pair and not wgmma:
        raise ValueError('the pair route is a form of the wgmma prefix (give its grid)')
    if padded and (not wgmma or pair or problem != 25):
        raise ValueError('direct padded convolution needs the #25 WGMMA route without paired pixels')
    if fold and not (pair or padded):
        raise ValueError('the folded minimum needs paired pixels or direct channel padding')
    if split_slots and not tf32:
        raise ValueError('split convolution requires the TF32 numerical policy')
    if fused:
        if problem != 87 or tf32 or word_fixture or not rational:
            raise ValueError('the fused epilogue is the strict rational #87 schedule')
        return fused_spec(batch, side, ic, oc, tile)
    g = Conv(batch * oc, oc, IC[problem] if ic is None else ic, (side, side), (3, 3))
    if padded:
        return direct_spec(g, wgmma, block, vector, min_block, min_unroll, rational, fold)
    if fold:
        return fold_spec(problem, g, wgmma, block, vector, rational)
    if pair:
        from bench.kernelbench.l2.common import wgmma_pair
        conv = wgmma_pair.prefix(g, wgmma)
        d = wgmma_pair.pair_conv(g)
    elif wgmma:
        from bench.kernelbench.l2.common import wgmma_conv
        conv = wgmma_conv.prefix(g, wgmma)
    elif tf32:
        conv = tf32_stage(g, grid=grid, split_slots=split_slots)
    else:
        conv, _ = convs.direct_stage(g, tile)
        if word_fixture:
            conv.steps = []
            conv.marker = None
    stages = list(conv) if wgmma else [conv]
    allocations = [Allocation(name, size) for name, size in
                   [('x', g.inputs), ('w', g.weights), ('bias', g.oc), ('y', g.outputs)]]
    full = dict(rows=g.rows, count=g.outputs)
    if wgmma:
        allocations += [Allocation('nhwc', g.inputs), Allocation('krsc', d.weights if pair else g.weights)]
        full['pixels'] = g.batches * g.plane
    if pair:
        full['rows'] = d.rows   # the pair stage's rows: 2*OC per image
    if problem == 25:
        full.update(images=g.batches, count=g.batches * g.out_plane)
        allocations.append(Allocation('minimum', full['count']))
        stages.append(minimum(g, min_block, min_unroll, pair))
    stages.append(finish(problem, g, full['count'], block, vector, rational))
    allocations.append(Allocation('out', full['count']))
    s = PipelineSpec(allocations, list(full.items()), stages)
    s.problem, s.geometry, s.rows_capacity, s.full = problem, g, full['rows'], full
    s.rational, s.tf32, s.fused = rational, tf32, False
    s.split_slots = split_slots
    s.wgmma = wgmma
    s.pair = pair
    s.conv_rows_per_image = d.oc if pair else g.oc
    if problem == 25 and wgmma:
        per = s.conv_rows_per_image
        s.consistent = lambda values: (values['images'] * per <= values['rows']
                                        and values['count'] <= values['images'] * g.out_plane
                                        and values['pixels'] % g.plane == 0
                                        and values['pixels'] // g.plane >= -(-values['rows'] // per))
    elif problem == 25:
        s.consistent = lambda values: (values['images'] * g.oc <= values['rows']
                                        and values['count'] <= values['images'] * g.out_plane)
    else:
        s.consistent = lambda values: values['count'] <= values['rows'] * g.out_plane
    return s


def fold_spec(problem, g, grid, block, vector, rational):
    """The pair route with the channel minimum folded into its conv (spec(..., pair=True, fold=True))."""
    from bench.kernelbench.l2.common import wgmma_pair
    d = wgmma_pair.pair_conv(g)
    count = g.batches * g.out_plane
    stages = wgmma_pair.fold_prefix(g, grid) + [finish(problem, g, count, block, vector, rational)]
    allocations = [Allocation(name, size) for name, size in
                   [('x', g.inputs), ('w', g.weights), ('bias', g.oc), ('nhwc', g.inputs), ('krsc', d.weights),
                    ('minimum', count), ('out', count)]]
    full = dict(pixels=g.batches * g.plane, images=g.batches, count=count)
    s = PipelineSpec(allocations, list(full.items()), stages)
    s.problem, s.geometry, s.rows_capacity, s.full = problem, g, d.rows, full
    s.rational, s.tf32, s.fused = rational, False, False
    s.split_slots = 0
    s.wgmma, s.pair, s.fold = grid, True, True
    s.conv_rows_per_image = d.oc
    s.consistent = lambda values: (values['count'] <= values['images'] * g.out_plane
                                    and values['pixels'] % g.plane == 0
                                    and values['pixels'] // g.plane >= values['images'])
    return s


def direct_spec(g, grid, block, vector, min_block, min_unroll, rational, folded):
    from dataclasses import replace
    from bench.kernelbench.l2.l2_32 import fold
    from bench.kernelbench.l2.common import padded_wgmma_conv as pad, wgmma_conv

    if g.ic != IC[25] or not wgmma_conv.premised_requested():
        raise ValueError('direct #25 folding needs logical IC=16 and the guard-free WGMMA request')
    physical = pad.physical_geometry(g)
    prefix = [
        pad.packing_stage('transpose', 'x', 'nhwc', g.batches, g.plane, channels=g.ic),
        pad.packing_stage('weight', 'w', 'krsc', g.oc, g.taps, channels=g.ic),
    ]
    count = g.batches * g.out_plane
    allocations = [Allocation(name, size) for name, size in
                   [('x', g.inputs), ('w', g.weights), ('bias', g.oc), ('nhwc', physical.inputs),
                    ('krsc', physical.weights), ('minimum', count), ('out', count)]]
    full = dict(images=g.batches, count=count)
    if folded:
        prefix.append(replace(fold.fold_stage(physical, grid), source=fold.fold_source(physical, scale='1.0'),
                              bindings=['nhwc', 'krsc', 'bias', 'minimum', ('scalar', 'images')]))
    else:
        prefix.extend([wgmma_conv.prefix(physical, grid)[-1], minimum(g, min_block, min_unroll)])
        allocations.append(Allocation('y', g.outputs))
        full['rows'] = g.rows
    s = PipelineSpec(allocations, list(full.items()), prefix + [finish(25, g, count, block, vector, rational)])
    s.problem, s.geometry, s.physical = 25, g, physical
    s.rows_capacity, s.full = g.rows, full
    s.rational, s.tf32, s.fused, s.split_slots = rational, False, False, 0
    s.wgmma, s.pair, s.fold, s.padded = grid, False, folded, True
    s.consistent = lambda values: (values['count'] <= values['images'] * g.out_plane
                                    and values.get('rows', g.oc * values['images']) == g.oc * values['images'])
    return s


def activities(s):
    g = s.geometry
    if getattr(s, 'padded', False):
        partial = dict(images=1, count=g.out_plane - 1)
        if 'rows' in s.full:
            partial['rows'] = g.oc
        return [dict(s.full), partial, {name: 0 for name in s.full}]
    if getattr(s, 'fold', False):
        return [dict(s.full), dict(pixels=min(2, g.batches) * g.plane, images=1, count=g.out_plane - 1),
                {name: 0 for name in s.full}]
    per = getattr(s, 'conv_rows_per_image', g.oc)
    rows = min(per + 1, s.full['rows'])
    if s.fused:
        return [dict(s.full), dict(rows=rows), dict(rows=0)]
    partial = dict(rows=rows, count=rows * g.out_plane - 1)
    if s.problem == 25:
        partial.update(images=1, count=g.out_plane - 1)
    if getattr(s, 'wgmma', 0):
        partial['pixels'] = -(-rows // per) * g.plane
    return [dict(s.full), partial, {name: 0 for name in s.full}]
