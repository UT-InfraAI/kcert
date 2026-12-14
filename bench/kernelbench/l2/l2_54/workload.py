"""Checked guarded convolution and flat activation for pinned Level 2 #54."""
from bench.kernelbench.l1.conv.conv_standard import workload as C
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

INPUTS = ('x', 'w', 'bias', 'multiplier')
SLOPE = .01
GRID = 216


def fused_stage(g, grid):
    from bench.kernelbench.l2.l2_conv_epilogue import fused as F, fused_wgmma as FW

    emitter = F.EpilogueEmitter()
    body = [f'%bias_word = memref.load %bias[%channel] : memref<{g.oc}xf32>',
            '%biased = arith.addf %sum, %bias_word : f32',
            f'%multiplier_word = memref.load %multiplier[%channel] : memref<{g.oc}xf32>',
            '%scaled = arith.mulf %biased, %multiplier_word : f32']
    value = G.emit_chain(emitter, None, [('given', '%scaled'), ('leaky', SLOPE), ('gelu',)],
                         '%position', g.out_plane, body)
    source = F.fused_source_text(g, [('bias', g.oc), ('multiplier', g.oc)], emitter.literal_lines(),
                                 ''.join(f'          {line}\n' for line in body), value[1:])
    return Stage('conv', source, FW.fused_contract(g),
                 ['nhwc', 'krsc', 'bias', 'multiplier', 'out', ('scalar', 'rows')],
                 [(FW.PASS, [], [grid], FW.fused_strings())], marker=FW.MARKER, policy=C.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', 'caller', None, None])


def spec(batch=64, side=256, ic=64, oc=64, *, grid=GRID, block=256, vector=4, word_fixture=False, wgmma=0,
         hardware_erf=False, fused=False):
    """wgmma: a nonzero grid replaces the direct NCHW TF32 conv by the h100@v0 wgmma prefix at that grid
    (kernelbench_l2_common/wgmma_conv.py: the rounded NHWC transpose, the rounded KRSC gather and the wgmma conv into
    the same y, NCHW rows of OUT_PLANE words). hardware_erf selects the declared hardware word in the activation stage."""
    if hardware_erf and not wgmma:
        raise ValueError('hardware erf requires the h100@v0 wgmma route')
    if wgmma and word_fixture:
        raise ValueError('the wgmma prefix has no word fixture')
    if fused and (not wgmma or hardware_erf):
        raise ValueError('the fused Hopper epilogue uses the declared software GELU')
    g = C.Conv(batch * oc, oc, ic, (side, side), (3, 3))
    buffers = [('y', g.outputs), ('bias', oc), ('multiplier', oc), ('out', g.outputs)]
    e, views, body = G.Emitter(), G.Views(buffers, ['count']), []
    chain = [('load', 'y'), ('add_channel', 'bias', oc, g.out_plane),
             ('mul_channel', 'multiplier', oc, g.out_plane), ('leaky', SLOPE), ('gelu_hw' if hardware_erf else 'gelu',)]
    result = G.emit_chain(e, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    tail = flat_stage('activation', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)
    conv = (Stage('conv', C.source(g), C.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
            if word_fixture else tf32_stage(g, grid=grid))
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, words) for name, words in buffers)
    scalars = [('rows', 0), ('count', 0)]
    stages = [conv, tail]
    if wgmma:
        from bench.kernelbench.l2.common import wgmma_conv as WC
        stages = WC.prefix(g, wgmma) + [tail]
        allocations += [Allocation('nhwc', g.inputs), Allocation('krsc', g.weights)]
        scalars.append(('pixels', 0))
    if fused:
        stages = stages[:2] + [fused_stage(g, wgmma)]
        allocations = [a for a in allocations if a.name != 'y']
        scalars = [scalar for scalar in scalars if scalar[0] != 'count']
    s = PipelineSpec(allocations, scalars, stages)
    s.geometry, s.rows_capacity, s.wgmma = g, g.rows, wgmma
    s.hardware_erf, s.fused = hardware_erf, fused
    s.full = dict(rows=g.rows) if fused else dict(rows=g.rows, count=g.outputs)
    if wgmma:
        s.full['pixels'] = g.batches * g.plane
        s.consistent = lambda v: (v.get('count', 0) <= v['rows'] * g.out_plane and v['pixels'] % g.plane == 0
                                  and v['pixels'] // g.plane >= -(-v['rows'] // g.oc))
    else:
        s.consistent = lambda v: v['count'] <= v['rows'] * g.out_plane
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, s.rows_capacity)
    partial, zero = dict(rows=rows, count=rows * g.out_plane - 1), dict(rows=0, count=0)
    if getattr(s, 'wgmma', 0):
        partial['pixels'] = -(-rows // g.oc) * g.plane
        zero['pixels'] = 0
    if s.fused:
        for values in (partial, zero):
            del values['count']
    return [dict(s.full), partial, zero]


def active_words(s, name, values):
    if name == 'nhwc':
        return values['pixels'] * s.geometry.ic
    if name == 'krsc':
        return s.geometry.weights
    return values['rows'] * s.geometry.out_plane if name == 'y' or s.fused else values['count']
