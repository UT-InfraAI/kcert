"""L2 #38: AvgPool3d, TF32 ConvTranspose3d, clamp, spatial softmax and scale.

The spatial softmax uses the existing packet folds of the GEMM packages:
J strided partial maxima/sums followed by an ordered final fold over J.
With ``constant_shift`` (#542) the shift is the constant word 1, which bounds
every clamped logit (SpatialPolicy.v, ``l2ts38_bounded``), so the row-maximum
folds are absent and only the sum folds and the normalization read ``y``.
"""
from math import prod

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.gemm import problems as P
from bench.kernelbench.l2.l2_tconv.stages import conv_stage

PROBLEM = 38
FILE = '38_ConvTranspose3d_AvgPool_Clamp_Softmax_Multiply.py'
BATCH, IC, OC = 32, 32, 64
SPATIAL = (32, 64, 64)
KERNEL, STRIDE, PADDING, OUTPUT_PADDING = (3, 3, 3), (2, 2, 2), (1, 1, 1), (1, 1, 1)


def geometry(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL):
    if any(n % 2 or n < 2 for n in spatial):
        raise ValueError('the average pool requires complete two-element windows')
    return ConvTranspose(batch*oc, oc, ic, tuple(n//2 for n in spatial), KERNEL, STRIDE, PADDING, OUTPUT_PADDING)


def spec(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL, *, grid=431, pool_block=128, packet=256, finish_block=256,
         finish_grid=0, phase_staged=False, constant_shift=False, sum_unroll=0, finish_vectorize=False):
    g = geometry(batch, ic, oc, spatial)
    rows, width = g.rows, g.out_plane
    J = min(packet, max(1, width//4))
    if width % J:
        raise ValueError('packets must divide the spatial row')
    K, T = width//J, min(32, oc)
    if rows % T or oc % T:
        raise ValueError('final row tiles must divide each complete batch')
    text, views, info = sources.window_pool('input_average_pool', rows=batch*ic, channels=ic,
                                          plane=spatial, window=(2, 2, 2), fold='sum', divisor=8.0)
    pool = Stage('pool', text, buffer_contract(views, batch*ic), ['x', 'pooled', ('scalar', 'rows_pool')],
                 [('loop.map_output_folds_tiled', info['map_site'],
                   [batch*ic, pool_block, -(-g.plane//pool_block)], ['static_launch'])])
    conv = conv_stage(g, grid, phase_staged=phase_staged)
    conv.bindings[0] = 'pooled'
    conv.producers[0] = {'stage': 0}
    z = [('load', 'y'), ('add_channel', 'conv_bias', oc, width), ('hardtanh', 0.0, 1.0)]
    shift = [('exp_minus', 1.0)] if constant_shift else [('exp_shifted', 'rowmax', width)]
    folds = [('rowsum', 'sum', z+shift)]
    if not constant_shift:
        folds.insert(0, ('rowmax', 'max', z))
    extra, tail, scalars = [], [], []
    for name, combine, chain in folds:
        partial = P.make_fold(name+'_partial', rows, J=J, K=K, P=width, Q=1, S=J,
                              reader=('chain', chain, width), combine=combine, epilogue=('plain',),
                              rows=rows, n=width, outputs=(name+'_p',), out_words=rows*J)
        final = P.make_fold(name+'_final', rows//T, J=T, K=J, P=T*J, Q=J, S=1,
                            reader=('views', [(name+'_p', rows*J)]), combine=combine, epilogue=('plain',),
                            rows=rows, n=width, outputs=(name,), out_words=rows)
        stage = P.fold_stage(partial, block=J)
        if sum_unroll and name == 'rowsum':
            # The partial's ordered fold k < K: an advisory LLVM count; the decoded execution is unchanged.
            # Path: the output loop o, its loop j after two row lines, and the fold after two column lines.
            stage.plan = [('loop.unroll_hint', stage.plan[0][1]+[2, 2], [sum_unroll], [])]+stage.plan
        tail += [stage, P.fold_stage(final, block=T)]
        scalars += [(name+'_partial_outer', 0), (name+'_final_outer', 0)]
        extra += [Allocation(name+'_p', rows*J), Allocation(name, rows)]
    e = z+shift+[('div_row', 'rowsum', width), ('mul_channel', 'scale', oc, width)]
    tail += [P.flat_stage('normalize', rows, width, e, 'out', 'count', block=finish_block, vectorize=finish_vectorize)]
    if finish_grid:
        pass_name, sites, _, strings = tail[-1].plan[0]
        tail[-1].plan[0] = (pass_name, sites, [finish_grid, finish_block], strings)
    scalars += [('count', 0)]
    alloc = [Allocation('x', batch*ic*prod(spatial)), Allocation('w', g.weights), Allocation('conv_bias', oc),
             Allocation('scale', oc), Allocation('pooled', g.inputs), Allocation('y', g.outputs)]+extra+[Allocation('out', g.outputs)]
    sizes = {a.name: a.elements*4 for a in alloc}
    stages = [pool, conv]
    for old in tail:
        bindings = [name for name, _, _ in old.buffers]+[('scalar', name) for name, _, _ in old.scalars]
        stages.append(Stage(old.name, old.source, old.contract(sizes), bindings, old.plan))
    s = PipelineSpec(alloc, [('rows_pool', 0), ('rows', 0)]+scalars, stages)
    s.geometry, s.rows_capacity, s.spatial, s.packet, s.final_tile = g, rows, tuple(spatial), (J, K), T
    s.constant_shift, s.folds = constant_shift, tuple(name for name, _, _ in folds)
    s.full = {'rows_pool': batch*ic, 'rows': rows}
    for name in s.folds:
        s.full.update({name+'_partial_outer': rows, name+'_final_outer': rows//T})
    s.full['count'] = g.outputs

    def consistent(v):
        complete = v['rowsum_partial_outer']
        return (complete % T == 0 and
                all(v[n+'_partial_outer'] == complete and v[n+'_final_outer'] == complete//T for n in s.folds) and
                v['count'] == complete*width and complete <= v['rows'] and
                v['rows_pool'] >= -(-v['rows']//oc)*ic)
    s.consistent = consistent
    return s


def activities(s):
    g, T = s.geometry, s.final_tile
    partial = {'rows_pool': min(2, g.batches)*g.ic, 'rows': min(g.rows, g.oc+1)}
    for name in s.folds:
        partial.update({name+'_partial_outer': g.oc, name+'_final_outer': g.oc//T})
    partial['count'] = g.oc*g.out_plane
    return [dict(s.full), partial, {k: 0 for k in s.full}]
