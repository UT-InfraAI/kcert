"""Existing TF32 phase convolution, reductions, and GELU for Level 2 #36 and #93."""
from bench.kernelbench.l1.conv.conv_transpose_common import workload as transposed
from bench.kernelbench.l2.l2_32 import workload as min_workload
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_tconv.stages import conv_stage


IC, OC = 64, 128
STRIDE = (2, 2)
PHASES = ((0, 0), (0, 1), (1, 0), (1, 1))
SHAPES = {36: (16, (128, 128), (3, 3), (1, 1)), 93: (128, (64, 64), (4, 4), (0, 0))}
INPUTS = {36: ('x', 'w', 'b0', 'bias'), 93: ('x', 'w', 'b0')}
ADD, MULTIPLY = 0.5, 2.0
GRIDS = {36: 215, 93: 323}


def geometry(problem, batch=None, spatial=None, ic=IC, oc=OC):
    b, shape, kernel, padding = SHAPES[problem]
    return transposed.ConvTranspose((b if batch is None else batch) * oc, oc, ic,
                                    shape if spatial is None else tuple(spatial), kernel, STRIDE, padding, padding,
                                    None, 1)


def direct_shapes(problem, g):
    if problem == 36:
        return [((g.spatial[0] + h, g.spatial[1] + w), (1 + h, 1 + w)) for h, w in PHASES]
    spatial = tuple(((size + 4) // 4) * 4 + 1 for size in g.spatial)
    return [(spatial, (2, 2))] * 4


def min_stage(g, block, unroll):
    source = min_workload.min_source(g)
    factor = b'arith.constant 0x40000000 : f32'
    if source.count(factor) != 1:
        raise AssertionError('channel minimum template has changed')
    source = source.replace(factor, b'arith.constant 0x3F800000 : f32')
    site = min_workload.MIN_PREFIX
    steps = []
    if unroll:
        steps.append(('loop.unroll_hint', [site, 2, 0], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', [site], [g.batches, block, tiles(g.out_plane, block)], ['static_launch']))
    return Stage('minimum', source, min_workload.min_contract(g),
                 ['y', 'b0', 'minimum', ('scalar', 'images')], steps)


def sum_stage(g, block, unroll):
    h, w = g.out
    source, views, sites = sources.segment_fold(
        'height_sum', rows=g.batches, columns=w, count=h, pitch=w, row_stride=g.out_plane)
    steps = []
    if unroll:
        steps.append(('loop.unroll_hint', sites['fold_site'], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', sites['map_site'], [g.batches, block, tiles(w, block)], ['static_launch']))
    return Stage('sum', source, buffer_contract(views, g.batches), ['minimum', 'sum', ('scalar', 'images')], steps)


def finish(problem, g, block, vector, *, hardware_erf=False):
    if problem == 36:
        words = g.batches * g.out[-1]
        buffers = [('sum', words), ('bias', 1), ('out', words)]
        chain = [('load', 'sum'), ('gelu_hw' if hardware_erf else 'gelu',), ('add_first', 'bias')]
    else:
        words = g.outputs
        buffers = [('y', words), ('b0', g.oc), ('out', words)]
        chain = [('load', 'y'), ('add_channel', 'b0', g.oc, g.out_plane), ('add', ADD), ('minimum', 0.0),
                 ('gelu',), ('mul', MULTIPLY)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    result = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('out', views, emitter, body, [n for n, _ in buffers], 'count', words, block, vector)


def spec(problem, batch=None, spatial=None, ic=IC, oc=OC, *, grid=None, phase_staged=True,
         block=256, vector=4, min_block=128, min_unroll=8, sum_block=64, sum_unroll=8,
         word_fixture=False):
    g = geometry(problem, batch, spatial, ic, oc)
    if word_fixture:
        conv = Stage('conv', transposed.source(g, rounded=True), transposed.contract(g),
                     ['x', 'w', 'y', ('scalar', 'rows')], [])
    else:
        conv = conv_stage(g, GRIDS[problem] if grid is None else grid, phase_staged=phase_staged)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('y', g.outputs)]
    stages = [conv]
    full = dict(rows=g.rows, count=g.outputs)
    if problem == 36:
        stages.extend([min_stage(g, min_block, min_unroll), sum_stage(g, sum_block, sum_unroll)])
        allocations.extend([Allocation('bias', 1), Allocation('minimum', g.batches * g.out_plane),
                            Allocation('sum', g.batches * g.out[-1])])
        full.update(images=g.batches, count=g.batches * g.out[-1])
    allocations.append(Allocation('out', full['count']))
    stages.append(finish(problem, g, block, vector))
    s = PipelineSpec(allocations, [(name, 0) for name in full], stages)
    s.problem, s.geometry, s.rows_capacity, s.full = problem, g, g.rows, full

    def consistent(v):
        if problem == 36:
            return v['images'] * g.oc <= v['rows'] and v['count'] <= v['images'] * g.out[-1]
        return v['count'] <= v['rows'] * g.out_plane

    s.consistent = consistent
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    partial = dict(rows=rows, count=rows * g.out_plane - 1)
    if s.problem == 36:
        partial.update(images=1, count=g.out[-1] - 1)
    return [dict(s.full), partial, {name: 0 for name in s.full}]


def active_words(s, name, values):
    g = s.geometry
    if name == 'y':
        return values['rows'] * g.out_plane
    if name == 'minimum':
        return values['images'] * g.out_plane
    if name == 'sum':
        return values['images'] * g.out[-1]
    return values['count']
