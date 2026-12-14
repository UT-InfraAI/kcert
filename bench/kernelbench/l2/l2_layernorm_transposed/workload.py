"""Pass-order candidates for the last-spatial-axis LayerNorm in Level 2 #3 and #34."""
from itertools import product
from math import prod

from bench.kernelbench.l1.conv.conv_transpose_common import workload as T
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_gemm_groupnorm.workload import Geometry, group_stats
from bench.kernelbench.l2.l2_tconv.stages import conv_stage


def pointwise(name, buffers, ops, width, count, words, block, vector):
    emitter, views, body = G.Emitter(), G.Views(buffers, ['count']), []
    result = G.emit_chain(emitter, views, ops, '%i', width, body)
    body.append(views.store(buffers[-1][0], '%i', result))
    return flat_stage(name, views, emitter, body, [name for name, _ in buffers], count, words, block, vector)


def normalized_pool(g, norm_buffers, norm, block):
    """One owner per output. Normalize each input of its 2x2x2 window before pooling."""
    _, height, width = g.out
    pooled = tuple(axis // 2 for axis in g.out)
    output_plane = prod(pooled)
    count = g.rows * output_plane
    buffers = [*norm_buffers, ('out', count)]
    emitter, views, body = G.Emitter(), G.Views(buffers, ['count']), []

    def index(op, left, right):
        result = emitter.fresh(op)
        body.append(f'{result} = arith.{op} {left}, {right} : index')
        return result

    plane = emitter.index(output_plane)
    row = index('divui', '%i', plane)
    position = index('remui', '%i', plane)
    z = index('divui', position, emitter.index(pooled[1] * pooled[2]))
    hw = index('remui', position, emitter.index(pooled[1] * pooled[2]))
    y = index('divui', hw, emitter.index(pooled[2]))
    x = index('remui', hw, emitter.index(pooled[2]))
    base = index('muli', row, emitter.index(g.out_plane))
    for coord, stride in ((z, height * width), (y, width), (x, 1)):
        base = index('addi', base, index('muli', coord, emitter.index(2 * stride)))

    total = emitter.f32(0.0)
    for dz, dy, dx in product(range(2), repeat=3):
        offset = dz * height * width + dy * width + dx
        lane = base if not offset else index('addi', base, emitter.index(offset))
        value = G.emit_chain(emitter, views, norm, lane, width, body)
        carry = emitter.fresh('pool_sum')
        body.append(f'{carry} = arith.addf {total}, {value} : f32')
        total = carry
    averaged = emitter.fresh('pool_mean')
    body.append(f'{averaged} = arith.divf {total}, {emitter.f32(8.0)} : f32')
    result = G.emit_gelu(emitter, averaged, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('normalized_pool', views, emitter, body, [name for name, _ in buffers],
                      'pooled_count', count, block, 0)


def spec(problem, batch=32, ic=32, oc=64, spatial=(16, 32, 32), *, grid=216,
         staged=True, block=256, vector=4, stats_block=128, unroll=4, word_fixture=False, fuse_pool=False, fuse_bias=False):
    kernel, output_padding = {3: (3, 1), 34: (4, 0)}[problem]
    g = T.ConvTranspose(batch * oc, oc, ic, spatial, (kernel,) * 3, (2,) * 3,
                        (1,) * 3, (output_padding,) * 3)
    width = g.out[-1]
    groups = g.outputs // width
    buffers = [('x', g.inputs), ('w', g.weights), ('bias', g.oc), ('gamma', width),
               ('beta', width), ('y', g.outputs), ('mean', groups), ('denom', groups)]
    bias = [('load', 'y'), ('add_channel', 'bias', g.oc, g.out_plane)]
    pre_buffers = [('y', g.outputs), ('bias', g.oc)]
    if problem == 3:
        buffers.append(('sum_weight', 1))
        pre_buffers.append(('sum_weight', 1))
        bias.append(('add_first', 'sum_weight'))
    conv = (Stage('conv', T.source(g, rounded=True), T.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
            if word_fixture else conv_stage(g, grid, phase_staged=staged))
    stages = [conv]
    stats_geometry = Geometry(g.rows, g.out_plane, 1, width)
    if fuse_bias:
        stats = group_stats(stats_geometry, stats_block, g.rows, unroll, True,
                            inputs=pre_buffers, chain=bias)
        norm_buffers, norm = list(pre_buffers), list(bias)
    else:
        buffers.append(('z', g.outputs))
        stages.append(pointwise('bias', [*pre_buffers, ('z', g.outputs)], bias, width,
                                'count', g.outputs, block, vector))
        stats = group_stats(stats_geometry, stats_block, g.rows, unroll, True)
        norm_buffers, norm = [('z', g.outputs)], [('load', 'z')]
    stats.bindings[-1] = ('scalar', 'rows')
    stages.append(stats)
    norm_buffers += [('mean', groups), ('denom', groups), ('gamma', width), ('beta', width)]
    norm += [('normalize', 'mean', 'denom', 'flat', width), ('affine', 'gamma', 'beta')]
    scalars = [('rows', g.rows)]
    uses_count = not (problem == 3 and fuse_pool and fuse_bias)
    if uses_count:
        scalars.append(('count', g.outputs))
    if problem == 34:
        stages.append(pointwise('normalize_gelu', norm_buffers + [('out', g.outputs)],
                                norm + [('gelu',), ('mul', 1.0)], width, 'count', g.outputs, block, vector))
        buffers.append(('out', g.outputs))
        output_plane = g.out_plane
    elif fuse_pool:
        output_plane = prod(axis // 2 for axis in g.out)
        pooled = g.rows * output_plane
        buffers.append(('out', pooled))
        scalars.append(('pooled_count', pooled))
        stages.append(normalized_pool(g, norm_buffers, norm, block))
    else:
        buffers.append(('normalized', g.outputs))
        stages.append(pointwise('normalize', norm_buffers + [('normalized', g.outputs)],
                                norm, width, 'count', g.outputs, block, vector))
        source, views, info = sources.window_pool('pool', rows=g.rows, channels=g.oc, plane=g.out,
                                                  window=(2, 2, 2), fold='sum', divisor=8)
        output_plane = prod(info['pooled'])
        pooled = g.rows * output_plane
        stages.append(Stage('pool', source, buffer_contract(views, g.rows),
                            ['normalized', 'pooled', ('scalar', 'rows')],
                            [('loop.unroll_hint', info['fold_site'], [8], []),
                             ('loop.map_output_folds_tiled', info['map_site'], [g.rows, block, (output_plane + block - 1) // block], ['static_launch'])]))
        buffers.extend([('pooled', pooled), ('out', pooled)])
        scalars.append(('pooled_count', pooled))
        stages.append(pointwise('gelu', [('pooled', pooled), ('out', pooled)],
                                [('load', 'pooled'), ('gelu',)], info['pooled'][-1], 'pooled_count',
                                pooled, block, vector))
    s = PipelineSpec([Allocation(name, words) for name, words in buffers], scalars, stages)
    s.geometry, s.rows_capacity, s.problem = g, g.rows, problem
    s.output_plane, s.elements, s.groups = output_plane, width, g.out_plane // width
    s.path_additions = width
    s.full = dict(scalars)
    s.consistent = lambda values: ((not uses_count or values['count'] == values['rows'] * g.out_plane)
                                   and (problem == 34 or values['pooled_count'] == values['rows'] * output_plane))
    return s


def activities(s):
    rows = s.geometry.rows
    return [{name: full * active // rows for name, full in s.full.items()}
            for active in (rows, min(s.geometry.oc + 1, rows), 0)]


def active_words(s, name, values):
    return values['rows'] * s.allocations[s.index[name]].elements // s.geometry.rows
