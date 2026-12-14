"""Checked nested fusion of pooling with the #65 or #85 pointwise tail."""
from math import prod

from bench.kernelbench.l2.l2_65 import workload as l265
from bench.kernelbench.l2.l2_85 import workload as l285
from bench.kernelbench.l2.common import affine_epilogue, sources
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G


BLOCK = 256


def average_pool(rows, channels, plane, window, epilogue, constants):
    source, views, info = sources.window_pool(
        'conv_average_pool', rows=rows, channels=channels, plane=plane, window=window, fold='sum',
        divisor=prod(window), prologue=[('addf', 'conv_bias')], row_views=('conv_bias',),
        epilogue=epilogue, constants=constants)
    return source, views, info, ['conv_bias']


def max_pool(rows, channels, plane, window, groups, epilogue, constants):
    if channels % groups:
        raise ValueError('normalization groups must evenly partition channels')
    source, views, info = sources.window_pool(
        'gn_scale_max_pool', rows=rows, channels=channels, plane=plane, window=window, fold='max',
        prologue=[('addf', 'conv_bias'), ('subf', 'mean'), ('divf', 'denom'), ('mulf', 'weight'), ('addf', 'bias'),
                  ('mulf', 'scale')],
        row_views=('conv_bias', 'weight', 'bias', 'scale'), slice_views=('mean', 'denom'),
        slice_rows=channels // groups, epilogue=epilogue, constants=constants)
    return source, views, info, ['conv_bias', 'weight', 'bias', 'scale', 'mean', 'denom']


def spec(problem, fused=False, batches=None, channels=None, plane=None, groups=None, reference=False):
    config = {65: l265, 85: l285}[problem]
    batches = config.BATCH if batches is None else batches
    channels = config.OC if channels is None else channels
    plane = config.geometry().out if plane is None else plane
    window = (config.POOL, config.POOL)
    groups = l285.GROUPS if groups is None else groups
    if len(plane) != 2 or min(batches, channels, groups, *plane) < 1:
        raise ValueError('pool epilogues require positive bounded 2D shapes')
    if fused and reference:
        raise ValueError('select the checked fusion or the existing integrated source')
    rows = batches * channels
    if problem == 65:
        tail = [('sigmoid', ('zero', 'one', 'minus_one'))]
        constants = [('zero', 0.0), ('one', 1.0), ('minus_one', -1.0)]
        source, views, info, names = average_pool(
            rows, channels, plane, window, tail if reference else (), constants if reference else ())
    else:
        tail = [('clamp', ('low', 'high'))]
        constants = [('low', 0.0), ('high', 1.0)]
        source, views, info, names = max_pool(
            rows, channels, plane, window, groups, tail if reference else (), constants if reference else ())
    words, positions = info['outputs'], info['positions']
    intermediate = 'out' if reference else 'pooled'
    pool = Stage('pool', source, buffer_contract(views, rows), ['input', *names, intermediate, ('index', rows)],
                 [('loop.map_output_folds_tiled', info['map_site'], [rows, BLOCK, -(-positions // BLOCK)],
                   ['static_launch'])])
    allocation_names = ('input', *names, intermediate)
    allocations = [Allocation(name, length) for name, (length, _) in zip(allocation_names, views)]
    stages = [pool]
    if not reference:
        v = G.Views([('pooled', words), ('out', words)], ['count'])
        e, operations = G.Emitter(), sources.Text(8)
        output = sources._apply(operations, tail, '%word', {name: e.f32(value) for name, value in constants}, 'tail')
        body = [v.load('pooled', '%i', '%word'), *(line.strip() for line in operations.lines),
                v.store('out', '%i', output)]
        consumer = flat_stage('activation', v, e, body, ['pooled', 'out'], 'count', words, BLOCK, 0)
        consumer.bindings[-1] = ('index', words)
        allocations.append(Allocation('out', words))
        stages = [affine_epilogue.fuse(pool, consumer, intermediate='pooled', nested=True,
                                       name='pool_activation')] if fused else [pool, consumer]
    plan = PipelineSpec(allocations, [], stages)
    plan.shape = (batches, channels, *plane)
    plan.pool, plan.window, plan.groups = info, window, groups
    plan.inputs, plan.full = ('input', *names), {}
    return plan
