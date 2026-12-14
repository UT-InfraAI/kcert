"""Checked strict convolution, sigmoid and shifted GroupNorm stages for L2 #21."""
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common import convs, norms
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, fold_steps
from bench.kernelbench.l2.gemm import stages as G

INPUTS = ('x', 'w', 'conv_bias', 'extra_bias', 'scale', 'gamma', 'beta')
TILE = (32, 64, 40, 16, 64, 2, 1)
GROUPS, EPS = 8, 1e-5
ACTIVATION_INPUTS = ('conv_bias', 'extra_bias', 'scale')


def sigmoid_chain(g):
    return [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane),
            ('add_channel', 'extra_bias', g.oc, g.out_plane), ('mul_channel', 'scale', g.oc, g.out_plane),
            ('sigmoid',)]


def activation(g, block):
    inputs = [('y', g.outputs), *((name, g.oc) for name in ACTIVATION_INPUTS)]
    views = G.Views([*inputs, ('z', g.outputs)], ['count'])
    emitter, body = G.Emitter(), []
    word = G.emit_chain(emitter, views, sigmoid_chain(g), '%i', g.out_plane, body)
    body.append(views.store('z', '%i', word))
    return flat_stage('sigmoid', views, emitter, body, ['y', *ACTIVATION_INPUTS, 'z'],
                      'activated_count', g.outputs, block, 4)


def finish(g, groups, elements, fused, block):
    if fused:
        buffers = [('y', g.outputs), *((name, g.oc) for name in ACTIVATION_INPUTS)]
        chain = sigmoid_chain(g)
    else:
        buffers = [('z', g.outputs)]
        chain = [('load', 'z')]
    buffers += [('mean', groups), ('denom', groups), ('gamma', g.oc), ('beta', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    chain += [('normalize', 'mean', 'denom', 'flat', elements),
              ('mul_channel', 'gamma', g.oc, g.out_plane), ('add_channel', 'beta', g.oc, g.out_plane)]
    word = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', word))
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, block, 4)


def shifted_sigmoid(g):
    def transform(root, fold, value):
        extra = fold.op('extra', f'memref.load %extra_bias[%bias_index] : memref<{g.oc}xf32>')
        scale = fold.op('scale_value', f'memref.load %scale[%bias_index] : memref<{g.oc}xf32>')
        added = fold.op('added', f'arith.addf {value}, {extra} : f32')
        scaled = fold.op('scaled', f'arith.mulf {added}, {scale} : f32')
        emitter, body = G.Emitter(), []
        result = G.emit_sigmoid(emitter, scaled, body)
        for constant in emitter.root()[2:]:
            root.raw(constant)
        for operation in body:
            fold.raw(operation)
        return result

    return transform


def spec(batch=128, side=256, tile=TILE, *, ic=8, oc=32, groups_per_batch=GROUPS,
         word_fixture=False, fused=False, moment_block=128, moment_unroll=8, out_block=256):
    if groups_per_batch <= 0 or oc % groups_per_batch:
        raise ValueError('normalization groups must divide output channels')
    channels = oc // groups_per_batch
    g = Conv(batch * oc, oc, ic, (side, side), (3, 3))
    height, width = g.out
    groups, elements = batch * groups_per_batch, channels * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('GroupNorm requires an exactly representable positive group size')
    conv, _ = convs.direct_stage(g, tile)
    if word_fixture:
        conv.steps = []
        conv.marker = None
    binding = ('scalar', 'groups')
    statistics_input = 'shift' if fused else 'z'
    if fused:
        transform = dict(bias=(g.oc, groups_per_batch, channels, 0), value_transform=shifted_sigmoid(g),
                         value_inputs=(('extra_bias', g.oc), ('scale', g.oc)))
        text, views, anchor = norms.sample_mean('shift', groups=groups, digits=[(1, 1)],
                                                 group_stride=elements, inputs=g.outputs, **transform)
        first = Stage('shift', text, buffer_contract(views, groups),
                      ['y', *ACTIVATION_INPUTS, 'shift', binding],
                      [('loop.map_output_folds', anchor['map_site'], [groups, 32], [])])
        moment_inputs = ['y', *ACTIVATION_INPUTS, 'shift']
    else:
        transform = {}
        first = activation(g, 256)
        moment_inputs = ['z']
    text, views, raw = norms.moments_fold(
        'moments', groups=groups, digits=[(channels, g.out_plane), (width, 1)],
        group_stride=elements, count=height, pitch=width, inputs=g.outputs, mode='raw',
        shift_stride=elements, shift_view=fused, **transform)
    moments = Stage('moments', text, buffer_contract(views, groups), [*moment_inputs, 's1', 's2', binding],
                    fold_steps(raw, groups, moment_block, unroll=moment_unroll))
    text, views, stat = norms.stats('stats', groups=groups, count=raw['owners'], elements=elements,
                                    epsilon=EPS, inputs=g.outputs, partials=raw['outputs'],
                                    shift_stride=elements, shift_view=fused)
    statistics = Stage('stats', text, buffer_contract(views, groups),
                       [statistics_input, 's1', 's2', 'mean', 'denom', binding],
                       [('index.narrow_readonly', stat['fold_site'], [32], []),
                        ('loop.map_output_folds', stat['map_site'], [groups, 32], [])])
    stages = [conv, first, moments, statistics, finish(g, groups, elements, fused, out_block)]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, g.oc) for name in INPUTS[2:])
    allocations.extend(Allocation(name, words) for name, words in (
        ('y', g.outputs), (statistics_input, groups if fused else g.outputs), ('out', g.outputs),
        ('s1', raw['outputs']), ('s2', raw['outputs']), ('mean', groups), ('denom', groups)
    ))
    full = {'rows': g.rows}
    if not fused:
        full['activated_count'] = g.outputs
    full.update(groups=groups, count=g.outputs)
    s = PipelineSpec(allocations, [(name, 0) for name in full], stages)
    s.full, s.geometry, s.fused = full, g, fused
    s.rows_capacity = g.rows
    s.norm_groups, s.elements = groups_per_batch, elements
    s.owners, s.path_additions = raw['owners'], height + raw['owners']

    def consistent(values):
        published = values['rows'] * g.out_plane
        return (values.get('activated_count', published) == published and
                values['groups'] * elements <= published and values['count'] <= values['groups'] * elements)

    s.consistent = consistent
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    activated = rows * g.out_plane
    groups = activated // s.elements
    partial = dict(rows=rows, groups=groups, count=groups * s.elements - 1)
    if not s.fused:
        partial['activated_count'] = activated
    return [dict(s.full), partial, {name: 0 for name in s.full}]


def active_words(s, name, values):
    if name == 'y':
        return values['rows'] * s.geometry.out_plane
    if name == 'z':
        return values['activated_count']
    if name == 'out':
        return values['count']
    return values['groups'] * (s.owners if name in ('s1', 's2') else 1)
