"""Existing checked 3D convolution and normalization stages for Level 2 #48 and #60."""
from bench.kernelbench.l1.conv.conv_standard.workload import Conv, contract, source
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common import convs, norms
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, fold_steps
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage


BATCH = 128
IC = 3
OC = 16
KERNEL = (3, 3, 3)
STRIDE = (2, 2, 2)
PADDING = (1, 1, 1)
OUTPUT_PADDING = (0, 0, 0)
SPATIAL = {48: (16, 64, 64), 60: (16, 32, 32)}
TF32_GRID = 216
PHASE_LAUNCH = (8, 32, 32, 512, 0)
GROUPS = 4
EPS = 1e-5
SIXTH = norms.nearest(1 / 6)
INPUTS = {48: ('x', 'w', 'conv_bias', 'scale', 'multiplier'),
          60: ('x', 'w', 'conv_bias', 'gamma', 'beta')}


def activation(problem, g, block, vector):
    chain = [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane)]
    if problem == 48:
        out, parameters = 'out', ('conv_bias', 'scale', 'multiplier')
        chain.extend([('mul_channel', 'scale', g.oc, g.out_plane), ('tanh',),
                      ('mul_channel', 'multiplier', g.oc, g.out_plane), ('sigmoid',)])
    else:
        out, parameters = 'z', ('conv_bias',)
        chain.append(('swish',))
    bindings = ['y', *parameters, out]
    views = G.Views([('y', g.outputs), *((name, g.oc) for name in parameters), (out, g.outputs)], ['count'])
    emitter, body = G.Emitter(), []
    result = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store(out, '%i', result))
    return flat_stage(out, views, emitter, body, bindings, 'count' if problem == 48 else 'activated_count',
                      g.outputs, block, vector)


def finish(g, groups, elements, block, vector):
    buffers = [('z', g.outputs), ('mean', groups), ('denom', groups),
               ('gamma', g.oc), ('beta', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    chain = [('load', 'z'), ('normalize', 'mean', 'denom', 'flat', elements),
             ('mul_channel', 'gamma', g.oc, g.out_plane), ('add_channel', 'beta', g.oc, g.out_plane)]
    v = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    gate = G.emit_chain(emitter, views, [('given', v), ('add', 3.0), ('hardtanh', 0.0, 6.0)],
                        '%i', g.out_plane, body)
    body.extend([f'%product = arith.mulf {v}, {gate} : f32',
                 f'%hard = arith.mulf %product, {emitter.f32(SIXTH)} : f32',
                 views.store('out', '%i', '%hard')])
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def spec(problem, batch=BATCH, spatial=None, ic=IC, oc=OC, *, grid=TF32_GRID, conv_launch=PHASE_LAUNCH,
         block=256, vector=4, norm_groups=GROUPS, moment_block=128, moment_unroll=7, stats_block=32,
         word_fixture=False):
    spatial = tuple(spatial or SPATIAL[problem])
    if problem == 48:
        g = Conv(batch * oc, oc, ic, spatial, KERNEL)
        conv = (Stage('conv', source(g), contract(g), ['x', 'w', 'y', ('scalar', 'rows')], [])
                if word_fixture else tf32_stage(g, grid=grid))
        launch = [grid]
    elif problem == 60:
        g = ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, OUTPUT_PADDING, None, 1)
        conv, launch = convs.transposed_stage(g, conv_launch)
    else:
        raise ValueError(problem)
    stages = [conv, activation(problem, g, block, vector)]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, oc) for name in INPUTS[problem][2:])
    allocations.extend([Allocation('y', g.outputs), Allocation('out', g.outputs)])
    full = {'rows': g.rows, 'count': g.outputs}
    if problem == 60:
        depth, height, width = g.out
        if norm_groups < 1 or oc % norm_groups:
            raise ValueError('normalization groups must divide the output channels')
        channels = oc // norm_groups
        groups, elements = batch * norm_groups, channels * g.out_plane
        if not 1 < elements <= 2**24:
            raise ValueError('GroupNorm needs multiple elements and an exact FP32 count')
        outer = channels * depth
        binding = ('scalar', 'groups')
        # Coalesced width owners fold height, then channel/depth, then width.
        raw_text, raw_views, raw = norms.moments_fold(
            'moments', groups=groups, digits=[(outer, height * width), (width, 1)], group_stride=elements,
            count=height, pitch=width, inputs=g.outputs, mode='raw', shift_stride=elements)
        combine_text, combine_views, combine = norms.moments_fold(
            'combine', groups=groups, digits=[(width, 1)], group_stride=raw['owners'],
            count=outer, pitch=width, inputs=raw['outputs'], mode='partial')
        stats_text, stats_views, stats = norms.stats(
            'stats', groups=groups, count=width, elements=elements, epsilon=EPS, inputs=g.outputs,
            partials=combine['outputs'], shift_stride=elements)
        stages.extend([
            Stage('moments', raw_text, buffer_contract(raw_views, groups), ['z', 's1', 's2', binding],
                  fold_steps(raw, groups, moment_block, unroll=moment_unroll)),
            Stage('combine', combine_text, buffer_contract(combine_views, groups), ['s1', 's2', 'c1', 'c2', binding],
                  fold_steps(combine, groups, moment_block, unroll=moment_unroll)),
            Stage('stats', stats_text, buffer_contract(stats_views, groups), ['z', 'c1', 'c2', 'mean', 'denom', binding],
                  [('index.narrow_readonly', stats['fold_site'], [32], []),
                   ('loop.map_output_folds', stats['map_site'], [groups, stats_block], [])]),
            finish(g, groups, elements, block, vector),
        ])
        allocations.extend([Allocation('z', g.outputs),
                            Allocation('s1', raw['outputs']), Allocation('s2', raw['outputs']),
                            Allocation('c1', combine['outputs']), Allocation('c2', combine['outputs']),
                            Allocation('mean', groups), Allocation('denom', groups)])
        full.update(groups=groups, activated_count=g.outputs)
    s = PipelineSpec(allocations, [(name, 0) for name in full], stages)
    s.problem, s.geometry, s.rows_capacity, s.full, s.conv_launch = problem, g, g.rows, full, launch
    if problem == 60:
        s.norm_groups, s.elements = norm_groups, elements
        s.owners, s.path_additions = raw['owners'], height + outer + width

    def consistent(values):
        rows, count = values['rows'], values['count']
        if problem == 48:
            return count <= rows * g.out_plane
        groups = values['groups']
        return (values['activated_count'] == rows * g.out_plane and
                groups * s.elements <= values['activated_count'] and count <= groups * s.elements)

    s.consistent = consistent
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    partial = {'rows': rows, 'count': rows * g.out_plane - 1}
    if s.problem == 60:
        groups = rows * g.out_plane // s.elements
        partial.update(groups=groups, activated_count=rows * g.out_plane, count=groups * s.elements - 1)
    return [dict(s.full), partial, {name: 0 for name in s.full}]


def active_words(s, name, values):
    if name == 'y':
        return values['rows'] * s.geometry.out_plane
    if name == 'out':
        return values['count']
    if name == 'z':
        return values['activated_count']
    widths = dict(s1=s.owners, s2=s.owners, c1=s.geometry.out[-1], c2=s.geometry.out[-1], mean=1, denom=1)
    return values['groups'] * widths[name]
