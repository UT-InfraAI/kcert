"""Existing checked convolution, reduction and training BatchNorm schedules for #67 and #73."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l2.l2_71.workload import TILE
from bench.kernelbench.l2.common import convs, norms, padded_wgmma_conv, reductions, wgmma_conv
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, fold_steps
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

PROBLEMS = (67, 73)
BATCH, IC, OC = 128, 8, 64
SPATIAL = {67: (256, 256), 73: (128, 128)}
KERNEL = (3, 3)
EPS, MOMENTUM, KEEP, SCALE = 1e-5, 0.1, 0.9, 2.0
INPUTS = {67: ('x', 'w', 'conv_bias'), 73: ('x', 'w', 'conv_bias', 'gamma', 'beta', 'rm', 'rv')}


def geometry(problem, batch=BATCH, ic=IC, oc=OC, spatial=None):
    return standard.Conv(batch * oc, oc, ic, tuple(spatial or SPATIAL[problem]), KERNEL)


def mean_stages(g, block, unroll, first_terms, *, tanh_gelu=False):
    count = first_terms or g.out[0]
    if count < 1 or g.out_plane % count:
        raise ValueError('the first spatial fold must partition the output plane')
    owners = g.out_plane // count
    activation = 'gelu_tanh' if tanh_gelu else 'gelu'
    fold = G.Fold(
        'gelu_moments', outer=g.rows, J=owners, K=count, P=g.out_plane, Q=1, S=owners,
        reader=('chain', [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane), (activation,)], g.out_plane),
        combine='sum', epilogue=('plain',), rows=g.rows, n=g.out_plane,
        outputs=('partial',), out_words=g.rows * owners)
    text, site, views = fold.source()
    first = Stage('gelu_moments', text, buffer_contract(
        [(words, name == 'partial') for name, words in views.buffers], g.rows),
        ['y', 'conv_bias', 'partial', ('scalar', 'rows')],
        fold_steps({'owners': owners, 'map_site': [site], 'fold_site': [site, 2, 2]},
                   g.rows, block, unroll=unroll))
    text, views, m = reductions.row_fold('channel_mean', rows=g.rows, columns=1, count=owners,
                                         pitch=1, row_stride=owners, divisor=g.out_plane)
    finish = Stage('out', text, buffer_contract(views, g.rows), ['partial', 'out', ('scalar', 'out_rows')],
                   [('index.narrow_readonly', m['fold_site'], [32], []),
                    ('loop.unroll_hint', m['fold_site'], [8], []),
                    ('loop.map_output_folds', m['map_site'], [g.rows, 32], [])])
    return [first, finish], [('partial', g.rows * owners), ('out', g.rows)], owners, count


def affine_output(g, block, vector):
    buffers = [('y', g.outputs), ('conv_bias', g.oc), ('mean', g.oc), ('denom', g.oc),
               ('gamma', g.oc), ('beta', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter = G.Emitter()
    body = [
        f'%row = arith.divui %i, {emitter.index(g.out_plane)} : index',
        f'%channel = arith.remui %row, {emitter.index(g.oc)} : index',
        views.load('y', '%i', '%v'), views.load('conv_bias', '%channel', '%b'),
        views.load('mean', '%channel', '%m'), views.load('denom', '%channel', '%d'),
        views.load('gamma', '%channel', '%w'), views.load('beta', '%channel', '%a'),
        '%biased = arith.addf %v, %b : f32',
        '%centered = arith.subf %biased, %m : f32',
        '%normalized = arith.divf %centered, %d : f32',
        '%weighted = arith.mulf %normalized, %w : f32',
        '%affine = arith.addf %weighted, %a : f32',
        f'%scaled = arith.mulf %affine, {emitter.f32(SCALE)} : f32',
        views.store('out', '%i', '%scaled'),
    ]
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def bn_stages(g, block, unroll, out_block, vector):
    height, width = g.out
    elements = g.batches * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('training normalization requires an exactly representable sample count greater than one')
    channel_bias = (g.oc, g.oc, 1, None)
    groups = ('scalar', 'groups')
    text, views, raw = norms.moments_fold(
        'moments', groups=g.oc, digits=[(g.batches, g.oc * g.out_plane), (width, 1)],
        group_stride=g.out_plane, count=height, pitch=width, inputs=g.outputs, mode='raw',
        shift_stride=g.out_plane, bias=channel_bias)
    moments = Stage('moments', text, buffer_contract(views, g.oc),
                    ['y', 'conv_bias', 's1', 's2', groups], fold_steps(raw, g.oc, block, unroll=unroll))
    text, views, c = norms.moments_fold(
        'combine', groups=g.oc, digits=[(width, 1)], group_stride=raw['owners'],
        count=g.batches, pitch=width, inputs=raw['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, g.oc),
                    ['s1', 's2', 'c1', 'c2', groups], fold_steps(c, g.oc, 32, unroll=8))
    text, views, stats = norms.stats(
        'stats', groups=g.oc, count=width, elements=elements, epsilon=EPS, inputs=g.outputs,
        partials=c['outputs'], shift_stride=g.out_plane, bias=channel_bias, running=(MOMENTUM, KEEP))
    statistics = Stage('stats', text, buffer_contract(views, g.oc),
                       ['y', 'conv_bias', 'c1', 'c2', 'rm', 'rv', 'mean', 'denom', 'new_rm', 'new_rv', groups],
                       [('index.narrow_readonly', stats['fold_site'], [32], []),
                        ('loop.unroll_hint', stats['fold_site'], [8], []),
                        ('loop.map_output_folds', stats['map_site'], [g.oc, 32], [])])
    allocations = [('s1', raw['outputs']), ('s2', raw['outputs']), ('c1', c['outputs']), ('c2', c['outputs'])]
    allocations.extend((name, g.oc) for name in ('mean', 'denom', 'new_rm', 'new_rv'))
    allocations.append(('out', g.outputs))
    return [moments, combine, statistics, affine_output(g, out_block, vector)], allocations, raw['owners']


def spec(problem, batch=BATCH, ic=IC, oc=OC, spatial=None, *, tile=TILE, grid=216,
         moment_block=128, moment_unroll=7, first_terms=0, out_block=256, vector=4,
         tf32=None, word_fixture=False, split_slots=0, wgmma_padded=False, tanh_gelu=False, guard_free_padded=False,
         guard_free_direct=False):
    if tanh_gelu and (problem != 67 or tf32 is False or word_fixture or split_slots or wgmma_padded):
        raise ValueError('tanh-form GELU uses the archived #67 direct TF32 convolution')
    if guard_free_padded and (wgmma_padded or not wgmma_conv.premised_requested()):
        raise ValueError('the IC8→32 route requires a guard-free WGMMA request')
    if guard_free_direct and (problem != 67 or tf32 is False or word_fixture or split_slots or
                              wgmma_padded or guard_free_padded):
        raise ValueError('guard-free direct MMA requires the #67 direct TF32 convolution')
    if wgmma_padded or guard_free_padded:
        if tf32 is False or split_slots or word_fixture:
            raise ValueError('padded WGMMA requires its own TF32 convolution prefix')
        tf32 = True
    if tf32 is None:
        tf32 = problem == 67
    if split_slots and (not tf32 or word_fixture):
        raise ValueError('split convolution requires its registered TF32 request')
    g = geometry(problem, batch, ic, oc, spatial)
    if word_fixture:
        conv = Stage('conv', standard.source(g, rounded=tf32), standard.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
    elif tf32:
        conv = tf32_stage(g, grid=grid, split_slots=split_slots)
        if guard_free_direct:
            conv.contract = standard.premised_contract(g)
    else:
        conv, _ = convs.direct_stage(g, tile)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, g.oc) for name in INPUTS[problem][2:])
    allocations.append(Allocation('y', g.outputs))
    if problem == 67:
        stages, scratch, owners, terms = mean_stages(g, moment_block, moment_unroll, first_terms, tanh_gelu=tanh_gelu)
        full = dict(rows=g.rows, out_rows=g.rows)

        def consistent(values):
            return values['out_rows'] <= values['rows']

    else:
        stages, scratch, owners = bn_stages(g, moment_block, moment_unroll, out_block, vector)
        terms = g.out[0]
        full = dict(rows=g.rows, groups=g.oc, count=g.outputs)

        def consistent(values):
            if values['rows'] == 0:
                return all(value == 0 for value in values.values())
            return values['rows'] == g.rows and values['groups'] == g.oc and 0 <= values['count'] <= g.outputs

    allocations.extend(Allocation(name, count) for name, count in scratch)
    s = PipelineSpec(allocations, [(name, 0) for name in full], [conv, *stages])
    s.geometry, s.problem, s.full, s.rows_capacity = g, problem, full, g.rows
    s.consistent, s.owners, s.first_terms = consistent, owners, terms
    s.tf32 = tf32
    s.split_slots = split_slots
    s.tanh_gelu = tanh_gelu
    s.guard_free_padded = guard_free_padded
    s.guard_free_direct = guard_free_direct
    if guard_free_padded:
        return padded_wgmma_conv.add_prefix(s, grid, staged=32)
    return padded_wgmma_conv.add_prefix(s, grid) if wgmma_padded else s


def activities(spec):
    g = spec.geometry
    rows = min(g.oc + 1, g.rows)
    if spec.problem == 67:
        partial = dict(rows=rows, out_rows=max(0, rows - 1))
    else:
        partial = dict(spec.full, count=min(rows * g.out_plane - 1, g.outputs))
    cases = [dict(spec.full), partial, {name: 0 for name in spec.full}]
    if hasattr(spec, 'physical'):
        cases = [padded_wgmma_conv.activity(spec, values) for values in cases]
    return cases


def active_words(spec, name, values):
    g = spec.geometry
    if name == 'y':
        return values['rows'] * g.out_plane
    if name == 'nhwc':
        return spec.physical.inputs if getattr(spec, 'fixed_layout', False) else values['padded_words']
    if name == 'krsc':
        return spec.physical.weights
    if spec.problem == 67:
        return values['out_rows'] if name == 'out' else values['rows'] * spec.owners
    if name == 'out':
        return values['count']
    width = spec.owners if name in ('s1', 's2') else g.out[-1] if name in ('c1', 'c2') else 1
    return values['groups'] * width


def advance_counter(counter):
    """Caller-owned count of successful training invocations with a representable next value."""
    if type(counter) is not int or not 0 <= counter < 2**63 - 1:
        raise ValueError('BatchNorm counter must have a signed i64 successor')
    return counter + 1
