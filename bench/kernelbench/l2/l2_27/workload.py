"""KernelBench #27: direct Conv3d, HardSwish, shifted group statistics and channel means."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l2.common import convs, norms, reductions
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import fold_steps
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

PROBLEM = 27
BATCH, IC, OC, GROUPS = 1024, 3, 16, 4
SPATIAL, KERNEL = (16, 32, 32), (4, 4, 4)
EPS = 1e-5
RECIPROCAL = 0x3E2AAAAB
INPUTS = ('x', 'w', 'conv_bias', 'gamma', 'beta')
GRID = 216
FP32_TILE = (16, 64, 32, 16, 64, 2, 1)


def geometry(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL):
    return standard.Conv(batch * oc, oc, ic, tuple(spatial), KERNEL)


def hard_swish(root, body, value):
    """The pinned CUDA HardSwish, including its rounded reciprocal and clamp order."""
    three = root.op('hard_three', 'arith.constant 3.0 : f32')
    six = root.op('hard_six', 'arith.constant 6.0 : f32')
    reciprocal = root.op('hard_reciprocal', f'arith.constant 0x{RECIPROCAL:08X} : f32')
    shifted = body.op('hard_shifted', f'arith.addf {value}, {three} : f32')
    below = body.op('hard_below', f'arith.cmpf ogt, %initial, {shifted} : f32')
    low = body.op('hard_low', f'arith.select {below}, %initial, {shifted} : f32')
    above = body.op('hard_above', f'arith.cmpf ogt, {low}, {six} : f32')
    gate = body.op('hard_gate', f'arith.select {above}, {six}, {low} : f32')
    product = body.op('hard_product', f'arith.mulf {value}, {gate} : f32')
    return body.op('hard', f'arith.mulf {product}, {reciprocal} : f32')


def spec(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL, groups=GROUPS, *, grid=GRID,
         moment_block=128, moment_unroll=7, strict=False, word_fixture=False, tile=FP32_TILE):
    g = geometry(batch, ic, oc, spatial)
    depth, height, width = g.out
    if groups < 1 or oc % groups:
        raise ValueError('normalization groups must divide the output channels')
    cpg = oc // groups
    slices, elements = batch * groups, cpg * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('group size must be an exactly representable FP32 count')
    if strict:
        conv, _ = convs.direct_stage(g, tile)
    elif word_fixture:
        conv = Stage('conv', standard.source(g), standard.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
    else:
        conv = tf32_stage(g, grid=grid)
    grouped = ('scalar', 'groups')
    covered = ('scalar', 'covered')
    finished = ('scalar', 'out_rows')
    # Each group reads its first activated word, and moments use that same shift.
    text, views, k = norms.sample_mean('shift', groups=slices, digits=[(1, 1)], group_stride=elements,
                                       inputs=g.outputs, bias=(oc, groups, cpg, 0), value_transform=hard_swish)
    shift = Stage('shift', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', grouped],
                  [('loop.map_output_folds', k['map_site'], [slices, 32], [])])
    text, views, m = norms.moments_fold(
        'moments', groups=slices, digits=[(cpg, g.out_plane), (depth, height * width), (width, 1)],
        group_stride=elements, count=height, pitch=width, inputs=g.outputs, mode='raw',
        shift_view=True, bias=(oc, groups, cpg, 0), value_transform=hard_swish)
    moments = Stage('moments', text, buffer_contract(views, slices),
                    ['y', 'conv_bias', 'k', 's1', 's2', grouped],
                    fold_steps(m, slices, moment_block, unroll=moment_unroll))
    # Reduce depth while retaining per-channel first and second moments at each width.
    text, views, c = norms.moments_fold('combine', groups=g.rows, digits=[(width, 1)],
                                        group_stride=depth * width, count=depth, pitch=width,
                                        inputs=m['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, g.rows), ['s1', 's2', 'c1', 'c2', covered],
                    fold_steps(c, g.rows, 32, unroll=8))
    text, views, st = norms.stats('stats', groups=slices, count=cpg * width, elements=elements,
                                  epsilon=EPS, inputs=g.outputs, partials=c['outputs'], shift_view=True)
    stats = Stage('stats', text, buffer_contract(views, slices), ['k', 'c1', 'c2', 'mean', 'denom', grouped],
                  [('index.narrow_readonly', st['fold_site'], [32], []),
                   ('loop.unroll_hint', st['fold_site'], [16], []),
                   ('loop.map_output_folds', st['map_site'], [slices, 32], [])])
    # The channel mean shares the first-moment partials used by the group statistics.
    text, views, out = reductions.row_fold(
        'channel_mean', rows=g.rows, columns=1, count=width, pitch=1, row_stride=width,
        divisor=g.out_plane, epilogue=[('addf', 'shift'), ('subf', 'mean'), ('divf', 'denom'),
                                      ('mulf', 'gamma'), ('addf', 'beta')],
        row_views=('gamma', 'beta'), channels=oc, slice_views=('shift', 'mean', 'denom'), slice_div=cpg, slices=slices)
    finish = Stage('out', text, buffer_contract(views, g.rows),
                   ['c1', 'gamma', 'beta', 'k', 'mean', 'denom', 'out', finished],
                   [('index.narrow_readonly', out['fold_site'], [32], []),
                    ('loop.unroll_hint', out['fold_site'], [8], []),
                    ('loop.map_output_folds', out['map_site'], [g.rows, 32], [])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, oc) for name in INPUTS[2:])
    allocations.extend(Allocation(name, size) for name, size in (
        ('y', g.outputs), ('k', slices), ('s1', m['outputs']), ('s2', m['outputs']),
        ('c1', c['outputs']), ('c2', c['outputs']), ('mean', slices), ('denom', slices), ('out', g.rows)))
    full = {'rows': g.rows, 'groups': slices, 'covered': g.rows, 'out_rows': g.rows}
    s = PipelineSpec(allocations, [(name, 0) for name in full], [conv, shift, moments, combine, stats, finish])
    s.geometry, s.rows_capacity, s.full = g, g.rows, full
    s.cpg, s.elements, s.slices, s.moment_owners = cpg, elements, slices, m['owners']
    s.group_additions = height + depth + cpg * width
    s.channel_additions = height + depth + width

    def consistent(values):
        return (values['covered'] == values['groups'] * cpg and
                values['out_rows'] <= values['covered'] <= values['rows'])

    s.consistent = consistent
    return s


def activities(s):
    rows = min(s.geometry.oc + 1, s.geometry.rows)
    groups = rows // s.cpg
    covered = groups * s.cpg
    return [dict(s.full), dict(rows=rows, groups=groups, covered=covered, out_rows=max(0, covered - 1)),
            {name: 0 for name in s.full}]


def active_words(s, name, values):
    if name == 'y':
        return values['rows'] * s.geometry.out_plane
    if name == 'out':
        return values['out_rows']
    if name in ('s1', 's2'):
        return values['groups'] * s.moment_owners
    if name in ('c1', 'c2'):
        return values['covered'] * s.geometry.out[-1]
    return values['groups']
