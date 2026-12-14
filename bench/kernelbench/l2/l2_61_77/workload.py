"""Checked stride-one transposed convolution and normalization chains for Level 2 #61 and #77."""
from bench.kernelbench.l1.conv.conv_transpose_common import prelayout, workload as transposed
from bench.kernelbench.l2.l2_61_77 import layout, volume, wgmma3d
from bench.kernelbench.l2.l2_67_73.workload import EPS, MOMENTUM, KEEP, advance_counter
from bench.kernelbench.l2.common import norms, reductions
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, fold_steps
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

PROBLEMS = (61, 77)
SHAPES = {61: ((32, 32, 32), 3), 77: ((16, 32, 32), 5)}
INPUTS = {61: ('x', 'w', 'gamma', 'beta'), 77: ('x', 'w', 'conv_bias', 'gamma', 'beta', 'rm', 'rv')}
SCALE = 2.0
BATCH, IC, OC, GROUPS = 16, 64, 128, 8
ONE, ZERO = (1, 1, 1), (0, 0, 0)


def geometry(problem, batch=BATCH, ic=IC, oc=OC, spatial=None, kernel=None):
    dims, width = SHAPES[problem]
    taps = (kernel or width,) * 3 if kernel is None or isinstance(kernel, int) else tuple(kernel)
    return transposed.ConvTranspose(batch * oc, oc, ic, tuple(spatial or dims), taps, ONE, ZERO, ZERO)


def relu(root, body, value):
    below = body.op('relu_below', f'arith.cmpf ole, {value}, %initial : f32')
    return body.op('relu', f'arith.select {below}, %initial, {value} : f32')


def tiled_fold(name, source, bindings, groups, block, unroll):
    text, views, meta = source
    return Stage(name, text, buffer_contract(views, groups), bindings,
                 fold_steps(meta, groups, block, unroll=unroll)), meta


def scalar_fold(name, source, bindings, rows, unroll=8):
    text, views, meta = source
    return Stage(name, text, buffer_contract(views, rows), bindings,
                 [('index.narrow_readonly', meta['fold_site'], [32], []),
                  ('loop.unroll_hint', meta['fold_site'], [unroll], []),
                  ('loop.map_output_folds', meta['map_site'], [rows, 32], [])])


def relu_normalize(g, groups, block, unroll, out_block, vector):
    depth, height, width = g.out
    if groups < 1 or g.oc % groups:
        raise ValueError('GroupNorm group count must divide output channels')
    cpg = g.oc // groups
    slices, elements = g.batches * groups, cpg * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('GroupNorm count must be an exact positive FP32 word')
    group = ('scalar', 'groups')
    text, views, k = norms.sample_mean('shift', groups=slices, digits=[(1, 1)], group_stride=elements,
                                      inputs=g.outputs, value_transform=relu)
    shift = Stage('shift', text, buffer_contract(views, slices), ['y', 'k', group],
                  [('loop.map_output_folds', k['map_site'], [slices, 32], [])])
    moments, m = tiled_fold('moments', norms.moments_fold(
        'moments', groups=slices, digits=[(cpg * depth, height * width), (width, 1)],
        group_stride=elements, count=height, pitch=width, inputs=g.outputs,
        mode='raw', shift_view=True, value_transform=relu), ['y', 'k', 's1', 's2', group], slices, block, unroll)
    combine, c = tiled_fold('combine', norms.moments_fold(
        'combine', groups=slices, digits=[(width, 1)], group_stride=m['owners'],
        count=cpg * depth, pitch=width, inputs=m['outputs'], mode='partial'),
        ['s1', 's2', 'c1', 'c2', group], slices, 32, 8)
    statistics = scalar_fold('stats', norms.stats(
        'stats', groups=slices, count=width, elements=elements, epsilon=EPS, inputs=g.outputs,
        partials=c['outputs'], shift_view=True), ['k', 'c1', 'c2', 'mean', 'denom', group], slices)
    buffers = [('y', g.outputs), ('mean', slices), ('denom', slices), ('gamma', g.oc),
               ('beta', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    chain = [('load', 'y'), ('relu',), ('normalize', 'mean', 'denom', 'flat', elements),
             ('mul_channel', 'gamma', g.oc, g.out_plane), ('add_channel', 'beta', g.oc, g.out_plane)]
    result = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    finish = flat_stage('out', views, emitter, body, [n for n, _ in buffers], 'count', g.outputs, out_block, vector)
    scratch = [('k', slices), ('s1', m['outputs']), ('s2', m['outputs']), ('c1', c['outputs']),
               ('c2', c['outputs']), ('mean', slices), ('denom', slices), ('out', g.outputs)]
    return [shift, moments, combine, statistics, finish], scratch, m['owners'], elements


def batch_normalize_mean(g, block, unroll):
    depth, height, width = g.out
    elements = g.batches * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('BatchNorm count must be an exactly representable FP32 word')
    rows, groups = ('scalar', 'covered'), ('scalar', 'groups')
    moments, m = tiled_fold('moments', norms.moments_fold(
        'moments', groups=g.rows, digits=[(depth, height * width), (width, 1)], group_stride=g.out_plane,
        count=height, pitch=width, inputs=g.outputs, mode='raw', shift_view=True),
        ['z', 'row_shift', 's1', 's2', rows], g.rows, block, unroll)
    # The input is arranged by (batch, channel). Each row reuses the shift
    # of its channel, while the spatial fold retains its own first moment.
    combine, c = tiled_fold('depth', norms.moments_fold(
        'depth', groups=g.rows, digits=[(width, 1)], group_stride=depth * width,
        count=depth, pitch=width, inputs=m['outputs'], mode='partial'),
        ['s1', 's2', 'c1', 'c2', rows], g.rows, 32, 8)
    across, a = tiled_fold('batch', norms.moments_fold(
        'batch', groups=g.oc, digits=[(width, 1)], group_stride=width,
        count=g.batches, pitch=g.oc * width, inputs=c['outputs'], mode='partial'),
        ['c1', 'c2', 'd1', 'd2', groups], g.oc, 32, 8)
    statistics = scalar_fold('stats', norms.stats(
        'stats', groups=g.oc, count=width, elements=elements, epsilon=EPS, inputs=g.outputs,
        partials=a['outputs'], shift_stride=g.out_plane, running=(MOMENTUM, KEEP)),
        ['z', 'd1', 'd2', 'rm', 'rv', 'mean', 'denom', 'new_rm', 'new_rv', groups], g.oc)
    finish = scalar_fold('out', reductions.row_fold(
        'channel_mean', rows=g.rows, columns=1, count=width, pitch=1, row_stride=width, divisor=g.out_plane,
        epilogue=[('addf', 'shift'), ('subf', 'mean'), ('divf', 'denom'), ('mulf', 'gamma'), ('addf', 'beta')],
        row_views=('gamma', 'beta', 'mean', 'denom'), channels=g.oc, slice_views=('shift',), slices=g.rows),
        ['c1', 'gamma', 'beta', 'mean', 'denom', 'row_shift', 'out', ('scalar', 'out_rows')], g.rows)
    buffers = [('z', g.outputs), ('row_shift', g.rows)]
    views = G.Views(buffers, ['count'])
    emitter = G.Emitter()
    body = [
        f'%channel = arith.remui %i, {emitter.index(g.oc)} : index',
        f'%first = arith.muli %channel, {emitter.index(g.out_plane)} : index',
        views.load('z', '%first', '%s'), views.store('row_shift', '%i', '%s'),
    ]
    shifts = flat_stage('shift', views, emitter, body, ['z', 'row_shift'], 'covered', g.rows, 128, 0)
    scratch = [('row_shift', g.rows), ('s1', m['outputs']), ('s2', m['outputs']),
               ('c1', c['outputs']), ('c2', c['outputs']), ('d1', a['outputs']), ('d2', a['outputs'])]
    scratch.extend((name, g.oc) for name in ('mean', 'denom', 'new_rm', 'new_rv'))
    scratch.append(('out', g.rows))
    return [shifts, moments, combine, across, statistics, finish], scratch, m['owners'], elements


def spec(problem, batch=BATCH, ic=IC, oc=OC, spatial=None, kernel=None, *, mapping='rowrun', grid=216, slices=None,
         norm_groups=GROUPS, moment_block=128, moment_unroll=7, out_block=256, vector=4, word_fixture=False):
    if mapping not in ('rowrun', wgmma3d.MAPPING) and (problem != 61 or mapping not in ('prelayout', 'volume')):
        raise ValueError('prelayout and direct volume mappings are available for #61')
    if slices is None:
        slices = 2
    g = geometry(problem, batch, ic, oc, spatial, kernel)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, g.oc) for name in INPUTS[problem][2:])
    full = dict(rows=g.rows, count=g.outputs)
    if mapping == 'rowrun':
        packed_slices = 1 if problem == 61 else slices
        stages, convolution, flat = layout.stages(g, packed_slices, grid, out_block, vector,
                                                  None if problem == 61 else SCALE, word_fixture)
    if mapping == 'volume':
        stages, convolution, direct = volume.stages(g, grid, out_block, vector, word_fixture)
    if mapping == wgmma3d.MAPPING:
        if problem == 61:
            stages, convolution, direct = wgmma3d.stages_full(g, grid)
        else:
            stages, convolution, direct = wgmma3d.stages(g, grid, out_block, vector, SCALE)
    if problem == 61:
        if mapping == 'prelayout':
            block = prelayout.PRELAYOUT_BLOCK
            weight = Stage('weight', prelayout.source(g, True), prelayout.contract(g), ['w', 'prelaid'],
                           [('loop.parallelize', [prelayout.ROUNDED_SITE], [-(-g.weights // block), block], [])])
            conv = tf32_stage(g.equivalent_conv(), w='prelaid', weight_producer={'stage': 0}, grid=grid)
            stages, convolution = [weight, conv], [('prelaid', g.weights), ('y', g.outputs)]
        if word_fixture and mapping == 'prelayout':
            stages = [Stage('conv', transposed.source(g, rounded=True), transposed.contract(g),
                            ['x', 'w', 'y', ('scalar', 'rows')])]
            convolution = [('y', g.outputs)]
        tail, scratch, owners, elements = relu_normalize(g, norm_groups, moment_block, moment_unroll, out_block, vector)
        full['groups'] = g.batches * norm_groups

        def consistent(v):
            return v['count'] <= v['groups'] * elements <= v['rows'] * g.out_plane

    else:
        if slices < 2:
            raise ValueError('BatchNorm chain requires split contractions')
        tail, scratch, owners, elements = batch_normalize_mean(g, moment_block, moment_unroll)
        full.update(covered=g.rows, groups=g.oc, out_rows=g.rows)

        def consistent(v):
            if v['rows'] == 0:
                return all(v[n] == 0 for n in ('count', 'covered', 'groups', 'out_rows'))
            return (v['rows'] == v['covered'] == g.rows and v['count'] == g.outputs and
                    v['groups'] == g.oc and v['out_rows'] <= g.rows)

    if mapping == 'rowrun':
        full.update(pixels=g.batches * g.plane, packed_input_count=flat.inputs, packed_weight_count=flat.weights,
                    rows=flat.rows, conv_count=g.outputs)
        if problem == 77:
            full.pop('count')
        consistent_tail = consistent

        def consistent(v):
            output_rows, remainder = divmod(v['conv_count'], g.out_plane)
            tail = dict(v, rows=output_rows)
            if problem == 77:
                tail['count'] = v['conv_count']
            return (remainder == 0 and consistent_tail(tail) and
                    v['pixels'] == full['pixels'] and v['packed_input_count'] == flat.inputs and
                    v['packed_weight_count'] == flat.weights and
                    v['rows'] == -(-output_rows // g.oc) * g.oc * g.out[0])

    if mapping == 'volume':
        full.update(volume.activity(g, direct, g.rows))
        consistent_tail = consistent

        def consistent(v):
            return consistent_tail(v) and all(v[name] == size
                                              for name, size in volume.activity(g, direct, v['rows']).items())

    if mapping == wgmma3d.MAPPING:
        if problem == 61:
            full['pixels'] = g.batches * g.plane
            consistent_wgmma_tail = consistent

            def consistent(v):
                return consistent_wgmma_tail(v) and v['pixels'] == g.batches * g.plane
        else:
            # as the row-run route: the BatchNorm tail reads the combined words by conv_count, so no stage binds count
            full.update(wgmma3d.activity(g, g.rows))
            full.pop('count')
            consistent_wgmma_tail = consistent

            def consistent(v):
                return consistent_wgmma_tail(dict(v, count=v['conv_count'])) and all(
                    v[name] == size for name, size in wgmma3d.activity(g, v['rows']).items())

    allocations.extend(Allocation(name, size) for name, size in (*convolution, *scratch))
    pack_scalars = ('pixels', 'packed_input_count', 'packed_weight_count')
    if mapping == wgmma3d.MAPPING:
        pack_scalars = ('pixels',) if problem == 61 else ('pixels', 'slice_count')
    s = PipelineSpec(allocations, [(name, full[name] if mapping in ('rowrun', wgmma3d.MAPPING) and name in pack_scalars
                                    else 0) for name in full], stages + tail)
    s.geometry, s.problem, s.rows_capacity, s.full, s.mapping = g, problem, g.rows, full, mapping
    s.consistent, s.owners, s.elements, s.norm_groups = consistent, owners, elements, norm_groups
    if mapping == 'rowrun':
        s.flat, s.slices = flat, packed_slices
    if mapping == 'volume':
        s.direct = direct
    if mapping == wgmma3d.MAPPING:
        s.direct, s.slices = direct, wgmma3d.SLICES
    return s


def activities(s):
    g = s.geometry
    zero = {name: 0 for name in s.full}
    rows = min(g.oc + 1, g.rows)
    if s.problem == 61:
        groups = rows * g.out_plane // s.elements
        partial = dict(rows=rows, groups=groups, count=max(0, groups * s.elements - 1))
    else:
        partial = dict(s.full, out_rows=max(1, rows - 1))
    if s.mapping == 'rowrun':
        packed = {name: s.full[name] for name in ('pixels', 'packed_input_count', 'packed_weight_count')}
        zero.update(packed)
        output_rows = partial['rows'] if s.problem == 61 else g.rows
        partial.update(packed, rows=-(-output_rows // g.oc) * g.oc * g.out[0],
                       conv_count=output_rows * g.out_plane)
    if s.mapping == 'volume':
        partial.update(volume.activity(g, s.direct, partial['rows']))
    if s.mapping == wgmma3d.MAPPING:
        fixed = {name: s.full[name] for name in ('pixels', 'slice_count')}
        zero.update(fixed)
        partial.update(wgmma3d.activity(g, partial['rows']))
    return [dict(s.full), partial, zero]


def active_words(s, name, values):
    g = s.geometry
    if name == 'ndhwc':
        return values['pixels'] * g.ic
    if name in ('nd0', 'nd1'):
        return values['slice_count']
    if name in ('krsc0', 'krsc1'):
        return g.oc * g.taps * wgmma3d.CHANNELS
    if name.startswith('packed_x'):
        return values['packed_input_count']
    if name.startswith('packed_w'):
        return values['packed_weight_count']
    if name.startswith('packed_y'):
        return values['rows'] * s.flat.out_plane
    if name in ('prelaid', 'krsc'):
        return g.weights
    if name == 'padded':
        return values['padded_words']
    if name.startswith('y'):
        return values['conv_count'] if s.mapping == 'rowrun' else values['rows'] * g.out_plane
    if name == 'z':
        return values['conv_count'] if s.mapping in ('rowrun', wgmma3d.MAPPING) else values['count']
    if name == 'out':
        return values['count' if s.problem == 61 else 'out_rows']
    if name in ('s1', 's2', 'c1', 'c2', 'row_shift'):
        group = values['groups' if s.problem == 61 else 'covered']
        width = s.owners if name in ('s1', 's2') else g.out[-1] if name in ('c1', 'c2') else 1
        return group * width
    return values['groups'] * (g.out[-1] if name in ('d1', 'd2') else 1)
