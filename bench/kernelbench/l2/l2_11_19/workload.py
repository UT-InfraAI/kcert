"""Checked transposed-convolution and normalization sources for Level 2 #11 and #19."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.kernelbench.l1.conv.conv_transpose_common import prelayout, workload as transposed
from bench.kernelbench.l2.l2_67_73.workload import EPS, MOMENTUM, KEEP, advance_counter
from bench.kernelbench.l2.common import norms
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, fold_steps, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage

PROBLEMS = (11, 19)
SHAPES = {11: (512, 64, 128, (32, 32), (5, 5), (1, 1)),
          19: (128, 64, 64, (256, 256), (3, 3), (0, 0))}
INPUTS = {11: ('x', 'w', 'conv_bias', 'bn_gamma', 'bn_beta', 'rm', 'rv', 'gamma', 'beta'),
          19: ('x', 'w', 'conv_bias', 'gamma', 'beta')}


def geometry(problem, batch=None, ic=None, oc=None, spatial=None, kernel=None, padding=None):
    b, i, c, hw, k, p = SHAPES[problem]
    c = c if oc is None else oc
    return transposed.ConvTranspose((b if batch is None else batch) * c, c, i if ic is None else ic,
                                     tuple(spatial or hw), tuple(kernel or k), (1, 1), tuple(padding or p), (0, 0))


# The registered request of the row-run convolution: packed slots (#534) or the rectangle tiles of contraction.tf32_mma.
TILE_PASSES = {'packed': 'contraction.tf32_row_packed', 'rectangle': standard.PASS}


def contraction(g, mapping, grid, word_fixture, tiles_request='packed'):
    direct = g.equivalent_conv()
    if mapping == 'rowrun':
        flat = nhwc.flattened(direct)
        tile = min(nhwc.TRANSPOSE_TILE, g.plane)
        transpose = Stage('transpose', nhwc.transpose_source(direct), nhwc.transpose_contract(direct),
                          ['x', 'nhwc', ('scalar', 'pixels')],
                          [] if word_fixture else [(nhwc.TRANSPOSE_PASS, [],
                                                    [tile, min(65535, tiles(nhwc.transpose_rows(direct), tile))], [])])
        weight = Stage('weight', nhwc.weight_source(direct, flipped=True), nhwc.copy_contract(g.weights),
                       ['w', 'packed_w'], [('loop.parallelize', [nhwc.weight_site(True)], [tiles(g.weights, 256), 256], [])])
        conv = Stage('conv', standard.source(flat), standard.contract(flat) if word_fixture else standard.premised_contract(flat),
                     ['nhwc', 'packed_w', 'y', ('scalar', 'rows')],
                     [] if word_fixture else [(TILE_PASSES[tiles_request], [], [grid], [])],
                     marker=None if word_fixture else b'%ktr_g0' if tiles_request == 'packed' else b'%ktr_tb', policy='exact' if word_fixture else standard.POLICY,
                     producers=None if word_fixture else [{'stage': 0}, {'stage': 1}, None, None])
        return [transpose, weight, conv], [('nhwc', g.inputs), ('packed_w', g.weights), ('y', g.outputs)], flat
    block = prelayout.PRELAYOUT_BLOCK
    weight = Stage('weight', prelayout.source(g, True), prelayout.contract(g), ['w', 'packed_w'],
                   [('loop.parallelize', [prelayout.ROUNDED_SITE], [tiles(g.weights, block), block], [])])
    conv = tf32_stage(direct, w='packed_w', weight_producer={'stage': 0}, grid=grid)
    if word_fixture:
        conv.steps, conv.marker, conv.policy, conv.producers = [], None, 'exact', None
    return [weight, conv], [('packed_w', g.weights), ('y', g.outputs)], direct


def moment(name, fold, bindings, groups, block, unroll):
    source, views, meta = fold
    return Stage(name, source, buffer_contract(views, groups), bindings,
                 fold_steps(meta, groups, block, unroll=unroll)), meta


def stats(name, fold, bindings, groups, unroll=8):
    source, views, meta = fold
    return Stage(name, source, buffer_contract(views, groups), bindings,
                 [('index.narrow_readonly', meta['fold_site'], [32], []),
                  ('loop.unroll_hint', meta['fold_site'], [unroll], []),
                  ('loop.map_output_folds', meta['map_site'], [groups, 32], [])])


def batch_stats(g, block, unroll):
    h, w = g.out
    elements = g.batches * g.out_plane
    if not 1 < elements <= 2**24:
        raise ValueError('training BatchNorm needs an exactly representable count greater than one')
    bias = (g.oc, g.oc, 1, None)
    active = ('scalar', 'bn_groups')
    moments, m = moment('bn_moments', norms.moments_fold(
        'bn_moments', groups=g.oc, digits=[(g.batches, g.oc * g.out_plane), (w, 1)],
        group_stride=g.out_plane, count=h, pitch=w, inputs=g.outputs, mode='raw', shift_stride=g.out_plane, bias=bias),
        ['y', 'conv_bias', 'bn_s1', 'bn_s2', active], g.oc, block, unroll)
    combine, c = moment('bn_combine', norms.moments_fold(
        'bn_combine', groups=g.oc, digits=[(w, 1)], group_stride=m['owners'], count=g.batches,
        pitch=w, inputs=m['outputs'], mode='partial'),
        ['bn_s1', 'bn_s2', 'bn_c1', 'bn_c2', active], g.oc, 32, 8)
    statistics = stats('bn_stats', norms.stats(
        'bn_stats', groups=g.oc, count=w, elements=elements, epsilon=EPS, inputs=g.outputs,
        partials=c['outputs'], shift_stride=g.out_plane, bias=bias, running=(MOMENTUM, KEEP)),
        ['y', 'conv_bias', 'bn_c1', 'bn_c2', 'rm', 'rv', 'bn_mean', 'bn_denom', 'new_rm', 'new_rv', active], g.oc)
    scratch = [(n, m['outputs']) for n in ('bn_s1', 'bn_s2')] + [(n, c['outputs']) for n in ('bn_c1', 'bn_c2')]
    scratch.extend((n, g.oc) for n in ('bn_mean', 'bn_denom', 'new_rm', 'new_rv'))
    return [moments, combine, statistics], scratch


def pool(g, shape, block, vector):
    h, w = shape
    width, plane, words = g.out[1], h * w, g.rows * h * w
    buffers = [('y', g.outputs), ('conv_bias', g.oc), ('bn_mean', g.oc), ('bn_denom', g.oc),
               ('bn_gamma', g.oc), ('bn_beta', g.oc), ('z', words)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%row = arith.divui %i, {k(plane)} : index',
        f'%pos = arith.remui %i, {k(plane)} : index',
        f'%channel = arith.remui %row, {k(g.oc)} : index',
        f'%ph = arith.divui %pos, {k(w)} : index',
        f'%pw = arith.remui %pos, {k(w)} : index',
        f'%base = arith.muli %row, {k(g.out_plane)} : index',
        f'%dh = arith.muli %ph, {k(2 * width)} : index',
        f'%dw = arith.muli %pw, {k(2)} : index',
        '%head = arith.addi %base, %dh : index',
        '%address = arith.addi %head, %dw : index',
        views.load('bn_gamma', '%channel', '%weight'),
        f'%reverse = arith.cmpf ogt, {e.f32(0.0)}, %weight : f32',
        views.load('y', '%address', '%best0'),
    ]
    for i, offset in enumerate((1, width, width + 1), 1):
        body.extend([
            f'%addr{i} = arith.addi %address, {k(offset)} : index',
            views.load('y', f'%addr{i}', f'%word{i}'),
            f'%lt{i} = arith.cmpf ogt, %best{i - 1}, %word{i} : f32',
            f'%gt{i} = arith.cmpf ogt, %word{i}, %best{i - 1} : f32',
            f'%ordered{i} = arith.select %reverse, %lt{i}, %gt{i} : i1',
            f'%nan{i} = arith.cmpf uno, %word{i}, %word{i} : f32',
            f'%take{i} = arith.ori %ordered{i}, %nan{i} : i1',
            f'%best{i} = arith.select %take{i}, %word{i}, %best{i - 1} : f32',
        ])
    body.extend([
        views.load('conv_bias', '%channel', '%bias'), views.load('bn_mean', '%channel', '%mean'),
        views.load('bn_denom', '%channel', '%denom'), views.load('bn_beta', '%channel', '%offset'),
        '%biased = arith.addf %best3, %bias : f32',
        '%centered = arith.subf %biased, %mean : f32',
        '%normalized = arith.divf %centered, %denom : f32',
        '%weighted = arith.mulf %normalized, %weight : f32',
        '%affine = arith.addf %weighted, %offset : f32',
    ])
    result = G.emit_tanh(e, '%affine', body)
    body.append(views.store('z', '%i', result))
    return flat_stage('pool', views, e, body, [name for name, _ in buffers], 'activated_count', words, block, vector)


def gelu(g, block, vector):
    buffers = [('y', g.outputs), ('conv_bias', g.oc), ('z', g.outputs)]
    views = G.Views(buffers, ['count'])
    e, body = G.Emitter(), []
    chain = [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane), ('gelu',)]
    result = G.emit_chain(e, views, chain, '%i', g.out_plane, body)
    body.append(views.store('z', '%i', result))
    return flat_stage('gelu', views, e, body, [name for name, _ in buffers], 'activated_count', g.outputs, block, vector)


def gelu_transform(root, fold, value):
    emitter, body = G.Emitter(), []
    result = G.emit_gelu(emitter, value, body)
    for constant in emitter.root()[2:]:
        root.raw(constant)
    for operation in body:
        fold.raw(operation)
    return result


def group_stats(g, shape, groups, block, unroll, out_block, vector, fused):
    h, w = shape
    plane, words = h * w, g.rows * h * w
    if groups < 1 or g.oc % groups:
        raise ValueError('normalization groups must divide the output channels')
    cpg = g.oc // groups
    count, elements = g.batches * groups, cpg * plane
    if not 1 < elements <= 2**24:
        raise ValueError('GroupNorm needs an exactly representable count greater than one')
    active = ('scalar', 'gn_groups')
    stages, scratch = [], []
    transform, moment_inputs, stat_input = {}, ['z'], 'z'
    buffers = [('z', words)]
    chain = [('load', 'z')]
    if fused:
        transform = dict(bias=(g.oc, groups, cpg, 0), value_transform=gelu_transform)
        source, views, anchor = norms.sample_mean('gn_shift', groups=count, digits=[(1, 1)], group_stride=elements,
                                                  inputs=words, **transform)
        stages.append(Stage('gn_shift', source, buffer_contract(views, count), ['y', 'conv_bias', 'gn_shift', active],
                            [('loop.map_output_folds', anchor['map_site'], [count, 32], [])]))
        scratch.append(('gn_shift', count))
        moment_inputs, stat_input = ['y', 'conv_bias', 'gn_shift'], 'gn_shift'
        buffers = [('y', words), ('conv_bias', g.oc)]
        chain = [('load', 'y'), ('add_channel', 'conv_bias', g.oc, plane), ('gelu',)]
    moments, m = moment('gn_moments', norms.moments_fold(
        'gn_moments', groups=count, digits=[(cpg, plane), (w, 1)], group_stride=elements,
        count=h, pitch=w, inputs=words, mode='raw', shift_stride=elements, shift_view=fused, **transform),
        [*moment_inputs, 'gn_s1', 'gn_s2', active], count, block, unroll)
    combine, c = moment('gn_combine', norms.moments_fold(
        'gn_combine', groups=count, digits=[(w, 1)], group_stride=m['owners'], count=cpg, pitch=w,
        inputs=m['outputs'], mode='partial'), ['gn_s1', 'gn_s2', 'gn_c1', 'gn_c2', active], count, 32, 8)
    statistics = stats('gn_stats', norms.stats(
        'gn_stats', groups=count, count=w, elements=elements, epsilon=EPS, inputs=words,
        partials=c['outputs'], shift_stride=elements, shift_view=fused),
        [stat_input, 'gn_c1', 'gn_c2', 'gn_mean', 'gn_denom', active], count)
    buffers.extend([('gn_mean', count), ('gn_denom', count), ('gamma', g.oc), ('beta', g.oc), ('out', words)])
    views = G.Views(buffers, ['count'])
    e, body = G.Emitter(), []
    chain.extend([('normalize', 'gn_mean', 'gn_denom', 'flat', elements),
                  ('mul_channel', 'gamma', g.oc, plane), ('add_channel', 'beta', g.oc, plane)])
    result = G.emit_chain(e, views, chain, '%i', plane, body)
    body.append(views.store('out', '%i', result))
    finish = flat_stage('out', views, e, body, [name for name, _ in buffers], 'count', words, out_block, vector)
    scratch.extend((n, m['outputs']) for n in ('gn_s1', 'gn_s2'))
    scratch.extend((n, c['outputs']) for n in ('gn_c1', 'gn_c2'))
    scratch.extend([('gn_mean', count), ('gn_denom', count), ('out', words)])
    return [*stages, moments, combine, statistics, finish], scratch, count, elements, m['owners']


def spec(problem, batch=None, ic=None, oc=None, spatial=None, kernel=None, padding=None, *, mapping=None,
         grid=216, norm_groups=8, moment_block=128, moment_unroll=7, out_block=256, vector=4, word_fixture=False,
         fused=None, tiles='packed'):
    if mapping is None:
        mapping = 'rowrun' if problem == 11 else 'prelayout'
    if mapping not in ('prelayout', 'rowrun'):
        raise ValueError('unknown convolution mapping')
    if fused is None:
        fused = problem == 19
    if fused and problem != 19:
        raise ValueError('only #19 supports recomputing GELU')
    g = geometry(problem, batch, ic, oc, spatial, kernel, padding)
    if tiles not in TILE_PASSES:
        raise ValueError('unknown row-run tiles')
    stages, scratch, direct = contraction(g, mapping, grid, word_fixture, tiles)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(n, g.oc) for n in INPUTS[problem][2:])
    if problem == 11:
        shape = tuple(side // 2 for side in g.out)
        stats_stages, stats_buffers = batch_stats(g, moment_block, moment_unroll)
        stages.extend([*stats_stages, pool(g, shape, out_block, vector)])
        scratch.extend(stats_buffers)
    else:
        shape = g.out
        if not fused:
            stages.append(gelu(g, out_block, vector))
    plane = shape[0] * shape[1]
    if not fused:
        scratch.append(('z', g.rows * plane))
    tail, buffers, groups, elements, owners = group_stats(
        g, shape, norm_groups, moment_block, moment_unroll, out_block, vector, fused)
    scratch.extend(buffers)
    allocations.extend(Allocation(name, words) for name, words in scratch)
    full = dict(rows=g.rows, gn_groups=groups)
    if not fused:
        full['activated_count'] = g.rows * plane
    full['count'] = g.rows * plane
    if problem == 11:
        full['bn_groups'] = g.oc
    if mapping == 'rowrun':
        full['pixels'] = g.batches * g.plane
    s = PipelineSpec(allocations, [(n, 0) for n in full], [*stages, *tail])
    s.problem, s.geometry, s.direct, s.mapping, s.fused = problem, g, direct, mapping, fused
    s.tiles = tiles if mapping == 'rowrun' else None
    s.full, s.rows_capacity, s.shape, s.plane = full, g.rows, shape, plane
    s.norm_groups, s.groups, s.elements, s.owners = norm_groups, groups, elements, owners

    def consistent(values):
        rows, count = values['rows'], values['count']
        activated = values.get('activated_count', rows * plane)
        gn = values['gn_groups']
        if mapping == 'rowrun' and values['pixels'] != -(-rows // g.oc) * g.plane:
            return False
        if problem == 11:
            if rows == 0:
                return all(value == 0 for value in values.values())
            if rows != g.rows or values['bn_groups'] != g.oc:
                return False
        return count <= gn * elements <= activated == rows * plane

    s.consistent = consistent
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    if s.problem == 11:
        partial = dict(s.full, count=min(s.full['count'], rows * s.plane) - 1)
    else:
        active = rows * s.plane
        groups = active // s.elements
        partial = dict(rows=rows, gn_groups=groups, count=max(0, groups * s.elements - 1))
        if not s.fused:
            partial['activated_count'] = active
        if s.mapping == 'rowrun':
            partial['pixels'] = -(-rows // g.oc) * g.plane
    return [dict(s.full), partial, {n: 0 for n in s.full}]


def active_words(s, name, values):
    g = s.geometry
    if name == 'packed_w':
        return g.weights
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name == 'y':
        return values['rows'] * g.out_plane
    if name == 'z':
        return values['activated_count']
    if name == 'out':
        return values['count']
    if name.startswith('bn_') or name in ('new_rm', 'new_rv'):
        widths = dict(bn_s1=g.batches * g.out[1], bn_s2=g.batches * g.out[1], bn_c1=g.out[1], bn_c2=g.out[1])
        return values['bn_groups'] * widths.get(name, 1)
    widths = dict(gn_s1=s.owners, gn_s2=s.owners, gn_c1=s.shape[1], gn_c2=s.shape[1])
    return values['gn_groups'] * widths.get(name, 1)
