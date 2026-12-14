"""Existing registered pipelines for L2 #17 and #52."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as conv
from bench.kernelbench.l2.common import norms
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.gemm import stages as G


EPS = 1e-5
MOMENTUM = 0.1
KEEP = 0.9
SOFTPLUS_THRESHOLD = 20.0


def tiles(count, width):
    return (count + width - 1) // width


def geometry(problem, batch=None, spatial=(128, 128), ic=64, oc=128):
    if problem not in (17, 52):
        raise ValueError(problem)
    batches = (128 if problem == 17 else 64) if batch is None else batch
    return conv.Conv(batches * oc, oc, ic, spatial, (3, 3))


def conv_prefix(g, grid, transpose_tile, word_fixture):
    flat = nhwc.flattened(g)
    transpose_steps = [(nhwc.TRANSPOSE_PASS, [],
                        [transpose_tile, min(65535, tiles(nhwc.transpose_rows(g), transpose_tile))], [])]
    weight_steps = [('loop.parallelize', [nhwc.weight_site(False)], [tiles(g.weights, 256), 256], [])]
    if word_fixture:
        transpose_steps = []
        weight_steps = [('loop.parallelize', [nhwc.weight_site(False)], [1, 1], [])]
    return [
        Stage('transpose', nhwc.transpose_source(g), nhwc.transpose_contract(g),
              ['x', 'nhwc', ('scalar', 'pixels')], transpose_steps),
        Stage('weight', nhwc.weight_source(g), nhwc.copy_contract(g.weights), ['w', 'krsc'], weight_steps),
        Stage('conv', conv.source(flat), conv.contract(flat) if word_fixture else conv.premised_contract(flat),
              ['nhwc', 'krsc', 'y', ('scalar', 'rows')], [] if word_fixture else [(conv.PASS, [], [grid], [])],
              marker=None if word_fixture else b'%ktr_', policy='exact' if word_fixture else conv.POLICY,
              producers=None if word_fixture else [{'stage': 0}, {'stage': 1}, None, None]),
    ]


def flat_stage(name, views, emitter, body, bindings, count_name, words, block, vector):
    root = emitter.root()
    loop = '      scf.for %i = %zero to %count step %one {\n' + G.indent(body, 8) + '      }\n'
    steps = [('loop.parallelize', [len(root)], [min(65535, tiles(words, block)), block], [])]
    if vector:
        steps.append(('loop.vectorize', [len(root) + 7], [vector], []))
    buffers = [(size, index == len(views.buffers) - 1) for index, (_, size) in enumerate(views.buffers)]
    return Stage(name, G.function(name, views, root, loop), buffer_contract(buffers, words),
                 bindings + [('scalar', count_name)], steps)


def activation(g, block, vector, words='software'):
    """words='hardware': tanh(softplus v) * v as #47's rational mish with the declared hardware words (the softplus
    threshold 20 is its guard)."""
    views = G.Views([('y', g.outputs), ('conv_bias', g.oc), ('activated', g.outputs)], ['count'])
    emitter, body = G.Emitter(), []
    v = G.emit_chain(emitter, views, [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane)],
                     '%i', g.out_plane, body)
    result = emit_mish(emitter, v, body, words)
    body.append(views.store('activated', '%i', result))
    return flat_stage('activation', views, emitter, body, ['y', 'conv_bias', 'activated'], 'activated_count',
                      g.outputs, block, vector)


def emit_mish(emitter, v, body, words):
    """Emit the registered thresholded Mish expression on an already biased word."""
    if words == 'hardware':
        from bench.kernelbench.l2.l2_activation_conv.workload import hardware_mish
        return hardware_mish(emitter, v, body, 1)
    if words != 'software':
        raise ValueError(words)
    high, bounded, exp, soft, selected = (emitter.fresh(name) for name in ('high', 'bounded', 'exp', 'soft', 'select'))
    threshold = emitter.f32(SOFTPLUS_THRESHOLD)
    body.extend([
        f'{high} = arith.cmpf ogt, {v}, {threshold} : f32',
        f'{bounded} = arith.select {high}, {threshold}, {v} : f32',
        f'{exp} = math.exp {bounded} {G.EXP} : f32',
        f'{soft} = math.log1p {exp} {G.LOG1P} : f32',
        f'{selected} = arith.select {high}, {v}, {soft} : f32',
    ])
    th = G.emit_tanh(emitter, selected, body)
    result = emitter.fresh('activated')
    body.append(f'{result} = arith.mulf {v}, {th} : f32')
    return result


def output(g, problem, block, vector):
    groups = g.rows if problem == 17 else g.oc
    source = 'y' if problem == 17 else 'activated'
    buffers = [(source, g.outputs), ('mean', groups), ('denom', groups)]
    if problem == 52:
        buffers.extend([('gamma', g.oc), ('beta', g.oc)])
    buffers.append(('out', g.outputs))
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    row = emitter.fresh('row')
    body.append(f'{row} = arith.divui %i, {emitter.index(g.out_plane)} : index')
    group = row
    if problem == 52:
        group = emitter.fresh('channel')
        body.append(f'{group} = arith.remui {row}, {emitter.index(g.oc)} : index')
    body.extend([views.load(source, '%i', '%v'), views.load('mean', group, '%m'),
                 views.load('denom', group, '%s'), '%d = arith.subf %v, %m : f32',
                 '%nv = arith.divf %d, %s : f32'])
    if problem == 17:
        body.append(f'%result = arith.divf %nv, {emitter.f32(2.0)} : f32')
    else:
        body.extend([views.load('gamma', group, '%g'), views.load('beta', group, '%b'),
                     '%scaled = arith.mulf %nv, %g : f32', '%result = arith.addf %scaled, %b : f32'])
    body.append(views.store('out', '%i', '%result'))
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def fold_steps(info, groups, block, *, unroll=0, narrow=True):
    steps = []
    if narrow:
        steps.append(('index.narrow_readonly', info['fold_site'], [32], []))
    if unroll:
        steps.append(('loop.unroll_hint', info['fold_site'], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', info['map_site'],
                  [groups, block, tiles(info['owners'], block)], ['static_launch']))
    return steps


def spec(problem=17, batch=None, spatial=(128, 128), ic=64, oc=128, *, grid=216, transpose_tile=128,
         block=256, moment_block=128, moment_unroll=7, stats_block=32, stats_unroll=7,
         vector=4, word_fixture=False, wgmma=0, words='software', moments_order='column', moment_groups=1,
         combine_unroll=None, running_in_place=False):
    """wgmma: a nonzero grid swaps the mma.sync NHWC prefix for the h100@v0 wgmma prefix at that grid
    (kernelbench_l2_common/wgmma_conv.py: the rounded transpose, the rounded KRSC gather, the wgmma conv).
    moments_order: 'column' (default, the registered order) or 'fragment' (#17 only, #988: the anchor stage, the
    half-tile fragment moments and stats over the fragment slots; kernelbench_l2_conv_norm/fragments.py), or 'fused'
    (#17 only: the conv and the fragment moments as one stage writing the fused view `ym`, fragments.fused_source;
    exact on the word fixture, else requested on the wgmma conv).
    running_in_place: publish #52's training update directly into the caller's initialized state views."""
    if wgmma and word_fixture:
        raise ValueError('the wgmma prefix has no word fixture')
    if moments_order not in ('column', 'fragment', 'fused'):
        raise ValueError(moments_order)
    if moments_order != 'column' and problem != 17:
        raise ValueError('the fragment moments order is built for #17 only')
    if moment_groups != 1 and (problem != 17 or moments_order != 'column' or moment_groups not in (2, 4)):
        raise ValueError('grouped column moments take two or four independent InstanceNorm rows')
    if combine_unroll is not None and (problem != 52 or type(combine_unroll) is not int or not 2 <= combine_unroll <= 64):
        raise ValueError('the training BatchNorm combine requires an unroll hint from 2 to 64')
    if running_in_place and problem != 52:
        raise ValueError('in-place running statistics are only available for #52 training')
    g = geometry(problem, batch, spatial, ic, oc)
    height, width = g.out
    plane = g.out_plane
    instance = problem == 17
    elements = plane if instance else g.batches * plane
    if not 1 < elements <= 2**24:
        raise ValueError('training normalization needs at least two samples and an exact FP32 count')
    groups = g.rows if instance else g.oc
    group_scalar = 'rows' if instance else 'groups'
    group_binding = ('scalar', group_scalar)
    data = 'y' if instance else 'activated'
    digits = [(width, 1)] if instance else [(g.batches, g.oc * plane), (width, 1)]
    stages = conv_prefix(g, grid, transpose_tile, word_fixture)
    if wgmma:
        from bench.kernelbench.l2.common import wgmma_conv as W
        stages = W.prefix(g, wgmma, transpose_tile)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    if not instance:
        allocations.extend(Allocation(name, g.oc) for name in ('conv_bias', 'gamma', 'beta', 'rm', 'rv'))
    allocations.extend([Allocation('nhwc', g.inputs), Allocation('krsc', g.weights), Allocation('y', g.outputs)])
    if not instance:
        allocations.append(Allocation('activated', g.outputs))
        stages.append(activation(g, block, vector, words))
    fragment = moments_order != 'column'
    if moments_order == 'fused':
        from bench.kernelbench.l2.common import wgmma_moments_fold as MF
        from bench.kernelbench.l2.l2_conv_norm import fragments
        slots = MF.slots_for(plane, g.batches)
        ybase, total = fragments.fused_layout(g, slots)
        stages = stages[:2] + [fragments.anchor_stage(g, stats_block),
                               fragments.fused_stage(g, slots, word_fixture=word_fixture, grid=wgmma or 132)]
        allocations = [a for a in allocations if a.name != 'y'] + [Allocation('anchor', g.rows), Allocation('ym', total)]
        source, views, stat = fragments.combined_stats_source('stats', groups=groups, slots=slots, elements=elements,
                                                              epsilon=EPS, ybase=ybase, total=total)
        allocations.extend([Allocation('mean', groups), Allocation('denom', groups)])
        steps = [('index.narrow_readonly', stat['fold_site'], [32], [])]
        if stats_unroll:
            steps.append(('loop.unroll_hint', stat['fold_site'], [stats_unroll], []))
        steps.append(('loop.map_output_folds', stat['map_site'], [groups, stats_block], []))
        stages.append(Stage('stats', source, buffer_contract(views, groups),
                            ['anchor', 'ym', 'mean', 'denom', group_binding], steps))
        raw = {'owners': slots}
    elif fragment:
        from bench.kernelbench.l2.common import wgmma_moments_fold as MF
        from bench.kernelbench.l2.l2_conv_norm import fragments
        slots = MF.slots_for(plane, g.batches)
        stages.insert(3, fragments.anchor_stage(g, stats_block))
        allocations.append(Allocation('anchor', g.rows))
        stage, raw = fragments.moments_stage(g, slots, moment_block)
        stages.append(stage)
        allocations.extend([Allocation('s1', raw['outputs']), Allocation('s2', raw['outputs'])])
        source, views, stat = norms.stats('stats', groups=groups, count=slots, elements=elements, epsilon=EPS,
                                         inputs=g.outputs, partials=raw['outputs'], shift_view=True)
        allocations.extend([Allocation('mean', groups), Allocation('denom', groups)])
        steps = [('index.narrow_readonly', stat['fold_site'], [32], [])]
        if stats_unroll:
            steps.append(('loop.unroll_hint', stat['fold_site'], [stats_unroll], []))
        steps.append(('loop.map_output_folds', stat['map_site'], [groups, stats_block], []))
        stages.append(Stage('stats', source, buffer_contract(views, groups),
                            ['anchor', 's1', 's2', 'mean', 'denom', group_binding], steps))
    else:
        source, views, raw = norms.moments_fold('moments', groups=groups, digits=digits, group_stride=plane,
                                              count=height, pitch=width, inputs=g.outputs, mode='raw', shift_stride=plane)
        moment_steps = fold_steps(raw, groups, moment_block, unroll=moment_unroll)
        if moment_groups != 1:
            moment_steps[-1] = ('loop.map_output_folds_lanes', raw['map_site'],
                                [tiles(groups, moment_groups), 1, moment_groups, width], [])
        stages.append(Stage('moments', source, buffer_contract(views, groups), [data, 's1', 's2', group_binding],
                            moment_steps))
        allocations.extend([Allocation('s1', raw['outputs']), Allocation('s2', raw['outputs'])])
        partial_names, partial_size = ['s1', 's2'], raw['outputs']
        if not instance:
            source, views, combined = norms.moments_fold(
                'combine', groups=groups, digits=[(width, 1)], group_stride=raw['owners'], count=g.batches,
                pitch=width, inputs=raw['outputs'], mode='partial')
            partial_names, partial_size = ['c1', 'c2'], combined['outputs']
            stages.append(Stage('combine', source, buffer_contract(views, groups), ['s1', 's2', *partial_names, group_binding],
                                fold_steps(combined, groups, moment_block,
                                           unroll=moment_unroll if combine_unroll is None else combine_unroll)))
            allocations.extend(Allocation(name, partial_size) for name in partial_names)
        running = None if instance else (MOMENTUM, KEEP)
        source, views, stat = norms.stats('stats', groups=groups, count=width, elements=elements, epsilon=EPS,
                                         inputs=g.outputs, partials=partial_size, shift_stride=plane, running=running,
                                         running_in_place=running_in_place)
        bindings = [data, *partial_names]
        if running:
            bindings.extend(['rm', 'rv'])
        bindings.extend(['mean', 'denom'])
        allocations.extend([Allocation('mean', groups), Allocation('denom', groups)])
        if running and not running_in_place:
            bindings.extend(['new_rm', 'new_rv'])
            allocations.extend([Allocation('new_rm', groups), Allocation('new_rv', groups)])
        steps = [('index.narrow_readonly', stat['fold_site'], [32], [])]
        if stats_unroll:
            steps.append(('loop.unroll_hint', stat['fold_site'], [stats_unroll], []))
        steps.append(('loop.map_output_folds', stat['map_site'], [groups, stats_block], []))
        contract = buffer_contract(views, groups)
        if running_in_place:
            for name in ('rm', 'rv'):
                position = bindings.index(name)
                contract['buffers'][position].update(readable=True, initialized=[
                    {'start': ['view_offset', position], 'length': ['constant', 4 * groups]}])
        stages.append(Stage('stats', source, contract, bindings + [group_binding], steps))
    if moments_order == 'fused':
        stages.append(fragments.combined_output_stage(g, block, vector, total))
    else:
        stages.append(output(g, problem, block, vector))
    allocations.append(Allocation('out', g.outputs))

    scalars = ['rows', 'pixels', 'count']
    full = {'rows': g.rows, 'pixels': g.batches * g.plane, 'count': g.outputs}
    if not instance:
        scalars += ['groups', 'activated_count']
        full.update(groups=g.oc, activated_count=g.outputs)
    pipeline = PipelineSpec(allocations, [(name, 0) for name in scalars], stages)
    pipeline.geometry = g
    pipeline.flat_geometry = nhwc.flattened(g)
    pipeline.problem = problem
    pipeline.wgmma = wgmma
    pipeline.words = words
    pipeline.rows_capacity = g.rows
    pipeline.full = full
    pipeline.group_scalar = group_scalar
    pipeline.owners = raw['owners']
    pipeline.path_additions = height + width + (0 if instance else g.batches)
    pipeline.moments_order = moments_order
    if fragment:
        pipeline.path_additions = MF.path_additions(slots)

    def consistent(values):
        rows, pixels, count = (values[name] for name in ('rows', 'pixels', 'count'))
        if instance:
            return count == rows * plane and pixels % g.plane == 0 and pixels // g.plane >= tiles(rows, g.oc)
        if rows == 0:
            return all(value == 0 for value in values.values())
        return (rows == g.rows and pixels == full['pixels'] and values['groups'] == g.oc and
                values['activated_count'] == g.outputs and 0 <= count <= g.outputs)

    pipeline.consistent = consistent
    return pipeline


def activities(s):
    g = s.geometry
    rows = min(g.rows, g.oc + 1)
    partial = dict(s.full, count=rows * g.out_plane)
    if s.problem == 17:
        partial.update(rows=rows, pixels=min(g.batches, 2) * g.plane)
    return [dict(s.full), partial, {name: 0 for name in s.full}]
