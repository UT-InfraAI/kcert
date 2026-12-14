"""Registered split GEMM, activation, shifted GroupNorm and epilogue stages."""
from dataclasses import dataclass

from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.gemm import problems as P, stages as G
from bench.kernelbench.l2.gemm.chain import gemm_stage


EPS = 1e-5
SHAPES = {88: (1024, 8192, 8192, 32), 94: (1024, 8192, 8192, 32), 37: (32768, 4096, 1024, 64)}
PRE = {88: (), 94: (('add_col', 'extra'), ('hardtanh', -1.0, 1.0), ('mish',)),
       37: (('swish',), ('add_col', 'extra'))}
POST = {88: (('swish',), ('mul_col', 'extra'), ('swish',)), 94: (), 37: ()}


@dataclass(frozen=True)
class Geometry:
    batches: int
    n: int
    k: int
    group: int

    @property
    def groups(self):
        return self.n // self.group

    @property
    def outputs(self):
        return self.batches * self.n


def group_stats(g, block, grid, unroll, narrow, *, inputs=None, chain=None, lanes=None, columns=None):
    """One ordered pair of moment folds per contiguous group, shifted by its first word."""
    groups = g.batches * g.groups
    emitter = G.Emitter()
    inputs = [('z', g.outputs)] if inputs is None else list(inputs)
    views = G.Views([*inputs, ('mean', groups), ('denom', groups)], ['rows'])
    channels = emitter.index(g.n)
    per_row = emitter.index(g.groups)
    width = emitter.index(g.group)
    divisor = emitter.f32(float(g.group))
    eps = emitter.f32(EPS)
    zero_f = emitter.f32(0.0)
    row = [f'%base = arith.muli %r, {channels} : index', f'%output_base = arith.muli %r, {per_row} : index']
    owner = [f'%offset = arith.muli %g, {width} : index', '%first = arith.addi %base, %offset : index']
    values = []
    if chain is None:
        shift, value = '%shift', '%v'
        owner.append(views.load('z', '%first', shift))
        values.append(views.load('z', '%index', value))
    else:
        shift = G.emit_chain(emitter, views, chain, '%first', columns or g.group, owner)
        value = G.emit_chain(emitter, views, chain, '%index', columns or g.group, values)
    fold = [f'%t1, %t2 = scf.for %lane = %zero to {width} step %one '
            f'iter_args(%a = {zero_f}, %b = {zero_f}) -> (f32, f32) {{',
            '  %index = arith.addi %first, %lane : index', *('  ' + op for op in values),
            f'  %d = arith.subf {value}, {shift} : f32', '  %q = arith.mulf %d, %d : f32',
            '  %next1 = arith.addf %a, %d : f32', '  %next2 = arith.addf %b, %q : f32',
            '  scf.yield %next1, %next2 : f32, f32', '}']
    tail = [f'%moment1 = arith.divf %t1, {divisor} : f32', f'%second = arith.divf %t2, {divisor} : f32',
            '%square = arith.mulf %moment1, %moment1 : f32', '%raw = arith.subf %second, %square : f32',
            f'%low = arith.cmpf ole, %raw, {zero_f} : f32',
            f'%var = arith.select %low, {zero_f}, %raw : f32', f'%shifted = arith.addf %var, {eps} : f32',
            '%std = math.sqrt %shifted : f32', f'%average = arith.addf {shift}, %moment1 : f32',
            '%out_index = arith.addi %output_base, %g : index', views.store('mean', '%out_index', '%average'),
            views.store('denom', '%out_index', '%std')]
    body = ('      scf.for %r = %zero to %rows step %one {\n' + G.indent(row, 8)
            + f'        scf.for %g = %zero to {per_row} step %one {{\n'
            + G.indent(owner + fold + tail, 10) + '        }\n      }\n')
    root = emitter.root()
    site = [len(root), len(row), len(owner)]
    plan = []
    if narrow:
        plan.append(('index.narrow_readonly', site, [32], []))
    if unroll:
        plan.append(('loop.unroll_hint', site, [unroll], []))
    if lanes:
        plan.append(('loop.map_output_folds_lanes', [len(root)], list(lanes), []))
    else:
        plan.append(('loop.map_output_folds', [len(root)], [grid or g.batches, block], []))
    return Stage('stats', G.function('stats', views, root, body),
                 buffer_contract([(words, False) for _, words in inputs] + [(groups, True), (groups, True)],
                                 g.batches),
                 [*(name for name, _ in inputs), 'mean', 'denom', ('scalar', 'gemm_rows')], plan)


def chunked_stats(g, chunk, inputs, chain, columns, lanes, block, unroll, narrow):
    """The moment folds of `group_stats` as a tree: each group of `g.group` words is cut into `Q = group/chunk`
    chunks; stage `stats_partial` folds each chunk in increasing order from +0 (both moments, shifted by the group's
    first word), stage `stats` folds the `Q` chunk sums in increasing order from +0 and finishes as `group_stats`.
    Every leaf-to-root path has `chunk + Q` additions, at most `g.group`, so the group's A1 and A2 (gamma of the
    group size) bound the totals (spec/numerics/PolicyMoments.v: a sum by any tree of folds)."""
    if g.group % chunk:
        raise ValueError('chunks must divide the group')
    q = g.group // chunk
    groups = g.batches * g.groups
    words = groups * q
    owners = g.groups * q
    inputs = list(inputs)
    # Stage 1: the chunk sums.
    emitter = G.Emitter()
    views = G.Views([*inputs, ('p1', words), ('p2', words)], ['rows'])
    channels, per_row = emitter.index(g.n), emitter.index(owners)
    width, chunks, size = emitter.index(g.group), emitter.index(q), emitter.index(chunk)
    zero_f = emitter.f32(0.0)
    row = [f'%base = arith.muli %r, {channels} : index', f'%output_base = arith.muli %r, {per_row} : index']
    owner = [f'%grp = arith.divui %j, {chunks} : index', f'%offset = arith.muli %grp, {width} : index',
             '%first = arith.addi %base, %offset : index', f'%within = arith.muli %j, {size} : index',
             '%start = arith.addi %base, %within : index']
    values = []
    shift = G.emit_chain(emitter, views, chain, '%first', columns, owner)
    value = G.emit_chain(emitter, views, chain, '%index', columns, values)
    fold = [f'%t1, %t2 = scf.for %lane = %zero to {size} step %one iter_args(%a = {zero_f}, %b = {zero_f}) -> (f32, f32) {{',
            '  %index = arith.addi %start, %lane : index', *('  ' + op for op in values),
            f'  %d = arith.subf {value}, {shift} : f32', '  %q = arith.mulf %d, %d : f32',
            '  %next1 = arith.addf %a, %d : f32', '  %next2 = arith.addf %b, %q : f32',
            '  scf.yield %next1, %next2 : f32, f32', '}',
            '%out_index = arith.addi %output_base, %j : index', views.store('p1', '%out_index', '%t1'),
            views.store('p2', '%out_index', '%t2')]
    body = ('      scf.for %r = %zero to %rows step %one {\n' + G.indent(row, 8)
            + f'        scf.for %j = %zero to {per_row} step %one {{\n' + G.indent(owner + fold, 10)
            + '        }\n      }\n')
    root = emitter.root()
    site = [len(root), len(row), len(owner)]
    plan = []
    if narrow:
        plan.append(('index.narrow_readonly', site, [32], []))
    if unroll:
        plan.append(('loop.unroll_hint', site, [unroll], []))
    plan.append(('loop.map_output_folds_lanes', [len(root)], list(lanes), []))
    partial = Stage('stats_partial', G.function('stats_partial', views, root, body),
                    buffer_contract([(w, False) for _, w in inputs] + [(words, True), (words, True)], g.batches),
                    [*(name for name, _ in inputs), 'p1', 'p2', ('scalar', 'gemm_rows')], plan)
    # Stage 2: the chunk sums to the statistics; the shift word is recomputed as in stage 1.
    emitter = G.Emitter()
    views = G.Views([*inputs, ('p1', words), ('p2', words), ('mean', groups), ('denom', groups)], ['rows'])
    channels, per_row = emitter.index(g.n), emitter.index(g.groups)
    width, chunks = emitter.index(g.group), emitter.index(q)
    divisor, eps, zero_f = emitter.f32(float(g.group)), emitter.f32(EPS), emitter.f32(0.0)
    row = [f'%base = arith.muli %r, {channels} : index', f'%output_base = arith.muli %r, {per_row} : index']
    owner = [f'%offset = arith.muli %g, {width} : index', '%first = arith.addi %base, %offset : index',
             '%out_index = arith.addi %output_base, %g : index', f'%origin = arith.muli %out_index, {chunks} : index']
    shift = G.emit_chain(emitter, views, chain, '%first', columns, owner)
    fold = [f'%t1, %t2 = scf.for %lane = %zero to {chunks} step %one iter_args(%a = {zero_f}, %b = {zero_f}) -> (f32, f32) {{',
            '  %index = arith.addi %origin, %lane : index', views.load('p1', '%index', '%c1').replace('\n', '\n  '),
            '  ' + views.load('p2', '%index', '%c2'),
            '  %next1 = arith.addf %a, %c1 : f32', '  %next2 = arith.addf %b, %c2 : f32',
            '  scf.yield %next1, %next2 : f32, f32', '}']
    tail = [f'%moment1 = arith.divf %t1, {divisor} : f32', f'%second = arith.divf %t2, {divisor} : f32',
            '%square = arith.mulf %moment1, %moment1 : f32', '%raw = arith.subf %second, %square : f32',
            f'%low = arith.cmpf ole, %raw, {zero_f} : f32',
            f'%var = arith.select %low, {zero_f}, %raw : f32', f'%shifted = arith.addf %var, {eps} : f32',
            '%std = math.sqrt %shifted : f32', f'%average = arith.addf {shift}, %moment1 : f32',
            views.store('mean', '%out_index', '%average'), views.store('denom', '%out_index', '%std')]
    body = ('      scf.for %r = %zero to %rows step %one {\n' + G.indent(row, 8)
            + f'        scf.for %g = %zero to {per_row} step %one {{\n' + G.indent(owner + fold + tail, 10)
            + '        }\n      }\n')
    root = emitter.root()
    final = Stage('stats', G.function('stats', views, root, body),
                  buffer_contract([(w, False) for _, w in inputs] + [(words, False), (words, False),
                                                                     (groups, True), (groups, True)], g.batches),
                  [*(name for name, _ in inputs), 'p1', 'p2', 'mean', 'denom', ('scalar', 'gemm_rows')],
                  [('loop.map_output_folds', [len(root)], [g.batches, block], [])])
    return partial, final


def input_names():
    return ('x', 'weight', 'bias', 'extra', 'gamma', 'beta')


def default_slices(problem):
    return 1 if problem == 37 else 4


def splitk_prefix(g, slices, split_grid, block, word_fixture):
    from bench.kernelbench.l1.gemm.split_tf32.splitk import SplitTf32Split

    class LinearSplit(SplitTf32Split):
        """Batched row-major A and batched transposed B in the original caller layouts."""

        def __post_init__(self):
            if (min(self.m, self.n, self.k, self.slices) < 1 or self.a_transposed or
                    not self.b_transposed or self.k % self.slices):
                raise ValueError('expected row-major input, transposed weight and whole K slices')

        def partials_source(self):
            text = super().partials_source().decode()
            replacements = (
                (f'      %sb = arith.constant {self.ks * self.n} : index',
                 f'      %sb = arith.constant {self.ks} : index\n      %bpitch = arith.constant {self.k} : index'),
                ('%b_base = arith.muli %inner, %n : index', '%b_base = arith.muli %column, %bpitch : index'),
                ('%b_in = arith.addi %b_base, %column : index', '%b_in = arith.addi %b_base, %inner : index'),
            )
            for before, after in replacements:
                if text.count(before) != 1:
                    raise AssertionError('split-K weight layout template changed')
                text = text.replace(before, after)
            return text.encode()

    split = LinearSplit(g.batches, g.n, g.k, slices, b_transposed=True)
    stages = [Stage('partials', split.partials_source(), split.partials_contract(),
                    ['x', 'weight', 'partials', ('scalar', 'partial_rows'), ('scalar', 'gemm_columns'),
                     ('scalar', 'gemm_k')],
                    [] if word_fixture else [('contraction.split_tf32_mma', [], [split_grid], [])],
                    policy='exact' if word_fixture else 'a100-tf32-mma/v1',
                    producers=None if word_fixture else ['caller', 'caller', None, None, None, None])]
    stages.append(Stage('gemm', split.reduce_source(), split.reduce_contract(),
                        ['partials', 'gemm', ('scalar', 'gemm_rows')],
                        [('index.narrow_readonly', [6, 1, 0], [32], []),
                         ('loop.unroll_hint', [6, 1, 0], [slices], []),
                         ('loop.map_output_folds', [6], [g.batches, block], [])]))
    return stages, split


def presplit_prefix(g, grid):
    """The pre-split wgmma GEMM of h100@v0 (kernelbench_l2_gemm/wgmma.py, #922) in place of the contraction: the
    exact pre-split stages of X and of the Linear weight, then the pre-split GEMM reading their workspaces (producers:
    the two stages), writing `gemm`; and the two workspace allocations."""
    from bench.kernelbench.l2.gemm import wgmma
    if max(g.batches, g.n) > 2**32:
        raise ValueError('pre-split GEMM row and column capacities must be at most 2^32')
    split_stages, gemm, added = wgmma.gemm_stages(gemm_stage(g.batches, g.n, g.k, P.TILE), grid)
    stages = []
    for index, old in enumerate(split_stages + [gemm]):
        bindings = [name for name, _, _ in old.buffers] + [('index', name) if isinstance(name, int) else
                                                           ('scalar', name) for name, _, _ in old.scalars]
        is_gemm = old is gemm
        stages.append(Stage(old.name, old.source, old.fixed_contract, bindings,
                            [tuple(step) for step in old.plan], marker=wgmma.MARKER if is_gemm else None,
                            policy=wgmma.POLICY if is_gemm else 'exact',
                            producers=[{'stage': 0}, {'stage': 1}, None, None, None, None] if is_gemm else None,
                            # Zero output rows give an empty GEMM and an unencodable A tensor map.
                            skip_if_zero='gemm_rows' if is_gemm else None))
    return stages, [Allocation(name, words) for name, words, _ in added], gemm


def spec(problem=88, batch=None, n=None, k=None, group=None, *, split_grid=216, tile=P.TILE,
         block=256, stats_block=128, stats_grid=0, unroll=8, narrow=True, vector=True, word_fixture=False,
         slices=None, presplit_grid=0, fused_epilogue=False, stats_lanes=None, stats_chunk=0, stats_chunk_lanes=None,
         tf32_grid=0, wide_grid=0, warp_epilogue=0, warp_lanes=32, warp_reciprocal=False, warp_hardware_swish=False,
         warp_fuse_post=False, gemm_vector_stores=False, wide_variant="wide", partials=False,
         direct=False):
    defaults = SHAPES[problem]
    if partials and (problem != 88 or not tf32_grid or word_fixture or fused_epilogue or warp_epilogue or stats_chunk
                     or stats_lanes):
        raise ValueError('the partials route (#1343) serves #88 on the a100 --tf32-grid route with its own statistics')
    if wide_variant != "wide" and (problem != 37 or not wide_grid):
        raise ValueError('the Hopper GEMM ablations require #37 and the wide TF32 route')
    if presplit_grid or tf32_grid:
        split_grid, slices = 0, 1
    if wide_grid:
        # h100@v0: the one-product single-TF32 wgmma GEMM (kernelbench_l2_common/tf32_route.py)
        if presplit_grid or tf32_grid:
            raise ValueError('--tf32-wide excludes --presplit-grid and the a100 --tf32-grid route')
        split_grid, slices = 0, 1
    if slices is None:
        slices = default_slices(problem) if split_grid else 1
    if gemm_vector_stores and (problem != 37 or word_fixture or not wide_grid):
        raise ValueError('aligned GEMM stores require #37 wide TF32')
    g = Geometry(*(default if value is None else value for value, default in zip((batch, n, k, group), defaults)))
    if wide_variant != "wide" and "multicast" in wide_variant and wide_grid % 2:
        raise ValueError('the multicast route requires an even grid')
    if min(g.batches, g.n, g.k, slices) < 1 or not 2 <= g.group <= 2**24 or g.n % g.group:
        raise ValueError('GroupNorm needs whole groups of at least two elements and an exact FP32 count')
    allocations = [Allocation('x', g.batches * g.k), Allocation('weight', g.n * g.k)]
    allocations.extend(Allocation(name, g.n) for name in ('bias', 'extra', 'gamma', 'beta'))
    if fused_epilogue and (word_fixture or problem != 37):
        raise ValueError('the fused epilogue serves #37 and has no word fixture')
    if warp_epilogue and (word_fixture or fused_epilogue):
        raise ValueError('the warp epilogue requires its own schedule')
    if warp_hardware_swish and problem != 37:
        raise ValueError('the hardware Swish profile is checked on #37')
    if warp_fuse_post and (problem != 88 or not warp_epilogue):
        raise ValueError('the post-affine continuation requires problem 88 and the warp epilogue')
    if not warp_epilogue and (warp_lanes != 32 or warp_reciprocal or warp_hardware_swish):
        raise ValueError('warp-specific options require the warp epilogue')
    if stats_chunk and not fused_epilogue:
        raise ValueError('the chunked stats serve the fused epilogue')
    if stats_chunk:
        allocations.extend(Allocation(name, g.batches * g.groups * (g.group // stats_chunk)) for name in ('p1', 'p2'))
    allocations.append(Allocation('gemm', g.outputs))
    if partials:
        allocations.append(Allocation('moments', 2 * g.batches * g.groups))
    if not warp_epilogue:
        if not fused_epilogue and not partials:
            allocations.append(Allocation('z', g.outputs))
        allocations.extend(Allocation(name, g.batches * g.groups) for name in ('mean', 'denom'))
    elif problem == 88 and not warp_fuse_post:
        allocations.append(Allocation('affine', g.outputs))
    allocations.append(Allocation('out', g.outputs))
    if slices > 1:
        if not split_grid or g.k % slices:
            raise ValueError('split-K requires the registered split-TF32 mapping and whole slices')
        allocations.append(Allocation('partials', slices * g.outputs))
    sizes = {a.name: 4 * a.elements for a in allocations}

    def convert(old):
        bindings = [name for name, _, _ in old.buffers] + [('scalar', name) for name, _, _ in old.scalars]
        wide = bool(wide_grid) and old.kind == 'gemm'
        return Stage(old.name, old.source, old.contract(sizes), bindings, old.plan,
                     policy=getattr(old, 'policy', 'exact'),
                     producers=getattr(old, 'declaration', {}).get('producers'),
                     marker=b'nvvm.wgmma.mma_async' if wide else None,
                     # zero output rows give an empty GEMM and an unencodable A tensor map
                     skip_if_zero='gemm_rows' if wide else None)

    presplit = None
    if presplit_grid:
        if word_fixture:
            raise ValueError('the pre-split route has no word fixture')
        prefix, workspaces, presplit = presplit_prefix(g, presplit_grid)
        allocations.extend(workspaces)
        split, layout = None, presplit.layout
    elif slices > 1:
        prefix, split = splitk_prefix(g, slices, split_grid, block, word_fixture)
        layout = split
    else:
        gemm = gemm_stage(g.batches, g.n, g.k, ('wide', wide_grid, wide_variant) if wide_grid else
                          ('split', split_grid) if split_grid else tile)
        if tf32_grid and partials:
            # #1343: gemm + bias and the shifted moments of each group from the TF32 GEMM epilogue (tf32mma.py
            # partials_stage, a two-output budget stage); `gemm` then holds the words `pre` wrote to `z`
            from bench.kernelbench.l2.gemm import tf32mma
            contraction = convert(tf32mma.partials_stage(P.partials_of(gemm, g.group), tf32_grid, [])[0][0])
        elif tf32_grid:
            # the single-pass TF32 GEMM (tf32mma.py), a budget stage of the core-checked mixed pipeline; TF32-on cell only
            from bench.kernelbench.l2.gemm import tf32mma
            tf32_stage = tf32mma.single_stage(gemm, tf32_grid, [], direct=direct)[0][0]
            tf32_stage.layout = gemm.layout
            contraction = convert(tf32_stage)
        else:
            contraction = convert(gemm)
        if gemm_vector_stores:
            contraction.contract['buffers'][2]['alignment'] = 16
            contraction.marker = b'vector.store'
        if wide_variant != "wide":
            if "store" in wide_variant:
                contraction.contract['buffers'][2]['alignment'] = 16
                contraction.marker = b'nvvm.cp.async.bulk.tensor.global.shared.cta'
            elif "multicast" in wide_variant:
                contraction.marker = b'multicast_mask'
            else:
                contraction.marker = b'<m = 64, n = 128, k = 8>'
        if word_fixture:
            contraction.steps, contraction.policy, contraction.producers = [], 'exact', None
        prefix, split, layout = [contraction], None, gemm.layout
    post = [('load', 'z'), ('normalize', 'mean', 'denom', 'flat', g.group), ('affine', 'gamma', 'beta')]
    if warp_epilogue:
        from bench.kernelbench.l2.l2_gemm_groupnorm import warp_tail

        tail = [warp_tail.stage(g, warp_epilogue, warp_lanes, reciprocal=warp_reciprocal,
                                hardware_swish=warp_hardware_swish, problem=problem, fuse_post=warp_fuse_post)]
        if problem == 88 and not warp_fuse_post:
            post = [('load', 'affine'), *POST[88]]
            finish = P.flat_stage('out', g.batches, g.n, post, 'out', 'count', block=block, vectorize=vector)
            tail.append(convert(finish))
    elif fused_epilogue:
        # No `pre` stage and no `z` buffer: `stats` and `out` recompute the pointwise chain (load gemm, bias add,
        # PRE) per element, the same operations in the same order as the `pre` stage, so each word of z is bitwise
        # the word `pre` wrote and the stats fold order is unchanged.
        chain = P.linear() + list(PRE[problem])
        post = chain + post[1:]
        stat_inputs = [('gemm', g.outputs), ('bias', g.n), ('extra', g.n)]
        if stats_chunk:
            stats = chunked_stats(g, stats_chunk, stat_inputs, chain, g.n, stats_chunk_lanes, stats_block, unroll,
                                  narrow)
        else:
            stats = group_stats(g, stats_block, stats_grid, unroll, narrow, inputs=stat_inputs, chain=chain,
                                lanes=stats_lanes, columns=g.n)
    elif partials:
        # #1343: no `pre` stage and no `z`: the exact finish of the moments (group_stats's tail), then `out` over
        # the stored gemm + bias
        post = [('load', 'gemm')] + post[1:]
        _, (stats,), _ = P.partials_statistics(g.batches, g.n, g.group)
    else:
        pre = P.flat_stage('pre', g.batches, g.n, P.linear() + list(PRE[problem]), 'z', 'count',
                           block=block, vectorize=vector)
        stats = group_stats(g, stats_block, stats_grid, unroll, narrow)
    if not warp_epilogue:
        finish = P.flat_stage('out', g.batches, g.n, post + list(POST[problem]), 'out', 'count',
                              block=block, vectorize=vector)
        # Persistent grid-stride flat mappings also cover the largest #37 output.
        for stage in ((finish,) if fused_epilogue or partials else (pre, finish)):
            name, site, dimensions, strings = stage.plan[0]
            stage.plan[0] = (name, site, [min(65535, dimensions[0]), dimensions[1]], strings)
        if partials:
            tail = [convert(stats), convert(finish)]
        else:
            tail = ([] if fused_epilogue else [convert(pre)]) + list(stats if stats_chunk else [stats]) + [convert(finish)]
    scalars = [('gemm_rows', 0), ('gemm_columns', g.n), ('gemm_k', 0)]
    full = {'gemm_rows': g.batches, 'gemm_columns': g.n, 'gemm_k': g.k, 'count': g.outputs}
    if warp_epilogue:
        scalars.append(('norm_rows', 0))
        full['norm_rows'] = g.batches * g.groups
    has_output_count = not warp_epilogue or (problem == 88 and not warp_fuse_post)
    if has_output_count:
        scalars.append(('count', 0))
    if partials:
        scalars.append(('stats_count', 0))
        full['stats_count'] = g.batches * g.groups
    if split is not None:
        scalars.append(('partial_rows', 0))
        full.update(partial_rows=split.rows, gemm_k=split.ks)
    pipeline = PipelineSpec(allocations, scalars, prefix + tail)
    pipeline.full = full
    pipeline.geometry = g
    pipeline.rows_capacity = g.batches
    pipeline.problem = problem
    pipeline.layout = layout
    pipeline.split = bool(split_grid)
    pipeline.split_k = split
    pipeline.presplit = presplit       # the routed GEMM stage (wgmma.py) or None
    pipeline.presplit_grid = presplit_grid
    pipeline.wide, pipeline.wide_grid, pipeline.wide_variant = bool(wide_grid), wide_grid, wide_variant
    pipeline.tf32_grid = tf32_grid
    pipeline.fused_epilogue = fused_epilogue
    pipeline.warp_epilogue = warp_epilogue
    pipeline.warp_fuse_post = warp_fuse_post
    pipeline.warp_lanes = warp_lanes
    pipeline.warp_reciprocal = warp_reciprocal
    pipeline.warp_hardware_swish = warp_hardware_swish
    pipeline.stats_chunk = stats_chunk
    pipeline.partials = partials

    def consistent(v):
        rows = v['gemm_rows']
        active = rows > 0
        if v['gemm_k'] != (full['gemm_k'] if active else 0):
            return False
        if warp_epilogue and v['norm_rows'] != rows * g.groups:
            return False
        if has_output_count and v['count'] != rows * g.n:
            return False
        if partials and v['stats_count'] != rows * g.groups:
            return False
        if split is not None:
            return v['partial_rows'] == (split.rows if active else 0)
        return True

    pipeline.consistent = consistent
    return pipeline


def activities(s):
    g = s.geometry
    rows = min(17, g.batches - 1)
    zero = {name: g.n if name == 'gemm_columns' else 0 for name in s.full}
    partial = dict(s.full, gemm_rows=rows, count=rows * g.n) if rows else dict(zero)
    if s.warp_epilogue:
        partial['norm_rows'] = rows * g.groups
    if getattr(s, 'partials', False) and rows:
        partial['stats_count'] = rows * g.groups
    return [dict(s.full), partial, zero]


def active_words(s, name, values):
    if name in ('gemm_wx', 'gemm_ww'):          # the pre-split stages split every row (literal word counts)
        return s.size(name) // 4
    if name == 'partials':
        return values['partial_rows'] * s.geometry.n
    if name in ('mean', 'denom'):
        return values['gemm_rows'] * s.geometry.groups
    if name == 'moments':
        return 2 * values['gemm_rows'] * s.geometry.groups
    if name in ('p1', 'p2'):
        return values['gemm_rows'] * s.geometry.groups * (s.geometry.group // s.stats_chunk)
    if name in ('gemm', 'z', 'affine', 'out'):
        return values['count']
    raise ValueError(name)
