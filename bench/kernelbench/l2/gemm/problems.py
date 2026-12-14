"""The 19 class-A0 GEMM chains of KernelBench Level 2 (#480), as `Chain`s of exact stages.

Every builder takes the problem's dimensions, so the same code produces the original capacities and the
small modeled fixtures. `PROBLEMS[n]` records the pinned file, the original dimensions, the stage plan
parameters and how the shared caller's parameters come from the pinned Model.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from bench.kernelbench.l2.gemm import stages as S
from bench.kernelbench.l2.gemm.chain import Chain, Stage, gemm_stage, flat_plan, fold_plan

TILE = (128, 128, 16, 32, 64, 4, 2)
SMALL_TILE = (16, 32, 4, 16, 32, 4, 1)


def stage_from(name, kind, generated, outputs, scalars, plan_fn, spec):
    source, site, views = generated
    buffers = [(view, view not in outputs, view in outputs) for view, _ in views.buffers]
    stage = Stage(name, kind, source, site, buffers, scalars, plan_fn(site))
    stage.spec = spec
    return stage


def linear(bias=True):
    return [('load', 'gemm')] + ([('add_col', 'bias')] if bias else [])


def base_allocations(m, n, k, bias=True):
    allocations = [('x', m * k, 'input'), ('weight', n * k, 'parameter')]
    if bias:
        allocations.append(('bias', n, 'parameter'))
    return allocations + [('gemm', m * n, 'workspace')]


def gemm_scalars(m, n, k):
    return [('gemm_rows', m), ('gemm_columns', n), ('gemm_k', k)]


def flat_stage(name, m, n, chain, output, count_name, *, block=128, vectorize=True, out_words=None, upper=None):
    words = out_words or m * n
    grid = max(1, -(-words // (block * (4 if vectorize else 1))))
    generated = S.flat_source(name, m, n, chain, output, out_words=out_words)
    return stage_from(name, 'flat', generated, [output], [(count_name, 0, upper or words)],
                      lambda site: flat_plan(site, grid, block, vectorize), ('flat', chain, n, output))


def fold_stage(fold, *, grid=None, block=None, lanes=None):
    """``lanes = (G, T, R, C)`` selects `loop.map_output_folds_lanes`; otherwise `loop.map_output_folds`."""
    generated = fold.source()
    grid = grid or fold.outer_full
    block = block or min(fold.J, 1024)
    name = fold.name + '_outer'
    if lanes:
        plan = lambda site: [('loop.map_output_folds_lanes', [site], list(lanes), [])]  # noqa: E731
    else:
        plan = lambda site: fold_plan(site, grid, block)  # noqa: E731
    return stage_from(fold.name, 'fold', generated, list(fold.outputs), [(name, 0, fold.outer_full)], plan,
                      ('fold', fold))


def make_fold(name, outer, **kw):
    fold = S.Fold(name, outer=outer, **kw)
    fold.outer_full = outer
    return fold


# ---------------------------------------------------------------------------------------------------------------
# Elementwise epilogues: GEMM, then one flat stage.

def elementwise(m, n, k, ops, *, bias=True, tile=TILE, extra=()):
    allocations = base_allocations(m, n, k, bias) + list(extra) + [('out', m * n, 'output')]
    stages = [gemm_stage(m, n, k, tile),
              flat_stage('epilogue', m, n, linear(bias) + ops, 'out', 'count')]
    return Chain(allocations, gemm_scalars(m, n, k) + [('count', m * n)], stages, 'out')


# ---------------------------------------------------------------------------------------------------------------
# Row reductions: a partial fold over packets of each row, then a final fold per row tile.

def row_partials(m, n, J):
    if n % J:
        raise ValueError('packets must divide the row')
    return J, n // J


def row_reduction(m, n, k, pre, combine, post, *, bias=True, J=256, tile=TILE, pair=False, tile_rows=32,
                  final=None):
    """``final`` is the `stages.emit_epilogue` spec applied to each row result."""
    width = n // 2 if pair else n
    J, K = row_partials(m, width, min(J, max(1, width // 4)))
    allocations = base_allocations(m, n, k, bias) + [('partial', m * J, 'workspace'), ('out', m, 'output')]
    chain = linear(bias) + pre
    partial = make_fold('partial', m, J=J, K=K, P=width, Q=1, S=J, reader=('chain', chain, n), combine=combine,
                        epilogue=('plain',), rows=m, n=n, pair=pair, outputs=('partial',), out_words=m * J)
    tile_rows = min(tile_rows, m)
    if m % tile_rows:
        raise ValueError('row tiles must divide the rows')
    final_fold = make_fold('final', m // tile_rows, J=tile_rows, K=J, P=tile_rows * J, Q=J, S=1,
                           reader=('views', [('partial', m * J)]), combine=combine, epilogue=final or ('plain',),
                           rows=m, n=n, outputs=('out',), out_words=m)
    stages = [gemm_stage(m, n, k, tile), fold_stage(partial, block=J), fold_stage(final_fold, block=tile_rows)]
    scalars = gemm_scalars(m, n, k) + [('partial_outer', m), ('final_outer', m // tile_rows)]
    return Chain(allocations, scalars, stages, 'out')


# ---------------------------------------------------------------------------------------------------------------
# Normalizations. The statistics take two passes over the recomputed values: the mean (a sum, then
# ``/ D``), then the biased variance as the mean of squared deviations ``(v - mean)^2`` and
# ``denom = sqrt(var + eps)``. A one-pass shifted-data form (the L1 norm packages, #288) loses accuracy when the
# first value of a slice is far from its mean, which the GEMM outputs here do: on #28 the shift was up to 15
# standard deviations away and the variance kept only about 4 digits.

EPS = 1e-5


def tiles(count, size=32):
    size = min(size, count)
    if count % size:
        raise ValueError('tiles must divide the outputs')
    return size, count // size


def slice_sum(name, m, n, chain, L, epilogue, outputs, *, J=256, extra_views=()):
    """A sum over each contiguous slice of ``L`` values (a row, or a group within a row).

    Slices of at most 16 values are folded directly, one owner per (row, group). Longer slices take a
    partial stage over ``J`` packets of each slice, then a final stage per slice (32-slice tiles)."""
    slices = m * n // L
    if L <= 16:
        fold = make_fold(name, m, J=n // L, K=L, P=n, Q=L, S=1, reader=('chain', chain, n), combine='sum',
                         epilogue=epilogue, rows=m, n=n, extra_views=extra_views, outputs=outputs, out_words=slices)
        return [], [fold_stage(fold, block=min(n // L, 512))], [(name + '_outer', m)]
    J = min(J, max(1, L // 4))
    if L % J:
        raise ValueError('packets must divide the slice')
    partial = make_fold(name + '_partial', slices, J=J, K=L // J, P=L, Q=1, S=J, reader=('chain', chain, n),
                        combine='sum', epilogue=('plain',), rows=m, n=n, outputs=(name + '_p',), out_words=slices * J)
    T, count = tiles(slices)
    final = make_fold(name + '_final', count, J=T, K=J, P=T * J, Q=J, S=1, reader=('views', [(name + '_p', slices * J)]),
                      combine='sum', epilogue=epilogue, rows=m, n=n, extra_views=extra_views, outputs=outputs,
                      out_words=slices)
    return ([(name + '_p', slices * J, 'workspace')], [fold_stage(partial, block=J), fold_stage(final, block=T)],
            [(name + '_partial_outer', slices), (name + '_final_outer', count)])


def slice_statistics(m, n, chain, L):
    """Per-slice ``mean`` and ``denom`` of slices of ``L`` values. Returns (allocations, stages, scalars)."""
    slices = m * n // L
    a1, s1, c1 = slice_sum('mean', m, n, chain, L, ('mean', L), ('mean',))
    centered = chain + [('sq_dev', 'mean', 'flat', L)]
    a2, s2, c2 = slice_sum('var', m, n, centered, L, ('denom', L, EPS), ('denom',))
    return a1 + a2 + [('mean', slices, 'workspace'), ('denom', slices, 'workspace')], s1 + s2, c1 + c2


def partials_statistics(m, n, L):
    """#1343: per-slice ``mean`` and ``denom`` from the shifted moments the TF32 GEMM epilogue writes with ``gemm + bias``
    (`contraction.tf32_mma_gemm_epilogue [grid, L]`, tf32mma.py): one exact flat finish stage per slice. Returns
    (allocations, stages, scalars); the GEMM stage is marked with `partials_of`."""
    slices = m * n // L
    generated = S.moments_finish_source('stats_finish', m, n, L, EPS)
    finish = stage_from('stats_finish', 'flat', generated, ['mean', 'denom'], [('stats_count', 0, slices)],
                        lambda site: flat_plan(site, max(1, -(-slices // 128)), 128, vectorize=False),
                        ('moments_finish', 'moments', 'gemm', 'mean', 'denom', L, EPS))
    allocations = [('moments', 2 * slices, 'workspace'), ('mean', slices, 'workspace'), ('denom', slices, 'workspace')]
    return allocations, [finish], [('stats_count', slices)]


def partials_of(stage, width, bias='bias', moments='moments'):
    """Mark an exact GEMM stage for the #1343 partials route: on the TF32 route it writes ``gemm + bias`` and the
    shifted moments of groups of ``width`` columns (tf32mma.partials_stage); no other route serves it."""
    stage.partials = {'bias': bias, 'width': width, 'moments': moments}
    return stage


def sliced_norm(m, n, k, L, post, *, affine=True, tile=TILE, extra=(), bias=True, partials=False):
    """GEMM, slice statistics, then one flat normalize stage with the affine map and ``post``. ``partials`` (#1343, the
    TF32 route only): the GEMM stage writes ``gemm + bias`` and the moments, the statistics are the finish stage and the
    later stages read the stored ``gemm + bias``."""
    if partials:
        if not bias:
            raise ValueError('the partials route stores gemm + bias')
        chain = [('load', 'gemm')]
        allocations, stats, scalars = partials_statistics(m, n, L)
        gemm = partials_of(gemm_stage(m, n, k, tile), L)
    else:
        chain = linear(bias)
        allocations, stats, scalars = slice_statistics(m, n, chain, L)
        gemm = gemm_stage(m, n, k, tile)
    params = [('gamma', n, 'parameter'), ('beta', n, 'parameter')] if affine else []
    ops = chain + [('normalize', 'mean', 'denom', 'flat', L)] + ([('affine', 'gamma', 'beta')] if affine else []) + post
    allocations = base_allocations(m, n, k, bias) + params + list(extra) + allocations + [('out', m * n, 'output')]
    stages = [gemm] + stats + [flat_stage('normalize', m, n, ops, 'out', 'count')]
    return Chain(allocations, gemm_scalars(m, n, k) + scalars + [('count', m * n)], stages, 'out')


def column_sum(name, m, n, chain, rc, epilogue, outputs, extra_views=()):
    """A sum over all ``m`` rows of each column: a partial stage per (chunk of ``rc`` rows, column) with lane
    owners, then a final stage per column (256-column tiles)."""
    chunks = m // rc
    partial = make_fold(name + '_partial', chunks, J=n, K=rc, P=rc * n, Q=1, S=n, reader=('chain', chain, n),
                        combine='sum', epilogue=('plain',), rows=m, n=n, outputs=(name + '_p',), out_words=chunks * n)
    C = min(256, n)
    T, count = tiles(n, C)
    final = make_fold(name + '_final', count, J=T, K=chunks, P=T, Q=1, S=n, reader=('views', [(name + '_p', chunks * n)]),
                      combine='sum', epilogue=epilogue, rows=m, n=n, extra_views=extra_views, outputs=outputs, out_words=n)
    return ([(name + '_p', chunks * n, 'workspace')],
            [fold_stage(partial, lanes=(chunks, n // C, 1, C)), fold_stage(final, block=T)],
            [(name + '_partial_outer', chunks), (name + '_final_outer', count)])


def column_statistics(m, n, chain, *, rows_per_chunk=32):
    """BatchNorm1d training statistics per column over all ``m`` rows, with the running statistics."""
    rc = min(rows_per_chunk, max(1, m // 2))
    if m % rc:
        raise ValueError('row chunks must divide the rows')
    a1, s1, c1 = column_sum('mean', m, n, chain, rc, ('mean', m), ('mean',))
    centered = chain + [('sq_dev', 'mean', 'column', 0)]
    a2, s2, c2 = column_sum('var', m, n, centered, rc, ('denom', m, EPS, ('mean', 'running_mean', 'running_var', 0.1)),
                            ('denom', 'new_running_mean', 'new_running_var'),
                            extra_views=[('mean', n), ('running_mean', n), ('running_var', n)])
    allocations = ([('running_mean', n, 'parameter'), ('running_var', n, 'parameter')] + a1 + a2
                   + [('mean', n, 'workspace'), ('denom', n, 'workspace'),
                      ('new_running_mean', n, 'output'), ('new_running_var', n, 'output')])
    return allocations, s1 + s2, c1 + c2


def batch_norm(m, n, k, pre, *, tile=TILE, post=(), extra_params=()):
    """#33 and #39: GEMM, ``pre``, BatchNorm1d in training mode; #41 and #97 (#495) add the elementwise ``post``
    after the affine map (and its parameters ``extra_params``)."""
    chain = linear() + pre
    allocations, stats, scalars = column_statistics(m, n, chain)
    extra = [('scale', n, 'parameter')] if any(op[0] == 'mul_col' for op in pre) else []
    extra += list(extra_params)
    ops = chain + [('normalize', 'mean', 'denom', 'column', 0), ('affine', 'gamma', 'beta')] + list(post)
    allocations = (base_allocations(m, n, k) + extra + [('gamma', n, 'parameter'), ('beta', n, 'parameter')]
                   + allocations + [('out', m * n, 'output')])
    stages = [gemm_stage(m, n, k, tile)] + stats + [flat_stage('normalize', m, n, ops, 'out', 'count')]
    return Chain(allocations, gemm_scalars(m, n, k) + scalars + [('count', m * n)], stages, 'out')


def row_fold_pair(name, m, n, chain, combine, *, J=256, final_epilogue=('plain',), result=None, extra_views=()):
    """A row reduction of a value chain: packets per row, then one value per row (32-row tiles)."""
    J, K = row_partials(m, n, min(J, max(1, n // 4)))
    partial = make_fold(name + '_partial', m, J=J, K=K, P=n, Q=1, S=J, reader=('chain', chain, n), combine=combine,
                        epilogue=('plain',), rows=m, n=n, outputs=(name + '_p',), out_words=m * J)
    T, count = tiles(m)
    final = make_fold(name + '_final', count, J=T, K=J, P=T * J, Q=J, S=1, reader=('views', [(name + '_p', m * J)]),
                      combine=combine, epilogue=final_epilogue, rows=m, n=n, extra_views=extra_views,
                      outputs=(result or name,), out_words=m)
    allocations = [(name + '_p', m * J, 'workspace')] + ([] if result else [(name, m, 'workspace')])
    return (allocations, [fold_stage(partial, block=J), fold_stage(final, block=T)],
            [(name + '_partial_outer', m), (name + '_final_outer', count)])


def p28(m, n, k, tile=TILE):
    """InstanceNorm2d on [rows, 1, 1, n] (one channel, no affine) per row, then ``(x + y) * y``."""
    return sliced_norm(m, n, k, n, [('residual_product', 'y')], affine=False, tile=tile, extra=[('y', m * n, 'input')])


def p30(m, n, k, tile=TILE, groups=16):
    return sliced_norm(m, n, k, n // groups, [('hardtanh', -2.0, 2.0)], tile=tile)


def p62(m, n, k, tile=TILE, group=16, partials=False):
    return sliced_norm(m, n, k, group, [('leaky', 0.01), ('double',)], tile=tile, partials=partials)


def p75(m, n, k, tile=TILE, group=16, partials=False):
    """GroupNorm (groups of 16), the row minimum, then the [rows, 1] + [1, n, 1, 1] broadcast add. ``partials``: as
    for `sliced_norm` (#1343)."""
    if partials:
        chain = [('load', 'gemm')]
        allocations, stats, scalars = partials_statistics(m, n, group)
        gemm = partials_of(gemm_stage(m, n, k, tile), group)
    else:
        chain = linear()
        allocations, stats, scalars = slice_statistics(m, n, chain, group)
        gemm = gemm_stage(m, n, k, tile)
    normalized = chain + [('normalize', 'mean', 'denom', 'flat', group), ('affine', 'gamma', 'beta')]
    rmin, rstages, rscalars = row_fold_pair('rowmin', m, n, normalized, 'min')
    generated = S.broadcast_source('broadcast', m, n, 'rowmin', 'bias2', 'out')
    broadcast = stage_from('broadcast', 'flat', generated, ['out'], [('count', 0, m * n)],
                           lambda site: flat_plan(site, max(1, -(-m * n // 512)), 128),
                           ('broadcast', m, n, 'rowmin', 'bias2', 'out'))
    allocations = (base_allocations(m, n, k) + [('gamma', n, 'parameter'), ('beta', n, 'parameter'),
                                               ('bias2', n, 'parameter')]
                   + allocations + rmin + [('out', m * n, 'output')])
    stages = [gemm] + stats + rstages + [broadcast]
    return Chain(allocations, gemm_scalars(m, n, k) + scalars + rscalars + [('count', m * n)], stages, 'out')


def p33(m, n, k, tile=TILE):
    return batch_norm(m, n, k, [('mul_col', 'scale')], tile=tile)


def p84(m, n, k, tile=TILE):
    """BatchNorm1d (training), ``scale * x`` with a one-element parameter, then softmax over each row:
    the row maximum, the row sum of ``exp(z - max)``, then ``exp(z - max) / sum``."""
    chain = linear()
    allocations, stats, scalars = column_statistics(m, n, chain)
    z = chain + [('normalize', 'mean', 'denom', 'column', 0), ('affine', 'gamma', 'beta'), ('mul_first', 'scale')]
    rmax, max_stages, max_scalars = row_fold_pair('rowmax', m, n, z, 'max')
    e = z + [('exp_shifted', 'rowmax', n)]
    rsum, sum_stages, sum_scalars = row_fold_pair('rowsum', m, n, e, 'sum')
    allocations = (base_allocations(m, n, k) + [('gamma', n, 'parameter'), ('beta', n, 'parameter'),
                                               ('scale', 1, 'parameter')]
                   + allocations + rmax + rsum + [('out', m * n, 'output')])
    stages = ([gemm_stage(m, n, k, tile)] + stats + max_stages + sum_stages
              + [flat_stage('normalize', m, n, e + [('div_row', 'rowsum', n)], 'out', 'count')])
    return Chain(allocations, gemm_scalars(m, n, k) + scalars + max_scalars + sum_scalars + [('count', m * n)],
                 stages, 'out')


# ---------------------------------------------------------------------------------------------------------------
# Class D chains of #489 (softmax / logsumexp after an approximate stage).

def row_softmax_stages(m, n, z):
    """The three-pass row softmax of a value chain ``z`` (as in #84): the row maximum, the row sum of
    ``exp(z - max)`` (declared ``fp32-exp-approx/v1``), then ``exp(z - max) / sum`` in one flat stage."""
    rmax, max_stages, max_scalars = row_fold_pair('rowmax', m, n, z, 'max')
    e = z + [('exp_shifted', 'rowmax', n)]
    rsum, sum_stages, sum_scalars = row_fold_pair('rowsum', m, n, e, 'sum')
    normalize = flat_stage('normalize', m, n, e + [('div_row', 'rowsum', n)], 'out', 'count')
    return rmax + rsum, max_stages + sum_stages + [normalize], max_scalars + sum_scalars + [('count', m * n)]


def p99(m, n, k, tile=TILE):
    """GELU (declared erf), then softmax over each row."""
    allocations, stages, scalars = row_softmax_stages(m, n, linear() + [('gelu',)])
    return Chain(base_allocations(m, n, k) + allocations + [('out', m * n, 'output')], gemm_scalars(m, n, k) + scalars,
                 [gemm_stage(m, n, k, tile)] + stages, 'out')


def p45(m, n, k, tile=TILE, hidden=None):
    """``logsumexp(linear2(sigmoid(linear1(x))), dim=1)``: GEMM1 [m, h] (``h = 4n``, 4096 at the original
    shape), a flat sigmoid stage (declared exp) into the workspace ``hidden``, GEMM2 [m, n] over ``hidden``, then
    the row logsumexp: the row maximum, the row sum of ``exp(v - max)``, and ``log(sum) + max`` (declared
    ``fp32-log-approx/v1``) as the final fold's epilogue."""
    h = hidden or 4 * n
    chain2 = [('load', 'gemm2'), ('add_col', 'bias2')]
    rmax, max_stages, max_scalars = row_fold_pair('rowmax', m, n, chain2, 'max')
    rsum, sum_stages, sum_scalars = row_fold_pair('rowsum', m, n, chain2 + [('exp_shifted', 'rowmax', n)], 'sum',
                                                  final_epilogue=('log_plus', 'rowmax'), result='out',
                                                  extra_views=[('rowmax', m)])
    allocations = (base_allocations(m, h, k) + [('hidden', m * h, 'workspace'), ('weight2', n * h, 'parameter'),
                                               ('bias2', n, 'parameter'), ('gemm2', m * n, 'workspace')]
                   + rmax + rsum + [('out', m, 'output')])
    stages = ([gemm_stage(m, h, k, tile), flat_stage('sigmoid', m, h, linear() + [('sigmoid',)], 'hidden', 'count'),
               gemm_stage(m, n, h, tile, x='hidden', w='weight2', c='gemm2', name='gemm2')] + max_stages + sum_stages)
    scalars = (gemm_scalars(m, h, k) + [('count', m * h), ('gemm2_rows', m), ('gemm2_columns', n), ('gemm2_k', h)]
               + max_scalars + sum_scalars)
    return Chain(allocations, scalars, stages, 'out')


def row_lse_stages(m, n, z, post):
    """The row logsumexp of a value chain ``z`` (as in #45): the row maximum, the row sum of ``exp(z - max)``
    (declared ``fp32-exp-approx/v1``), then ``log(sum) + max`` (declared ``fp32-log-approx/v1``) and the per-row
    operations ``post`` as the final fold's epilogue, into the [m] output ``out`` (#498)."""
    rmax, max_stages, max_scalars = row_fold_pair('rowmax', m, n, z, 'max')
    rsum, sum_stages, sum_scalars = row_fold_pair('rowsum', m, n, z + [('exp_shifted', 'rowmax', n)], 'sum',
                                                  final_epilogue=('log_plus', 'rowmax', tuple(post)), result='out',
                                                  extra_views=[('rowmax', m)])
    return rmax + rsum + [('out', m, 'output')], max_stages + sum_stages, max_scalars + sum_scalars


def p22(m, n, k, tile=TILE, scale=2.0, lo=-10.0, hi=10.0):
    """``x * scale``, ``x + x``, ``clamp(lo, hi)`` (the `hardtanh` selections), the row logsumexp, then
    ``x * mish(x)`` per row (declared exp and log1p, the stable tanh)."""
    z = linear() + [('mul', scale), ('double',), ('hardtanh', lo, hi)]
    allocations, stages, scalars = row_lse_stages(m, n, z, [('mish_product',)])
    return Chain(base_allocations(m, n, k) + allocations, gemm_scalars(m, n, k) + scalars,
                 [gemm_stage(m, n, k, tile)] + stages, 'out')


def p64(m, n, k, tile=TILE, slope=0.01):
    """The row logsumexp, then LeakyReLU twice and GELU (declared erf) twice per row."""
    allocations, stages, scalars = row_lse_stages(m, n, linear(),
                                                  [('leaky', slope), ('leaky', slope), ('gelu',), ('gelu',)])
    return Chain(base_allocations(m, n, k) + allocations, gemm_scalars(m, n, k) + scalars,
                 [gemm_stage(m, n, k, tile)] + stages, 'out')


# ---------------------------------------------------------------------------------------------------------------

@dataclass
class Problem:
    number: int
    file: str
    dims: tuple                   # (M, N, K)
    build: object                 # (M, N, K, tile) -> Chain
    parameters: dict              # allocation name -> Model attribute path
    model_inputs: tuple = ('x',)  # get_inputs() order -> allocation names
    output_shape: tuple = ()
    small: tuple = (16, 32, 8)
    tile: tuple = TILE
    notes: str = ''
    certificate: str = ''         # 'module:function' of a proved-bound certificate (#485; deferred FP64 ones, #489)

    @property
    def package(self):
        return f'kernelbench_l2_{self.number}'

    @property
    def directory(self):
        return Path(__file__).resolve().parents[2] / self.package


def chain_of(problem, tile, dims=None):
    """The problem's chain at ``dims`` (default: the original shape) for a run's ``tile``: an exact tile, ('split',
    grid) (the #433 split-TF32 GEMM), ('presplit', grid) (every GEMM stage on the pre-split wgmma pipeline,
    wgmma.py) or ('inkernel', slices, grid) (every GEMM stage on the split-K in-kernel pre-split pipeline,
    inkernel.py), the last two over the chain built with the problem's own exact tile; or ('tf32', grid, slices) (the
    A100 single-pass TF32 GEMM, `contraction.tf32_mma_gemm`, with split-K partials and an ordered reduce for
    slices > 1: tf32mma.py), over the same exact-tile chain."""
    dims = tuple(dims or problem.dims)
    tile = tuple(tile)
    if tile[0] == 'tf32':
        from bench.kernelbench.l2.gemm import tf32mma
        if len(tile) == 4 and tile[3] == 'partials':   # ('tf32', grid, 1, 'partials'): #1343
            if problem.number not in PARTIALS:
                raise ValueError(f'L2 #{problem.number} has no partials route (served: {sorted(PARTIALS)})')
            return tf32mma.route(problem.build(*dims, tile=tuple(problem.tile), partials=True), int(tile[1]),
                                 int(tile[2]), partials=True)
        if tile[3:] not in ((), ('flush',)):
            raise ValueError(f'a TF32 tile is (tf32, grid, slices[, flush | partials]), not {tile}')
        return tf32mma.route(problem.build(*dims, tile=tuple(problem.tile)), int(tile[1]), int(tile[2]),
                             flush=tile[3:] == ('flush',))
    if tile[0] == 'presplit':
        from bench.kernelbench.l2.gemm import wgmma
        return wgmma.route(problem.build(*dims, tile=tuple(problem.tile)), int(tile[1]))
    if tile[0] == 'inkernel':     # ('inkernel', slices, grid): the split-K in-kernel pre-split route (inkernel.py)
        from bench.kernelbench.l2.gemm import inkernel
        if len(tile) not in (3, 4) or (len(tile) == 4 and tile[3] != '2c'):
            raise ValueError(f'an in-kernel tile is (inkernel, slices, grid[, 2c]), not {tile}')
        variant = inkernel.VARIANTS[1] if len(tile) == 4 else inkernel.VARIANTS[0]
        return inkernel.route(problem.build(*dims, tile=tuple(problem.tile)), int(tile[1]), int(tile[2]), variant)
    return problem.build(*dims, tile=tile)


# #1343: the problems whose GroupNorm statistics come from the TF32 GEMM epilogue's moment partials.
PARTIALS = (62, 75)

# The 19 class-A0 problems of #480 and their pinned files.
ALL = {
    9: '9_Matmul_Subtract_Multiply_ReLU.py', 12: '12_Gemm_Multiply_LeakyReLU.py', 14: '14_Gemm_Divide_Sum_Scaling.py',
    18: '18_Matmul_Sum_Max_AvgPool_LogSumExp_LogSumExp.py', 28: '28_BMM_InstanceNorm_Sum_ResidualAdd_Multiply.py',
    30: '30_Gemm_GroupNorm_Hardtanh.py', 33: '33_Gemm_Scale_BatchNorm.py', 39: '39_Gemm_Scale_BatchNorm.py',
    40: '40_Matmul_Scaling_ResidualAdd.py', 53: '53_Gemm_Scaling_Hardtanh_GELU.py', 55: '55_Matmul_MaxPool_Sum_Scale.py',
    62: '62_Matmul_GroupNorm_LeakyReLU_Sum.py', 63: '63_Gemm_ReLU_Divide.py', 68: '68_Matmul_Min_Subtract.py',
    75: '75_Gemm_GroupNorm_Min_BiasAdd.py', 76: '76_Gemm_Add_ReLU.py', 80: '80_Gemm_Max_Subtract_GELU.py',
    84: '84_Gemm_BatchNorm_Scaling_Softmax.py', 86: '86_Matmul_Divide_GELU.py',
}


def p9(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('sub', 2.0), ('mul', 1.5), ('relu',)], tile=tile)


def p12(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('mul', 2.0), ('leaky', 0.1)], tile=tile)


def p40(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('scaled_residual', 0.5)], tile=tile)


def p53(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('mul', 0.5), ('hardtanh', -2.0, 2.0), ('gelu',)], tile=tile)


def p63(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('relu',), ('div', 2.0)], tile=tile)


def p68(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('minimum_first', 'constant'), ('sub_first', 'constant')], tile=tile,
                       extra=[('constant', 1, 'parameter')])


def p76(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('relu',)], tile=tile)


def p86(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('div', 10.0), ('gelu',)], tile=tile)


def torch_row_sum(m, n, k, pre, final, *, bias=True, tile=TILE, pair=False):
    """GEMM, then a row sum in the order of PyTorch's CUDA reduction of a contiguous row of ``w`` FP32 values
    (`Reduce.cuh`, torch 2.11): blocks of 32 x 16 threads, one row per block; thread ``(x, y)`` keeps four
    accumulators over the vectors ``x + 32y + 512t`` (``t < w/2048``) from +0; then ``((a0 + a1) + a2) + a3`` per
    thread, the shuffle tree over the 32 lanes (offsets 16 to 1) and the shared-memory tree over the 16 warps
    (offsets 8 to 1). It is the configuration PyTorch selects for the rows here (8192 and 16384 values), checked
    by bitwise equality with eager. The small fixtures, whose rows are shorter than 8192 values, use
    ``warps = width / 256`` warps per row with the same generators.

    Stages: a partial fold with the ``128 * warps`` per-thread accumulators of each row, ``acc[128y + 4x + i] =
    sum_t v[128*warps*t + 128y + 4x + i]``; a `loop.warp_fold_tree` stage with ``warps`` outputs per row (the lane
    combine and the lane tree of each warp); a flat stage with the warp tree and the epilogue."""
    width = n // 2 if pair else n
    warps = 16 if width >= 8192 else max(1, width // 256)
    group = 128 * warps
    if width % group:
        raise ValueError('the PyTorch row order needs whole steps of the 32 x warps threads')
    allocations = base_allocations(m, n, k, bias) + [('threads', m * group, 'workspace'),
                                                     ('warps', m * warps, 'workspace'), ('out', m, 'output')]
    partial = make_fold('partial', m, J=group, K=width // group, P=width, Q=1, S=group,
                        reader=('chain', linear(bias) + pre, n), combine='sum', epilogue=('plain',), rows=m, n=n,
                        pair=pair, outputs=('threads',), out_words=m * group)
    generated = S.warp_tree_source('lanes', m, 'threads', 128, 'warps', outputs=warps)
    lanes = stage_from('lanes', 'fold', generated, ['warps'], [('lanes_rows', 0, m)],
                       lambda site: [('loop.warp_fold_tree', [], [32, warps], [])],
                       ('warp_tree', 'threads', 128, 'warps', warps, 4, ('plain',)))
    generated = S.tree_source('warps_tree', m, 'warps', warps, 'out', final)
    tree = stage_from('warps_tree', 'flat', generated, ['out'], [('tree_rows', 0, m)],
                      lambda site: flat_plan(site, max(1, -(-m // 128)), 128, vectorize=False),
                      ('tree', 'warps', warps, 'out', final))
    stages = [gemm_stage(m, n, k, tile), fold_stage(partial, grid=m, block=min(group, 512)), lanes, tree]
    return Chain(allocations, gemm_scalars(m, n, k) + [('partial_outer', m), ('lanes_rows', m), ('tree_rows', m)],
                 stages, 'out')


def p14(m, n, k, tile=TILE):
    return torch_row_sum(m, n, k, [('div', 2.0)], ('scale', 1.5), bias=False, tile=tile)


def p18(m, n, k, tile=TILE):
    return torch_row_sum(m, n, k, [], ('plain',), tile=tile)


def p55(m, n, k, tile=TILE):
    return torch_row_sum(m, n, k, [], ('scale', 0.5), tile=tile, pair=True)


def p80(m, n, k, tile=TILE):
    return row_reduction(m, n, k, [], 'max', None, tile=tile, final=('gelu_of_centered',))


# Class A1 (#485): a sigmoid after the exact GEMM, the stable sigmoid of `stages.emit_sigmoid`. The row sum of #56 is
# the two-level sequential fold of `row_reduction` (a sum of positive values; its proved bound composes two folds).

def p56(m, n, k, tile=TILE):
    return row_reduction(m, n, k, [('sigmoid',)], 'sum', None, tile=tile)


def p59(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('swish',), ('mul', 2.0)], tile=tile)


def p70(m, n, k, tile=TILE):
    return elementwise(m, n, k, [('sigmoid_residual', 2.0)], tile=tile)


def p51(m, n, k, tile=TILE, tile_rows=32):
    """GEMM; per row, GELU of the mean of ``v - subtract[c]`` (two-level sum: 256 packets, then the row; the
    logsumexp over one value is the identity in the reals and PyTorch computes it exactly as ``v + log(1)``);
    then ``x[i] + g[row]`` at every element (the residual add of the original input, ``n = k``)."""
    if n != k:
        raise ValueError('the residual reads the input at the GEMM output index')
    J, K = row_partials(m, n, min(256, max(1, n // 4)))
    allocations = base_allocations(m, n, k) + [('subtract', n, 'parameter'), ('partial', m * J, 'workspace'),
                                               ('g', m, 'workspace'), ('out', m * n, 'output')]
    partial = make_fold('partial', m, J=J, K=K, P=n, Q=1, S=J, reader=('chain', linear() + [('sub_col', 'subtract')], n),
                        combine='sum', epilogue=('plain',), rows=m, n=n, outputs=('partial',), out_words=m * J)
    tile_rows = min(tile_rows, m)
    final = make_fold('final', m // tile_rows, J=tile_rows, K=J, P=tile_rows * J, Q=J, S=1,
                      reader=('views', [('partial', m * J)]), combine='sum', epilogue=('mean_gelu', n), rows=m, n=n,
                      outputs=('g',), out_words=m)
    stages = [gemm_stage(m, n, k, tile), fold_stage(partial, block=J), fold_stage(final, block=tile_rows),
              flat_stage('residual', m, n, [('load', 'x'), ('add_row', 'g', n)], 'out', 'count')]
    scalars = gemm_scalars(m, n, k) + [('partial_outer', m), ('final_outer', m // tile_rows), ('count', m * n)]
    return Chain(allocations, scalars, stages, 'out')


def p98(m, n, k, tile=TILE, pool=16, tile_rows=32):
    """GEMM; per row and pooled position, GELU(mean of 16 consecutive biased GEMM words) * 2; the row max."""
    width = n // pool
    allocations = base_allocations(m, n, k) + [('pooled', m * width, 'workspace'), ('out', m, 'output')]
    pooled = make_fold('pool', m, J=width, K=pool, P=n, Q=pool, S=1, reader=('chain', linear(), n), combine='sum',
                       epilogue=('mean_gelu_scale', pool, 2.0), rows=m, n=n, outputs=('pooled',), out_words=m * width)
    tile_rows = min(tile_rows, m)
    rowmax = make_fold('rowmax', m // tile_rows, J=tile_rows, K=width, P=tile_rows * width, Q=width, S=1,
                       reader=('views', [('pooled', m * width)]), combine='max', epilogue=('plain',), rows=m, n=n,
                       outputs=('out',), out_words=m)
    stages = [gemm_stage(m, n, k, tile), fold_stage(pooled, block=min(width, 512)), fold_stage(rowmax, block=tile_rows)]
    return Chain(allocations, gemm_scalars(m, n, k) + [('pool_outer', m), ('rowmax_outer', m // tile_rows)],
                 stages, 'out')


# GEMM + BatchNorm chains (#495): the #33 BatchNorm pipeline (two-pass column statistics) with the epilogue after
# the affine map. Their proved bounds are bench/problems/kernelbench_l2_bn_gemm/ChainPolicy.v.

def p41(m, n, k, tile=TILE):
    """BatchNorm1d (training), GELU (declared erf), ReLU."""
    return batch_norm(m, n, k, [], tile=tile, post=[('gelu',), ('relu',)])


def p97(m, n, k, tile=TILE, divide_value=1.0):
    """BatchNorm1d (training), ``+ bias`` (one element), ``/ divide_value``, ``x * sigmoid(x)`` (stable sigmoid)."""
    return batch_norm(m, n, k, [], tile=tile, post=[('add_first', 'bias2'), ('div', divide_value), ('swish',)],
                      extra_params=[('bias2', 1, 'parameter')])


BN = {'weight': 'gemm.weight', 'bias': 'gemm.bias', 'gamma': 'bn.weight', 'beta': 'bn.bias',
      'running_mean': 'bn.running_mean', 'running_var': 'bn.running_var'}

PROBLEMS = {
    9: Problem(9, '9_Matmul_Subtract_Multiply_ReLU.py', (1024, 8192, 8192), p9,
               {'weight': 'linear.weight', 'bias': 'linear.bias'}),
    12: Problem(12, '12_Gemm_Multiply_LeakyReLU.py', (1024, 8192, 8192), p12,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias'}),
    14: Problem(14, '14_Gemm_Divide_Sum_Scaling.py', (1024, 8192, 8192), p14, {'weight': 'weight'}, small=(16, 512, 8)),
    18: Problem(18, '18_Matmul_Sum_Max_AvgPool_LogSumExp_LogSumExp.py', (1024, 8192, 8192), p18, small=(16, 512, 8), parameters=
                {'weight': 'linear.weight', 'bias': 'linear.bias'}),
    40: Problem(40, '40_Matmul_Scaling_ResidualAdd.py', (16384, 4096, 4096), p40,
                {'weight': 'matmul.weight', 'bias': 'matmul.bias'}),
    53: Problem(53, '53_Gemm_Scaling_Hardtanh_GELU.py', (2048, 8192, 8192), p53, tile=(64, 128, 8, 32, 64, 4, 2), parameters=
                {'weight': 'gemm.weight', 'bias': 'gemm.bias'}),
    55: Problem(55, '55_Matmul_MaxPool_Sum_Scale.py', (128, 32768, 32768), p55, tile=(64, 128, 8, 32, 64, 4, 2), small=(16, 512, 8), parameters=
                {'weight': 'matmul.weight', 'bias': 'matmul.bias'}),
    63: Problem(63, '63_Gemm_ReLU_Divide.py', (1024, 8192, 8192), p63,
                {'weight': 'linear.weight', 'bias': 'linear.bias'}),
    68: Problem(68, '68_Matmul_Min_Subtract.py', (128, 16384, 16384), p68, tile=(64, 64, 8, 32, 32, 4, 4), parameters=
                {'weight': 'linear.weight', 'bias': 'linear.bias', 'constant': 'constant'}),
    76: Problem(76, '76_Gemm_Add_ReLU.py', (1024, 8192, 8192), p76, {'weight': 'gemm.weight', 'bias': 'bias'}),
    80: Problem(80, '80_Gemm_Max_Subtract_GELU.py', (1024, 8192, 8192), p80,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias'}),
    28: Problem(28, '28_BMM_InstanceNorm_Sum_ResidualAdd_Multiply.py', (1024, 8192, 8192), p28,
                {'weight': 'bmm.weight', 'bias': 'bmm.bias'}, model_inputs=('x', 'y')),
    30: Problem(30, '30_Gemm_GroupNorm_Hardtanh.py', (1024, 8192, 8192), p30,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias', 'gamma': 'group_norm.weight',
                 'beta': 'group_norm.bias'}, small=(16, 64, 8)),
    33: Problem(33, '33_Gemm_Scale_BatchNorm.py', (1024, 8192, 8192), p33, dict(BN, scale='scale')),
    39: Problem(39, '39_Gemm_Scale_BatchNorm.py', (16384, 4096, 4096), p33, dict(BN, scale='scale')),
    62: Problem(62, '62_Matmul_GroupNorm_LeakyReLU_Sum.py', (1024, 8192, 8192), p62,
                {'weight': 'fc.weight', 'bias': 'fc.bias', 'gamma': 'gn.weight', 'beta': 'gn.bias'}),
    75: Problem(75, '75_Gemm_GroupNorm_Min_BiasAdd.py', (1024, 8192, 8192), p75,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias', 'gamma': 'group_norm.weight',
                 'beta': 'group_norm.bias', 'bias2': 'bias'}),
    84: Problem(84, '84_Gemm_BatchNorm_Scaling_Softmax.py', (1024, 8192, 8192), p84, dict(BN, scale='scale'),
                certificate='archive.bench_problems.kernelbench_l2_lse_gemm.certificate:certify'),  # end to end (#498)
    86: Problem(86, '86_Matmul_Divide_GELU.py', (1024, 8192, 8192), p86,
                {'weight': 'linear.weight', 'bias': 'linear.bias'}),
    # Class A1 (#485).
    56: Problem(56, '56_Matmul_Sigmoid_Sum.py', (128, 32768, 32768), p56, tile=(64, 128, 8, 32, 64, 4, 2),
                small=(16, 512, 8), parameters={'weight': 'linear.weight', 'bias': 'linear.bias'},
                certificate='archive.bench_problems.kernelbench_l2_sigmoid_gemm.certificate:c56'),
    59: Problem(59, '59_Matmul_Swish_Scaling.py', (128, 32768, 32768), p59, tile=(64, 128, 8, 32, 64, 4, 2),
                parameters={'weight': 'matmul.weight', 'bias': 'matmul.bias'}, certificate='archive.bench_problems.kernelbench_l2_sigmoid_gemm.certificate:c59'),
    70: Problem(70, '70_Gemm_Sigmoid_Scaling_ResidualAdd.py', (1024, 8192, 8192), p70,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias'}, certificate='archive.bench_problems.kernelbench_l2_sigmoid_gemm.certificate:c70'),
    51: Problem(51, '51_Gemm_Subtract_GlobalAvgPool_LogSumExp_GELU_ResidualAdd.py', (2048, 8192, 8192), p51,
                tile=(64, 128, 8, 32, 64, 4, 2), small=(16, 32, 32), parameters=
                {'weight': 'gemm.weight', 'bias': 'gemm.bias', 'subtract': 'subtract'},
                certificate='archive.bench_problems.kernelbench_l2_gelu_gemm.certificate:c51'),
    # GEMM + BatchNorm chains (#495).
    41: Problem(41, '41_Gemm_BatchNorm_GELU_ReLU.py', (16384, 4096, 4096), p41,
                {'weight': 'gemm.weight', 'bias': 'gemm.bias', 'gamma': 'batch_norm.weight', 'beta': 'batch_norm.bias',
                 'running_mean': 'batch_norm.running_mean', 'running_var': 'batch_norm.running_var'},
                certificate='archive.bench_problems.kernelbench_l2_bn_gemm.certificate:c41'),
    97: Problem(97, '97_Matmul_BatchNorm_BiasAdd_Divide_Swish.py', (1024, 8192, 8192), p97,
                {'weight': 'matmul.weight', 'bias': 'matmul.bias', 'gamma': 'bn.weight', 'beta': 'bn.bias',
                 'running_mean': 'bn.running_mean', 'running_var': 'bn.running_var', 'bias2': 'bias'},
                certificate='archive.bench_problems.kernelbench_l2_bn_gemm.certificate:c97'),
    98: Problem(98, '98_Matmul_AvgPool_GELU_Scale_Max.py', (1024, 8192, 8192), p98,
                {'weight': 'matmul.weight', 'bias': 'matmul.bias'},
                certificate='archive.bench_problems.kernelbench_l2_gelu_gemm.certificate:c98'),
    # #489: class D, softmax / logsumexp after an approximate stage
    99: Problem(99, '99_Matmul_GELU_Softmax.py', (1024, 8192, 8192), p99,
                {'weight': 'linear.weight', 'bias': 'linear.bias'},
                certificate='archive.bench_problems.kernelbench_l2_softmax.certificate:certify'),
    45: Problem(45, '45_Gemm_Sigmoid_LogSumExp.py', (16384, 1024, 2048), p45,
                {'weight': 'linear1.weight', 'bias': 'linear1.bias', 'weight2': 'linear2.weight',
                 'bias2': 'linear2.bias'}, certificate='archive.bench_problems.kernelbench_l2_softmax.certificate:certify'),
    # #498: the logsumexp lemmas applied to GEMM chains
    22: Problem(22, '22_Matmul_Scale_ResidualAdd_Clamp_LogSumExp_Mish.py', (1024, 8192, 8192), p22,
                {'weight': 'matmul.weight', 'bias': 'matmul.bias'},
                certificate='archive.bench_problems.kernelbench_l2_lse_gemm.certificate:certify'),
    64: Problem(64, '64_Gemm_LogSumExp_LeakyReLU_LeakyReLU_GELU_GELU.py', (1024, 8192, 8192), p64,
                {'weight': 'linear.weight', 'bias': 'linear.bias'},
                certificate='archive.bench_problems.kernelbench_l2_lse_gemm.certificate:certify'),
}
