"""Split TF32 GEMM, exact Philox dropout and stable row softmax for #66.

With `fp32_tile`, the GEMM is instead the strict ordered FP32 chain (`contraction.ordered_fp32_tiles` with that
tile, as #68 at the same 128 x 16384 x 16384 shape): one exact stage writing `gemm`, no split-K partials. This is
the PyTorch-default-class route of the A100 evaluation cells (study/compiler_requests/a100-eval-cells)."""
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_dropout.philox import A100, LaunchLimits, geometry
from bench.kernelbench.l2.l2_dropout66 import mask
from bench.kernelbench.l2.gemm import problems as P
from bench.kernelbench.l2.gemm.chain import gemm_stage
from bench.kernelbench.l2.l2_gemm_groupnorm.workload import Geometry, splitk_prefix

BATCH, FEATURES = 128, 16384
GRID = 216
FP32_TILE = (64, 64, 8, 32, 32, 4, 4)   # #68's ordered FP32 tile at 128 x 16384 x 16384


def spec(batch=BATCH, n=FEATURES, k=FEATURES, *, slices=4, grid=GRID, word_fixture=False,
         sms=A100.sms, sm_threads=A100.sm_threads, fp32_tile=None, tf32=False, wide_grid=None):
    """`sms` and `sm_threads` are the dropout device's launch limits (philox.device_limits)."""
    if min(batch, n, k, slices) <= 0 or n % 4 or k % slices:
        raise ValueError('the pipeline needs positive whole FP32 dropout quartets and K slices')
    row_tile = min(32, batch)
    if batch % row_tile:
        raise ValueError('softmax requires whole output row tiles')
    limits = LaunchLimits(sms, sm_threads)
    g = Geometry(batch, n, k, 1)
    if fp32_tile is not None and wide_grid or tf32 and wide_grid:
        raise ValueError('--tf32-wide excludes --fp32 and the a100 --tf32-mma route')
    if tf32:
        # the single-pass TF32 split-K partials (tf32mma.py), a budget stage of the core-checked mixed pipeline, then the
        # exact ordered reduce; the TF32-on cell only
        from bench.kernelbench.l2.gemm import tf32mma
        stages, _ = tf32mma.split_stages(gemm_stage(batch, n, k, tuple(P.TILE)), grid, slices, [])
        split = stages[0].spec[4]
    elif wide_grid:
        # h100@v0: the one-product single-TF32 wgmma GEMM (kernelbench_l2_common/tf32_route.py), never split-K
        gemm, split = gemm_stage(batch, n, k, ('wide', int(wide_grid))), None
    elif fp32_tile is None:
        prefix, split = splitk_prefix(g, slices, grid, 256, word_fixture)
    else:
        gemm, split = gemm_stage(batch, n, k, tuple(fp32_tile)), None
    buffers, tail, scalars = P.row_softmax_stages(batch, n, [('load', 'dropped')])
    allocations = [
        Allocation('x', batch * k), Allocation('weight', n * k), Allocation('bias', n),
        Allocation('state', 4), *([Allocation('gemm_partials' if tf32 else 'partials', slices * batch * n)] if split else []),
        Allocation('gemm', batch * n), Allocation('dropped', batch * n), Allocation('out', batch * n),
        *(Allocation(name, words) for name, words, _ in buffers),
    ]
    sizes = {a.name: 4 * a.elements for a in allocations}
    if tf32:
        prefix = [Stage(t.name, t.source, t.fixed_contract,
                        [name for name, _, _ in t.buffers] + [('index', v) if isinstance(v, int) else ('scalar', v)
                                                                for v, _, _ in t.scalars],
                        t.plan, policy=getattr(t, 'policy', 'exact'),
                        producers=getattr(t, 'declaration', {}).get('producers'))
                  for t in stages]
    elif split is None:
        bindings = [name for name, _, _ in gemm.buffers] + [('scalar', name) for name, _, _ in gemm.scalars]
        prefix = [Stage(gemm.name, gemm.source, gemm.contract(sizes), bindings, gemm.plan,
                        policy=getattr(gemm, 'policy', 'exact'),
                        producers=getattr(gemm, 'declaration', {}).get('producers'),
                        marker=b'nvvm.wgmma.mma_async' if wide_grid else None,
                        # zero output rows give an empty GEMM and an unencodable A tensor map
                        skip_if_zero='gemm_rows' if wide_grid else None)]
    softmax = [
        Stage(s.name, s.source, s.contract(sizes),
              [name for name, _, _ in s.buffers] + [('scalar', name) for name, _, _ in s.scalars], s.plan)
        for s in tail
    ]

    def activity(rows):
        partial = {'partial_rows': split.rows if rows else 0} if split else {}
        values = dict(
            gemm_rows=rows, gemm_columns=n, gemm_k=(split.ks if split else k) if rows else 0,
            **partial, dropout_count=rows * n,
            rowmax_partial_outer=rows, rowmax_final_outer=rows // row_tile,
            rowsum_partial_outer=rows, rowsum_final_outer=rows // row_tile, count=rows * n,
        )
        if tf32:
            # the single-pass TF32 partials stage binds its row, column and slice counts as immutable literals
            # (tf32mma.py): the caller carries no scalar for them, and the full activity is the only one
            for name in ('gemm_columns', 'gemm_k', 'partial_rows'):
                values.pop(name)
        return values

    assert set(name for name, _ in scalars) <= activity(batch).keys()
    s = PipelineSpec(allocations, list(activity(0).items()), prefix + [mask.stage(batch * n, columns=n, limits=limits)] + softmax)

    def consistent(values):
        rows = values['gemm_rows']
        return 0 <= rows <= batch and rows % row_tile == 0 and values == activity(rows)

    s.full = activity(batch)
    s.activities = ([s.full] if tf32 else
                    [s.full] + ([activity(row_tile)] if row_tile < batch else []) + [activity(0)])
    s.consistent, s.split_k, s.geometry, s.prefix_stages = consistent, split, g, len(prefix)
    s.wide, s.wide_grid = bool(wide_grid), wide_grid
    s.philox_limits, s.philox_threads = limits, geometry(batch * n, limits)[0]
    return s
