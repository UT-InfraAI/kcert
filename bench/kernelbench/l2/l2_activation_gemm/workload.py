"""L2 #29/#81/#95: registered linear contraction and activation chains."""
from types import SimpleNamespace
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec
from bench.kernelbench.l2.gemm import problems as P

BATCH, N, K = 1024, 8192, 8192
TILE = (128, 128, 16, 32, 64, 4, 2)
LINEAR_MODULES = {29: 'linear', 81: 'gemm', 95: 'matmul'}
OPS = {29: [('mish',), ('mish',)],
       81: [('swish',), ('div', 2.), ('hardtanh', -1., 1.), ('tanh',), ('hardtanh', -1., 1.)],
       95: [('add_col', 'add_value'), ('swish',), ('tanh',), ('gelu',), ('hardtanh', -1., 1.)]}


def elementwise_chain(problem, batch, n, k, *, tile=TILE):
    extra = [('add_value', n, 'parameter')] if problem == 95 else ()
    return P.elementwise(batch, n, k, OPS[problem], tile=tile, extra=extra)


def spec(problem=29, batch=BATCH, n=N, k=K, *, tile=TILE, split_grid=216, block=256, epilogue_grid=0, presplit_grid=0,
         tf32_grid=0, wide_grid=0, direct=False):
    if problem not in OPS:
        raise ValueError(problem)
    if presplit_grid or tf32_grid:
        split_grid = 0
    if wide_grid:
        # h100@v0: the one-product single-TF32 wgmma GEMM (kernelbench_l2_common/tf32_route.py) in place of the contraction
        if presplit_grid or tf32_grid:
            raise ValueError('--tf32-wide excludes --presplit-grid and the a100 --tf32-grid route')
        split_grid = 0
    chain = elementwise_chain(problem, batch, n, k, tile=('wide', wide_grid) if wide_grid else
                              ('split', split_grid) if split_grid else tile)
    if tf32_grid:
        # the single-pass TF32 GEMM (tf32mma.py), a budget stage of the core-checked mixed pipeline; TF32-on cell only
        from bench.kernelbench.l2.gemm import tf32mma
        chain = tf32mma.route(chain, tf32_grid, 1, direct=direct)
    alloc = [Allocation(name, count) for name, count, _ in chain.allocations]
    sizes = {a.name: 4*a.elements for a in alloc}
    old = chain.stages[-1]
    old.plan = [('loop.parallelize', [old.site], [epilogue_grid or min(65535, -(-batch*n//block)), block], [])]
    stages, presplit = [], None
    if presplit_grid:
        # h100@v0: the pre-split wgmma GEMM (kernelbench_l2_gemm/wgmma.py) in place of the contraction, as #37's
        from bench.kernelbench.l2.l2_gemm_groupnorm.workload import presplit_prefix
        stages, workspaces, presplit = presplit_prefix(SimpleNamespace(batches=batch, n=n, k=k), presplit_grid)
        alloc += workspaces
        sizes.update({a.name: 4*a.elements for a in workspaces})
    for old in (chain.stages[1:] if presplit_grid else chain.stages):
        wide = bool(wide_grid) and old.kind == 'gemm'
        stages.append(Stage(old.name, old.source, old.contract(sizes),
                            [v for v, _, _ in old.buffers]+[('scalar', name) for name, _, _ in old.scalars],
                            old.plan, policy=getattr(old, 'policy', 'exact'),
                            producers=getattr(old, 'declaration', {}).get('producers'),
                            marker=b'nvvm.wgmma.mma_async' if wide else None,
                            # zero output rows give an empty GEMM and an unencodable A tensor map
                            skip_if_zero='gemm_rows' if wide else None))
    s = PipelineSpec(alloc, [(name, n if name == 'gemm_columns' else 0) for name, _ in chain.scalars], stages)
    s.full = dict(chain.scalars)
    s.geometry = SimpleNamespace(batches=batch, n=n, k=k)
    s.problem, s.rows_capacity, s.split, s.chain = problem, batch, bool(split_grid), chain
    s.tf32_grid = tf32_grid
    s.presplit, s.presplit_grid = presplit, presplit_grid
    s.wide, s.wide_grid = bool(wide_grid), wide_grid
    s.consistent = lambda v: v['count'] <= v['gemm_rows']*n and v['count'] % n == 0
    return s


def activities(s):
    partial = min(s.geometry.batches, 17)
    return [dict(s.full), dict(s.full, gemm_rows=partial, count=partial*s.geometry.n),
            dict(s.full, gemm_rows=0, gemm_k=0, count=0)]
