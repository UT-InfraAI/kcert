"""The split-K in-kernel pre-split split-TF32 wgmma GEMM in a Level 2 GEMM chain on h100@v0
(study/compiler_requests/h100-l2-gemm-candidates).

The pre-split route of wgmma.py serves K <= 10240 (`wsp_depth_limit`) and pays a separate pre-pass over X and the
Linear weight W. L2 #68 (128 x 16384 x 16384, a 1 GiB weight), #56 and #59 (128 x 32768 x 32768, 4 GiB) are past
the depth limit, and the pre-pass of their weights alone costs about as much as cuBLAS's whole GEMM. `route(chain,
slices, grid)` replaces every exact GEMM stage `C = X W^T` (X [M, K] row-major, W [N, K]) by two stages, with no
pre-pass and no hi/lo workspace:

  <gemm>_partials  budget: the A100 split-K partial source over the caller's X and W (S = `slices` slices of
                   KS = K / S terms; row q*M + i of the partials P [S*M, N] is the split chain of slice q of output
                   row i: X read as a split-K A, X[i*K + q*KS + k], and W as a slice-batched transposed B,
                   W[q*KS + c*K + k]; the source of kernelbench_l2_gemm_groupnorm/workload.py `LinearSplit`) under
                   `a100-tf32-mma/v1` with `contraction.tf32_wgmma [grid] ["presplit-inkernel"]`, the producers the
                   caller (X and W are caller inputs);
  <gemm>           exact (`bitwise/v1`): the A100 split-K reduce C[i, c] = ((+0 + P[0, i, c]) + P[1, i, c]) + ...,
                   writing the chain's own GEMM workspace C (kernelbench_large_k_matmul/split.py `reduce_source`).

Every later stage, allocation and scalar is unchanged; P is added after the chain's allocations, and the GEMM's
column and depth scalars, which no stage binds any more, are dropped (the partial stage's rows, columns and terms are
literals: every row is active, the in-kernel split-K fast path). Each slice has KS <= 10240 terms, so the stage is
inside the proved depth of the pre-split relation (`wpi_caller_machine_at`: every published P word is the split
chain of its slice or within `wsg_output_budget` of it); the reduce is exact; the pipeline is the mixed-pipeline
check (`Tf32PipelineStage.source_mixed_pipeline_bound_check_sound_*`, the stage theorem `wpi_mixed_stage_sound`).

The slice-batched B reads slice q of row c at K coordinate q*KS of the rank-2 raw map [K, N] (the same as the
split-K A), so its map covers W once (emit/WgmmaPresplitGemmPrinter.v `wpi_bslice`).

Served: KS a multiple of 32 and at most 10240, M a multiple of 128, N and K multiples of 4 (16-byte TMA strides).
"""
from __future__ import annotations

from bench.kernelbench.l2.gemm.chain import Chain, Stage

POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_wgmma'
STRINGS = ['presplit-inkernel']
# #990: the in-kernel form with two converter warpgroups (512 threads), `run.py --inkernel S G --inkernel-2c`
VARIANTS = ('presplit-inkernel', 'presplit-inkernel-2c')
RELATION = 'presplit-tf32-wgmma-output-budget/v1'
REDUCE_RELATION = 'bitwise/v1'
MARKER = b'nvvm.wgmma.mma_async'
CONVERTER = b'kwi_'
CONVERTER_2C = b'%kwi_cidx'     # the converter index of the two-converter variant (#990)
WGMMA_PER_CHUNK = 12
DEPTH_LIMIT = 10240             # wsp_depth_limit
ALIGNMENT = 16
REDUCE_BLOCK = 256
REDUCE_UNROLL = 16              # the A100 reduce schedule (split_schedule.py), applied when S >= 16
REDUCE_SITE = 6                 # the row loop of Split.reduce_source after its six root constants
GRIDS = {'h100-pcie': 114, 'gh200': 132}


def served(m, n, k, slices):
    """Why the split-K in-kernel route does not serve an M x N x K GEMM stage in `slices` slices, or None."""
    if slices < 1 or k % slices:
        return f'{slices} slices do not divide K = {k}'
    ks = k // slices
    if ks % 32:
        return f'a slice of {ks} terms is not a multiple of 32 (the split-K fast path)'
    if ks > DEPTH_LIMIT:
        return f'a slice of {ks} terms exceeds the pre-split depth limit {DEPTH_LIMIT}'
    if m % 128:
        return 'M must be a multiple of 128 (a block tile lies in one slice)'
    if n % 4 or k % 4:
        return 'N and K must be multiples of 4 (16-byte TMA strides)'
    return None


def split_of(m, n, k, slices):
    """The A100 split-K pipeline of the shape with the Linear's transposed weight: its partial source (split body,
    split-K A, slice-batched TN B), its reduce and its contracts."""
    from bench.kernelbench.l1.gemm.split_tf32.splitk import SplitTf32Split

    class LinearSplit(SplitTf32Split):
        """kernelbench_l2_gemm_groupnorm/workload.py `LinearSplit`: a batched row-major A and a slice-batched
        transposed B in the Linear's own layouts."""

        def __post_init__(self):
            if (min(self.m, self.n, self.k, self.slices) < 1 or self.a_transposed or not self.b_transposed or
                    self.k % self.slices):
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

    return LinearSplit(m, n, k, slices, b_transposed=True)


def aligned(contract):
    contract = dict(contract)
    contract['buffers'] = [dict(b, alignment=max(b['alignment'], ALIGNMENT)) for b in contract['buffers']]
    return contract


def reduce_plan(m, n, slices, block=REDUCE_BLOCK):
    plan = []
    if REDUCE_UNROLL <= slices:
        fold = [REDUCE_SITE, 1, 0]
        plan += [('index.narrow_readonly', fold, [32], []), ('loop.unroll_hint', fold, [REDUCE_UNROLL], [])]
    return plan + [('loop.map_output_folds', [REDUCE_SITE], [(m * n + block - 1) // block, block], [])]


def gemm_stages(stage, slices, grid, variant=STRINGS[0]):
    """The partial and reduce stages of one exact GEMM stage of a chain, and the partial allocation. `variant` is the
    in-kernel request string (VARIANTS)."""
    if variant not in VARIANTS:
        raise ValueError(f'unknown in-kernel variant {variant}')
    if stage.kind != 'gemm' or stage.spec[0] != 'gemm' or getattr(stage, 'policy', 'exact') != 'exact':
        raise ValueError(f'stage {stage.name} is not an exact ordered GEMM stage')
    layout = stage.layout
    m, n, k = layout.m, layout.n, layout.k
    if not layout.b_transposed or getattr(layout, 'a_transposed', False) or getattr(layout, 'batch_rows', 0):
        raise ValueError('the route serves X [M, K] W^T with W stored [N, K]')
    reason = served(m, n, k, slices)
    if reason:
        raise ValueError(reason)
    _, x, w, c = stage.spec
    rows = stage.scalars[0][0]
    split = split_of(m, n, k, slices)
    p = stage.name + '_partials'
    g = Stage(p, 'gemm', split.partials_source(), 0, [(x, True, False), (w, True, False), (p, False, True)],
              [(split.rows, 0, split.rows), (n, n, n), (split.ks, 0, split.ks)],
              [(PASS, [], [int(grid)], [variant])])
    g.fixed_contract = aligned(split.partials_contract())
    g.layout = layout
    g.split = split
    g.spec = ('splitk', x, w, p, split)
    g.policy = POLICY
    g.marker = MARKER
    g.declaration = {'producers': ['caller', 'caller', None, None, None, None]}
    r = Stage(stage.name, 'reduce', split.reduce_source(), REDUCE_SITE, [(p, True, False), (c, False, True)],
              [(rows, 0, m)], reduce_plan(m, n, slices))
    r.fixed_contract = split.reduce_contract()
    r.split = split
    r.spec = ('reduce', p, c, split)
    return [g, r], [(p, split.rows * n, 'workspace')]


def route(chain, slices, grid, variant=STRINGS[0]):
    """The chain with every GEMM stage on the split-K in-kernel pipeline; every other stage, allocation and scalar
    unchanged (the partials are added after the chain's allocations; scalars no stage binds are dropped). The tile
    is ('inkernel', slices, grid), with a fourth element '2c' for the two-converter variant (#990)."""
    stages, allocations = [], list(chain.allocations)
    for stage in chain.stages:
        if stage.kind != 'gemm':
            stages.append(stage)
            continue
        added_stages, added = gemm_stages(stage, slices, grid, variant)
        stages += added_stages
        allocations += added
    bound = {name for s in stages for name, _, _ in s.scalars if not isinstance(name, int)}
    scalars = [(name, full) for name, full in chain.scalars if name in bound]
    routed = Chain(allocations, scalars, stages, chain.output)
    routed.tile = ('inkernel', int(slices), int(grid)) + (('2c',) if variant == VARIANTS[1] else ())
    return routed


def partial_stage_indices(chain):
    return [i for i, s in enumerate(chain.stages) if s.kind == 'gemm']


# ------------------------------------------------------------------------------------------------ geometry
def tiles(m, n, slices):
    """Block tiles (128 x 160) of the partial GEMM."""
    return slices * (m // 128) * -(-n // 160)


def rounds(m, n, slices, grid):
    return -(-tiles(m, n, slices) // grid)


def wave_fill(m, n, slices, grid):
    return tiles(m, n, slices) / (rounds(m, n, slices, grid) * grid)


def chunk_periods(m, n, k, slices, grid):
    """The chunk periods of the busiest block: rounds x chunks per tile."""
    return rounds(m, n, slices, grid) * (k // slices) // 32


# ------------------------------------------------------------------------------------------------ device checks
def envelope_check(torch, data, stage, chunk=64):
    """Every published P word against the FP64 consequence of its slice's proved relation
    (kernelbench_tf32_wgmma/gemm.py `bound` over the slice's KS terms), and the slice sums against FP64."""
    from bench.kernelbench.l1.gemm.tf32_wgmma.gemm import bound
    from bench.kernelbench.l2.gemm.wgmma import split, ATOL, RTOL
    _, x, w, p, sk = stage.spec
    m, n, k, s, ks = sk.m, sk.n, sk.k, sk.slices, sk.ks
    a, b = data[x].view(m, k), data[w].view(n, k)
    partials = data[p].view(s, m, n)
    worst = {'max_error_over_bound': 0.0, 'max_abs_error_vs_ideal': 0.0, 'all_finite': True}
    for q in range(s):
        bh, bl = (t.double() for t in split(torch, b[:, q * ks:(q + 1) * ks]))
        for start in range(0, m, chunk):
            ah, al = (t.double() for t in split(torch, a[start:start + chunk, q * ks:(q + 1) * ks]))
            ideal = ah @ bh.t() + ah @ bl.t() + al @ bh.t()
            norm = ah.abs() @ bh.abs().t() + ah.abs() @ bl.abs().t() + al.abs() @ bh.abs().t()
            got32 = partials[q, start:start + ah.shape[0]]
            worst['all_finite'] &= bool(torch.isfinite(got32).all())
            error = (got32.double() - ideal).abs()
            worst['max_error_over_bound'] = max(worst['max_error_over_bound'], (error / bound(norm, ks, 3)).max().item())
            worst['max_abs_error_vs_ideal'] = max(worst['max_abs_error_vs_ideal'], error.max().item())
            del ah, al, ideal, norm, error
        del bh, bl
    total = partials.double().sum(0)
    exact = a.double() @ b.double().t()
    d = (total - exact).abs()
    worst['max_abs_error_vs_fp64'] = d.max().item()
    worst['max_ratio_fp64_to_allclose_bound'] = (d / (ATOL + RTOL * exact.abs())).max().item()
    del total, exact, d
    worst.update(stage=stage.name, slices=s, slice_terms=ks,
                 within_bound=worst['all_finite'] and worst['max_error_over_bound'] <= 1.0,
                 relation=RELATION + ' per slice: FP64 consequence |native - ideal(kept TF32 products)| <= 2 * source '
                                     'chain budget + promoted wgmma envelope (kernelbench_tf32_wgmma/gemm.py bound)')
    return worst


def reduce_check(torch, data, stage):
    """Every C word against the FP32 left-to-right sum of the native partials (the exact reduce)."""
    _, p, c, sk = stage.spec
    partials = data[p].view(sk.slices, sk.m * sk.n)
    acc = torch.zeros(sk.m * sk.n, dtype=torch.float32, device=partials.device)
    for q in range(sk.slices):
        acc = acc + partials[q]
    got = data[c][:sk.m * sk.n]
    same = (got.view(torch.int32) == acc.view(torch.int32)) | (torch.isnan(got) & torch.isnan(acc))
    return {'stage': stage.name, 'words': got.numel(), 'mismatches': int((~same).sum().item())}

