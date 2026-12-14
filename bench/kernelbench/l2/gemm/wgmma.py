"""The pre-split split-TF32 wgmma GEMM in a Level 2 GEMM chain on h100@v0 (study/compiler_requests/h100-l2-gemm-fp32).

`route(chain, grid)` replaces every exact ordered GEMM stage `C = X W^T` of a chain (problems.py: X row-major
[M, K], the Linear weight W stored [N, K]) by the three stages of the L1 pre-split pipeline
(kernelbench_tf32_wgmma/presplit_pipeline.py, #798/#853/#855), bound to the chain's shared caller:

  <gemm>_split_x  exact (`bitwise/v1`): presplit.py layout 'a' over X, writes the workspace <gemm>_wx (2*M*Kp words);
  <gemm>_split_w  exact: layout 'tn' over W (W [N, K] is K-major, the TN B), writes <gemm>_ww (2*N*Kp words);
  <gemm>          budget: the pre-split GEMM source (presplit_gemm.py) under `a100-tf32-mma/v1` with
                  `contraction.tf32_wgmma [grid] ["presplit"]`, reading the two workspaces through TMA
                  (producers: the two pre-split stages) and writing the chain's own GEMM workspace C.

Both pre-split stages are the wide pre-pass (`loop.parallelize`, then `loop.vectorize [8]`) with their word count
bound to the literal 2*R*Kp. The GEMM's rows, columns and term count are the chain's caller scalars (<gemm>_rows,
the fixed <gemm>_columns = N, <gemm>_k): every shared-caller argument must be bound by some stage. Every later stage is the chain's unchanged exact stage: it reads the
same C words it read before, whatever relation bounds them. The pipeline is the mixed-pipeline check of the L1
pre-split pipeline (Tf32PipelineStage.source_mixed_pipeline_bound_check_sound_*): the pre-split stages bitwise, the
GEMM's relation `presplit-tf32-wgmma-output-budget/v1` (every published word within `wx_output_budget` of the
split chain over the W words, under the profile premise `wgmma_tf32_numerical_conformance`), the later stages
bitwise over the GEMM's words. No compiler, printer or proof change: the stages are the L1 pipeline's, at the
chain's shapes.

Served shapes: K a multiple of 16 (no lead, no K padding: Kp = K, the wide pre-pass reads X[q] directly) and
K <= 10240 (`wsp_depth_limit`, emit/WgmmaPresplitGemmPrinter.v). The Level 2 GEMMs it serves: #39, #40, #41
(16384 x 4096 x 4096), #45 (16384 x 4096 x 2048, then 16384 x 1024 x 4096), #51, #53 (2048 x 8192 x 8192). #56
and #59 (K = 32768) and #68 (K = 16384) are refused: past the depth limit, and their 4 GiB / 1 GiB weights make
the pre-pass alone cost more than cuBLAS's whole GEMM (the README's model).

Numerical class. The split chain keeps the products hi*hi, hi*lo and lo*hi of the TF32 halves of each FP32 operand
(each exact in FP32), so it is an FP32-class GEMM: on L1 #2 (K = 8192) it ran 0.016 of the evaluator tolerance from
FP64 against FP32 cuBLAS's 0.062. The proved budget is a priori (it scales with sum |x w|), so the acceptance is the
model gate against PyTorch in the same class (`model_tier`): every output, and the BatchNorm running statistics,
allclose to eager FP32 and warmed compile FP32 at 1e-4 (tight) or 1e-2 (loose, flagged).
"""
from __future__ import annotations

import math

from bench.kernelbench.l2.gemm.chain import Chain, Stage
from bench.kernelbench.l1.gemm.tf32_wgmma import presplit as P
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit_gemm import PresplitGemmShape

POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_wgmma'
STRINGS = ['presplit']
RELATION = 'presplit-tf32-wgmma-output-budget/v1'
MARKER = b'nvvm.wgmma.mma_async'
WGMMA_PER_CHUNK = 12            # m64n160k8 per 32-term chunk: (lo, hi), (hi, lo), (hi, hi) per k8 slice
DEPTH_LIMIT = 10240             # wsp_depth_limit
WIDTH = 8                       # the wide pre-pass
GRID = 114                      # one block per SM of the H100 PCIe (222,384 B of dynamic shared memory)
TILE_M, TILE_N = 128, 160       # the pre-split GEMM's block tile (analyses/wgmma/WgmmaPresplitPlan.v)
ATOL = RTOL = 1e-4
TIERS = (('tight', 1.0), ('loose', 100.0))   # 1e-4 and 1e-2 (both atol and rtol scale by 100)


def served(m, n, k):
    """Why the pre-split route does not serve an M x N x K GEMM stage, or None."""
    if k % P.CHUNK:
        return f'K = {k} is not a multiple of {P.CHUNK} (the route takes no lead and no K padding)'
    if k > DEPTH_LIMIT:
        return f'K = {k} exceeds the pre-split depth limit {DEPTH_LIMIT}'
    if n % 2:
        return 'N must be even (the paired epilogue stores)'
    return None


def gemm_stages(stage, grid=GRID, width=WIDTH):
    """The pre-split stages of one exact GEMM stage of a chain, and the two workspace allocations."""
    if stage.kind != 'gemm' or stage.spec[0] != 'gemm' or getattr(stage, 'policy', 'exact') != 'exact':
        raise ValueError(f'stage {stage.name} is not an exact ordered GEMM stage')
    layout = stage.layout
    m, n, k = layout.m, layout.n, layout.k
    if not layout.b_transposed or getattr(layout, 'a_transposed', False) or getattr(layout, 'batch_rows', 0):
        raise ValueError('the route serves X [M, K] W^T with W stored [N, K]')
    reason = served(m, n, k)
    if reason:
        raise ValueError(reason)
    _, x, w, c = stage.spec
    rows, columns, depth = (s[0] for s in stage.scalars)
    wx, ww = stage.name + '_wx', stage.name + '_ww'
    sx, sw = P.Presplit(m, k, 'a', 0, width=width), P.Presplit(n, k, 'tn', 0, width=width)
    if not (sx.direct and sw.direct):
        raise ValueError('the wide pre-pass must read its operand directly')
    split_stages = []
    for name, operand, workspace, split in ((stage.name + '_split_x', x, wx, sx), (stage.name + '_split_w', w, ww, sw)):
        s = Stage(name, 'presplit', split.source(), split.site, [(operand, True, False), (workspace, False, True)],
                  [(split.workspace, split.workspace, split.workspace)],
                  [(pass_, sites, integers, []) for pass_, sites, integers in split.schedules()])
        s.fixed_contract = split.contract()
        s.spec = ('presplit', operand, workspace, split)
        s.split = split
        split_stages.append(s)
    shape = PresplitGemmShape(m, n, k)
    g = Stage(stage.name, 'gemm', shape.source(), 0, [(wx, True, False), (ww, True, False), (c, False, True)],
              [(rows, 0, m), (columns, n, n), (depth, 0, k)], [(PASS, [], [int(grid)], list(STRINGS))])
    g.fixed_contract = shape.contract()
    g.layout = layout              # the M x N x K of the chain's GEMM (oracle.run_stage reads it)
    g.presplit = shape
    g.spec = ('gemm', x, w, c)     # the operands of the split chain (the checks read X and W)
    g.policy = POLICY
    g.marker = MARKER
    return split_stages, g, [(wx, sx.workspace, 'workspace'), (ww, sw.workspace, 'workspace')]


def route(chain, grid=GRID, width=WIDTH):
    """The chain with every GEMM stage on the pre-split wgmma pipeline; every other stage, allocation and scalar
    unchanged (the workspaces are added after the chain's allocations)."""
    stages, allocations = [], list(chain.allocations)
    for stage in chain.stages:
        if stage.kind != 'gemm':
            stages.append(stage)
            continue
        split_stages, g, added = gemm_stages(stage, grid, width)
        first = len(stages)
        g.declaration = {'producers': [{'stage': first}, {'stage': first + 1}, None, None, None, None]}
        stages += split_stages + [g]
        allocations += added
    routed = Chain(allocations, chain.scalars, stages, chain.output)
    routed.tile = ('presplit', int(grid))
    return routed


def gemm_stage_indices(chain):
    return [i for i, s in enumerate(chain.stages) if s.kind == 'gemm']


# ------------------------------------------------------------------------------------------------ model gate
def tier(error):
    """The tightest tier whose tolerance holds an error measured over the 1e-4 tolerance; None when none does."""
    if error is None or not math.isfinite(error):
        return None
    return next((name for name, limit in TIERS if error <= limit), None)


def model_tier(errors):
    """The model gate (same-class references): the tier of the worst error over `errors` (each over the 1e-4
    tolerance: the outputs against eager FP32 and compile FP32, the running statistics against eager FP32)."""
    values = [e for e in errors.values() if e is not None]
    if len(values) != len(errors):
        return None
    return tier(max(values)) if values else None


# ------------------------------------------------------------------------------------------------ device checks
def rna(torch, x):
    bits = x.contiguous().view(torch.int32)
    nan = (bits & 0x7FFFFFFF) > 0x7F800000
    rounded = (bits + 0x1000) & -8192
    return torch.where(nan, torch.full_like(bits, 0x7FC00000), rounded).view(torch.float32)


def split(torch, x):
    hi = rna(torch, x)
    return hi, rna(torch, x - hi)


def workspace_check(torch, data, stage, chunk=1 << 13):
    """Every W word of one pre-split stage against the pre-split model, on the device."""
    _, operand, workspace, s = stage.spec
    x = data[operand].view(s.rows, s.depth)
    planes = data[workspace].view(torch.int32).view(2, s.rows, s.pitch)
    mismatches = 0
    for start in range(0, s.rows, chunk):
        hi, lo = split(torch, x[start:start + chunk])
        mismatches += int((planes[0, start:start + hi.shape[0]] != hi.view(torch.int32)).sum().item())
        mismatches += int((planes[1, start:start + hi.shape[0]] != lo.view(torch.int32)).sum().item())
    return {'stage': stage.name, 'words': 2 * s.rows * s.pitch, 'mismatches': mismatches}


def envelope_check(torch, data, stage, rows, chunk=1024):
    """Every published GEMM word against an FP64 consequence of the proved relation (kernelbench_tf32_wgmma/gemm.py
    `bound`): |native - ideal| <= bound(norm, K, 3), ideal and norm the exact sum and the magnitude sum of the kept
    products (hi hi, hi lo, lo hi), each exact in FP64; and the error against the FP64 product of X and W."""
    from bench.kernelbench.l1.gemm.tf32_wgmma.gemm import bound
    _, x, w, c = stage.spec
    m, n, k = stage.layout.m, stage.layout.n, stage.layout.k
    a, b = data[x].view(m, k), data[w].view(n, k)
    bh, bl = (t.double() for t in split(torch, b))
    bf = b.double()
    out = data[c].view(m, n)
    worst = {'max_error_over_bound': 0.0, 'max_abs_error_vs_ideal': 0.0, 'max_abs_error_vs_fp64': 0.0,
             'max_ratio_fp64_to_allclose_bound': 0.0, 'all_finite': True}
    for start in range(0, rows, chunk):
        ah, al = (t.double() for t in split(torch, a[start:min(rows, start + chunk)]))
        ideal = ah @ bh.t() + ah @ bl.t() + al @ bh.t()
        norm = ah.abs() @ bh.abs().t() + ah.abs() @ bl.abs().t() + al.abs() @ bh.abs().t()
        got32 = out[start:start + ah.shape[0]]
        worst['all_finite'] &= bool(torch.isfinite(got32).all())
        got = got32.double()
        error = (got - ideal).abs()
        worst['max_error_over_bound'] = max(worst['max_error_over_bound'], (error / bound(norm, k, 3)).max().item())
        worst['max_abs_error_vs_ideal'] = max(worst['max_abs_error_vs_ideal'], error.max().item())
        del ah, al, ideal, norm, error
        exact = a[start:start + got.shape[0]].double() @ bf.t()
        d = (got - exact).abs()
        worst['max_abs_error_vs_fp64'] = max(worst['max_abs_error_vs_fp64'], d.max().item())
        worst['max_ratio_fp64_to_allclose_bound'] = max(worst['max_ratio_fp64_to_allclose_bound'],
                                                         (d / (ATOL + RTOL * exact.abs())).max().item())
        del exact, got, d
    worst.update(stage=stage.name, rows=rows, within_bound=worst['all_finite'] and worst['max_error_over_bound'] <= 1.0,
                 relation=RELATION + ': FP64 consequence |native - ideal(kept TF32 products)| <= 2 * source chain '
                                     'budget + promoted wgmma envelope (kernelbench_tf32_wgmma/gemm.py bound)')
    return worst


def error_over_tolerance(torch, reference, candidate, chunk=1 << 24):
    """max |candidate - reference| / (1e-4 + 1e-4 |reference|) (the evaluator orientation), and allclose."""
    r, c = reference.reshape(-1), candidate.reshape(-1)
    worst, nonfinite = 0.0, False
    for start in range(0, r.numel(), chunk):
        rd, cd = r[start:start + chunk].double(), c[start:start + chunk].double()
        same = (rd == cd) | (torch.isnan(rd) & torch.isnan(cd))
        nonfinite |= bool((~torch.isfinite(cd) & ~same).any())
        d = torch.where(same, torch.zeros_like(rd), (cd - rd).abs())
        worst = max(worst, (d / (ATOL + RTOL * rd.abs())).max().item())
    return float('inf') if nonfinite else worst


# ------------------------------------------------------------------------------------------------ the wide GEMM route
# One-product single-TF32 wgmma GEMM (`contraction.tf32_wgmma [grid] ["wide"]`, chain.py `('wide', grid)`): no pre-pass,
# no workspace. Its relation `tf32-wgmma-wide-output-budget/v1` is the declared single-TF32 chain within the wide-kernel
# budget (Tf32PipelineStage.ww_mixed_stage_sound); the later stages are bitwise over the GEMM's words.
WIDE_RELATION = 'tf32-wgmma-wide-output-budget/v1'
WIDE_NT = 256                   # the wide block tile is 128 x 256, 384 threads (TMA producer + two consumers)
WIDE_THREADS = 384


def wide_envelope_check(torch, data, stage, rows):
    """Every published GEMM word of a wide stage against the FP64 consequence of its proved relation."""
    from bench.kernelbench.l2.common import tf32_route
    _, x, w, c = stage.spec
    m, n, k = stage.layout.m, stage.layout.n, stage.layout.k
    return tf32_route.envelope(torch, data[x].view(m, k)[:rows], data[w].view(n, k), data[c].view(m, n)[:rows], k,
                               name=stage.name)
