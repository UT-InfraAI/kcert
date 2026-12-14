"""The single-pass TF32 GEMM (`contraction.tf32_mma_gemm`) in a Level 2 GEMM chain on the A100: the TF32-on route of
the A100 evaluation cells (study/compiler_requests/a100-eval-cells).

An opt-in route, used only with the TF32-on torch baseline (`--torch-tf32`): the ordered strict-FP32 chains and the
split-TF32 (3xTF32) chains stay the PyTorch-default-class routes. `route(chain, grid, slices)` replaces every exact
GEMM stage `C = X W^T` (X [M, K] row-major, W [N, K]) of a chain by the budget stage of the pass in an
`a100-tf32-mma/v1` session:

  slices == 1   one stage over the caller's X and W writing the chain's own GEMM workspace C: the single-TF32 source
                of kernelbench_tf32_wgmma (`Tf32Shape`, B transposed), `contraction.tf32_mma_gemm [grid]`;
  slices  > 1   <gemm>_partials, the batched split-K partials source of kernelbench_tf32_mma_gemm/splitk_workload.py
                (`Tf32SplitK`; row q*M + i of the [S*M, N] workspace is the chain of slice q of output row i), then
                <gemm>, the exact ordered A100 reduce C[i, c] = ((+0 + P[0, i, c]) + P[1, i, c]) + ... (the reduce of
                the split-K pipelines, bitwise/v1).

  partials      (#1343, slices == 1, a GEMM stage marked by problems.partials_of) one stage writing C = gemm + bias and
                the shifted GroupNorm moments P of every (row, group of W columns): the two-nest source of
                kernelbench_tf32_mma_gemm/epilogue_workload.py (`Tf32PartialsShape`), `contraction.tf32_mma_gemm_epilogue
                [grid, W]`, a two-output budget stage (`PipelineTf32PartialsPolicy`, relation
                `tf32-mma-gemm-partials-output-budget/v1`, `tmp_mixed_stage_sound`) declaring A, B and the bias as caller
                inputs; the chain's finish stage then reads P and C (problems.partials_statistics).

Every later stage, allocation and scalar is unchanged. Each TF32 stage is a budget stage of the core-checked mixed
pipeline (`PipelineTf32PremisedPolicy`, relation `tf32-mma-gemm-output-budget/v1`, core/MixedSourcePipeline.v
`tmf_pipeline_plan`, numerics/output/Tf32PipelineStage.v `tmf_mixed_stage`): its contract is the v2 contract of the
guard-free kernel (A and B finite, |x| < 2^54, zero or normal; `premised`), it declares its X and W views as caller
inputs, and the checker refuses a chain whose TF32 stage would read an earlier stage's output (the premises cannot hold
on memory the pipeline writes). The checker does not check the premises on the caller's data: `Resident.check_premises`
does, before any timing. The pass refuses a transposed A, M not a multiple of 128 per batch,
fewer than 128 rows or 64 columns, and K above 16384 per chain; `served` names the reason before a build.
"""
from __future__ import annotations

from bench.kernelbench.l2.gemm.chain import Chain, Stage

POLICY = 'a100-tf32-mma/v1'
PREMISE_POWER = 54
PASS = 'contraction.tf32_mma_gemm'
DEPTH_LIMIT = 16384         # K per chain
DIRECT_TILE = (128, 128, 16, 32, 64, 4, 2)
REDUCE_BLOCK = 256
REDUCE_SITE = 6


def choose_slices(m: int, n: int, k: int, *, k_limit: int = DEPTH_LIMIT, target_tiles: int = 256, max_slices: int = 512) -> int:
    """Choose a valid Split-K slice count S dividing K with K // S <= k_limit."""
    if k <= k_limit:
        return 1
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import choose_split_k_slices
    return choose_split_k_slices(m, n, k, k_limit=k_limit, target_tiles=target_tiles, max_slices=max_slices)


def served(m, n, k, slices=1):
    """Why the pass does not serve an M x N x K GEMM stage in `slices` slices, or None."""
    if slices < 1 or k % slices:
        return f'{slices} slices do not divide K = {k}'
    if k // slices > DEPTH_LIMIT:
        return f'a chain of {k // slices} terms exceeds the pass limit {DEPTH_LIMIT} (K = {k}, {slices} slices)'
    if m < 128 or (slices > 1 and m % 128):
        return f'M = {m}: the pass needs at least 128 rows, and whole 128-row batches when split'
    if n < 64:
        return f'N = {n}: the pass needs at least 64 columns'
    return None


def reduce_plan(m, n, slices, block=REDUCE_BLOCK):
    """The reduce schedule of the split-K GEMM pipelines of kernelbench_l2_gemm_groupnorm (one block per row, the slice
    fold unrolled over the slices)."""
    fold = [REDUCE_SITE, 1, 0]
    return [('index.narrow_readonly', fold, [32], []), ('loop.unroll_hint', fold, [slices], []),
            ('loop.map_output_folds', [REDUCE_SITE], [m, block], [])]


def premised(contract, power=PREMISE_POWER):
    """The v2 contract of the guard-free kernel: A and B (arguments 0 and 1) finite with |x| < 2^power, zero or normal."""
    contract = dict(contract, schema='kcert.source-contract/v2')
    contract['values'] = [{'argument': i, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': power}
                          for i in (0, 1)]
    contract['values'] += [{'argument': i, 'kind': 'no-subnormal', 'format': 'f32'} for i in (0, 1)]
    return contract


def declared(stage, earlier, producers=None):
    """The producer declaration of a TF32 stage over buffers (X, W, C): X and W are caller inputs, unless `producers`
    (from `flushed_producers`) names the earlier exact flushing stage that writes X. A stage that reads an allocation
    an earlier stage writes is otherwise refused (the value premises are about the caller's data)."""
    producers = producers or {}
    written = {name for s in earlier for name, _, w in s.buffers if w}
    reads = [name for name, r, _ in stage.buffers[:2]]
    refused = (written & set(reads)) - set(producers)
    if refused:
        raise ValueError(f'{stage.name}: the TF32 stage reads {sorted(refused)}, written by an earlier stage')
    return {'producers': [producers.get(name, 'caller') for name in reads]
            + [None] * (len(stage.buffers) + len(stage.scalars) - 2)}


FLUSH = ('flush_unit',)


def flushed_producers(stage, earlier):
    """#1356 (opt-in, `route(..., flush=True)`): the X view of a TF32 stage may be the output of the last earlier
    stage that writes it when that stage is an exact flat stage whose value chain ends in a sigmoid and the
    `flush_unit` tail (stages.emit_flush_unit): its words are +0 or normals in [2^-126, 1], so they satisfy the v2
    premises. Returns {allocation: {'stage': k}}; the TF32 stage's premises on it are checked after the validation run
    (`Resident.check_premises(after_run=True)`)."""
    x = stage.buffers[0][0]
    writers = [k for k, s in enumerate(earlier) if any(name == x and w for name, _, w in s.buffers)]
    if not writers:
        return {}
    k = writers[-1]
    spec = getattr(earlier[k], 'spec', None)
    if (earlier[k].kind == 'flat' and spec and spec[0] == 'flat' and tuple(spec[1][-1]) == FLUSH
            and tuple(spec[1][-2])[0] == 'sigmoid'):
        return {x: {'stage': k}}
    return {}


def flush_stage(stage):
    """The exact flat sigmoid stage with the `flush_unit` tail (same buffers, scalars and plan shape)."""
    from bench.kernelbench.l2.gemm.problems import flat_stage
    _, chain, n, output = stage.spec
    [(count, _, words)] = stage.scalars
    if not chain or tuple(chain[-1])[0] != 'sigmoid':
        raise ValueError(f'{stage.name}: the flush serves a flat stage ending in a sigmoid')
    flushed = flat_stage(stage.name, words // n, n, list(chain) + [FLUSH], output, count)
    if [b[0] for b in flushed.buffers] != [b[0] for b in stage.buffers]:
        raise AssertionError('the flushed stage binds different buffers')
    return flushed


def single_stage(stage, grid, earlier, flush=False, direct=False):
    """The exact GEMM stage as the single-TF32 budget stage (same buffers and scalars). With `direct` (Hopper) the
    source stays the ordered FP32 GEMM, for the direct-RNE WGMMA kernel (`contraction.strided_leaf`)."""
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
    layout = stage.layout
    m, n, k = layout.m, layout.n, layout.k
    reason = served(m, n, k)
    if reason:
        raise ValueError(reason)
    if direct and (m % 128 or n % 256 or k % 32):
        raise ValueError(f'the direct kernel does not serve {m} x {n} x {k}')
    shape = (LayoutShape if direct else Tf32Shape)(m, n, k, 'gemm', b_transposed=True)
    plan = ('contraction.ordered_fp32_tiles', [], list(DIRECT_TILE), []) if direct else (PASS, [], [int(grid)], [])
    g = Stage(stage.name, 'gemm', shape.source(), 0, list(stage.buffers), list(stage.scalars), [plan])
    g.layout = shape
    g.spec = stage.spec
    g.policy = 'exact' if direct else POLICY
    g.fixed_contract = premised(shape.contract())
    g.declaration = declared(g, earlier, flushed_producers(g, earlier) if flush else None)
    return [g], []


PARTIALS_PASS = 'contraction.tf32_mma_gemm_epilogue'
PARTIALS_RELATION = 'tf32-mma-gemm-partials-output-budget/v1'
RELATION = 'tf32-mma-gemm-output-budget/v1'


def partials_shape(m, n, k, width, name='gemm'):
    """The two-nest source of the #1343 stage: v = dot + bias[c] (the chain's `load` then `add_col`, the bias-free GEMM
    fold from +0 followed by the add), stored to C, then the moments of groups of `width` columns into P."""
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.epilogue_workload import Tf32PartialsShape, linear_steps
    return Tf32PartialsShape(m, n, k, name, width=width, views=(('bias', 'column'),),
                             steps=linear_steps(0, leading_zero=False), b_transposed=True)


def partials_stage(stage, grid, earlier):
    """The marked exact GEMM stage as the partials budget stage: buffers (X, W, C, bias, P), the GEMM's scalars."""
    layout = stage.layout
    m, n, k = layout.m, layout.n, layout.k
    reason = served(m, n, k)
    if reason:
        raise ValueError(reason)
    width, bias, moments = stage.partials['width'], stage.partials['bias'], stage.partials['moments']
    shape = partials_shape(m, n, k, width)
    _, x, w, c = stage.spec
    g = Stage(stage.name, 'gemm', shape.source(), 0,
              [(x, True, False), (w, True, False), (c, False, True), (bias, True, False), (moments, False, True)],
              list(stage.scalars), [(PARTIALS_PASS, [], [int(grid), int(width)], [])])
    g.layout = shape
    g.spec = stage.spec
    g.partials = dict(stage.partials)
    g.policy = POLICY
    g.fixed_contract = premised(shape.contract())
    declaration = declared(g, earlier)
    producers = declaration['producers']
    written = {name for s in earlier for name, _, wr in s.buffers if wr}
    if bias in written:
        raise ValueError(f'{stage.name}: the bias {bias} is written by an earlier stage')
    producers[3] = 'caller'
    g.declaration = {'producers': producers}
    return [g], []


def split_stages(stage, grid, slices, earlier):
    """The partials (budget) and reduce (exact) stages of one GEMM stage, and the partials allocation."""
    from bench.kernelbench.l2.gemm.inkernel import split_of
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import Tf32SplitK
    layout = stage.layout
    m, n, k = layout.m, layout.n, layout.k
    reason = served(m, n, k, slices)
    if reason:
        raise ValueError(reason)
    _, x, w, c = stage.spec
    rows = stage.scalars[0][0]
    partial = Tf32SplitK(m, n, k, slices)
    reduce = split_of(m, n, k, slices)       # the reduce of the A100 split-K pipelines
    p = stage.name + '_partials'
    g = Stage(p, 'gemm', partial.source(), 0, [(x, True, False), (w, True, False), (p, False, True)],
              [(partial.rows, 0, partial.rows), (n, n, n), (partial.ks, 0, partial.ks)],
              [(PASS, [], [int(grid)], [])])
    g.fixed_contract = premised(partial.contract())
    g.layout = layout
    g.spec = ('splitk', x, w, p, partial)
    g.policy = POLICY
    g.declaration = declared(g, earlier)
    r = Stage(stage.name, 'reduce', reduce.reduce_source(), REDUCE_SITE, [(p, True, False), (c, False, True)],
              [(rows, 0, m)], reduce_plan(m, n, slices))
    r.fixed_contract = reduce.reduce_contract()
    r.spec = ('reduce', p, c, reduce)
    return [g, r], [(p, partial.rows * n, 'workspace')]


def route(chain, grid, slices=1, flush=False, partials=False, direct=False):
    """The chain with every exact GEMM stage on the single-pass TF32 pass; tile ('tf32', grid, slices), or
    ('tf32', grid, slices, 'flush') with `flush` (#1356): every exact flat stage ending in a sigmoid gets the
    `flush_unit` tail, and a single-slice TF32 stage may then read its output (`flushed_producers`); or with
    `partials` ('tf32', grid, 1, 'partials') every marked GEMM stage on the partials stage (#1343). With `direct` every
    GEMM stage keeps its FP32 source for the Hopper direct-RNE kernel."""
    if direct and (slices != 1 or partials):
        raise ValueError('the direct route is single-slice and excludes the partials stage')
    if partials and (slices != 1 or flush):
        raise ValueError('the partials stage is single-slice and excludes the flush')
    stages, allocations = [], list(chain.allocations)
    for stage in chain.stages:
        if stage.kind != 'gemm':
            if flush and stage.kind == 'flat' and stage.spec[1] and tuple(stage.spec[1][-1])[0] == 'sigmoid':
                stage = flush_stage(stage)
            stages.append(stage)
            continue
        marked = getattr(stage, 'partials', None) is not None
        if marked != partials:
            raise ValueError(f'{stage.name}: ' + ('a partials chain needs the partials route' if marked else
                                                  'the partials route needs a GEMM stage marked by partials_of'))
        added_stages, added = (partials_stage(stage, grid, stages) if partials else
                               single_stage(stage, grid, stages, flush, direct) if slices == 1
                               else split_stages(stage, grid, slices, stages))
        stages += added_stages
        allocations += added
    bound = {name for s in stages for name, _, _ in s.scalars if not isinstance(name, int)}
    scalars = [(name, full) for name, full in chain.scalars if name in bound]
    routed = Chain(allocations, scalars, stages, chain.output)
    routed.tile = ('tf32', int(grid), int(slices)) + (('flush',) if flush else ('partials',) if partials else ())
    return routed


def finish_reference(moments, shifted, width, eps):
    """The exact finish stage of problems.partials_statistics in numpy binary32 (mean, denom per slice)."""
    import numpy as np
    f = np.float32
    s1, s2 = moments[0::2].astype(f), moments[1::2].astype(f)
    shift = shifted.reshape(-1, width)[:, 0].astype(f)
    with np.errstate(all='ignore'):
        m1 = np.divide(s1, f(width), dtype=f)
        mean = np.add(shift, m1, dtype=f)
        raw = np.subtract(np.divide(s2, f(width), dtype=f), np.multiply(m1, m1, dtype=f), dtype=f)
        var = np.where(raw <= f(0), f(0), raw).astype(f)
        denom = np.sqrt(np.add(var, f(eps), dtype=f), dtype=f)
    return mean, denom


def partials_check(data, chain):
    """#1343, on the observed words (host copies of the device buffers after one validated run): every partials stage's P
    bitwise against the declared order `partials_reference` over its own stored C, and every finish stage's mean and
    denom bitwise against `finish_reference` over the observed P and C. A record per stage; `pass` when all match."""
    import numpy as np
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.epilogue_workload import partials_reference
    records = []
    for stage in chain.stages:
        if stage.kind == 'gemm' and getattr(stage, 'partials', None):
            _, _, _, c = stage.spec
            m, n, width = stage.layout.m, stage.layout.n, stage.partials['width']
            expected = partials_reference(data[c][:m * n].reshape(m, n), n, width)
            observed = data[stage.partials['moments']][:expected.size]
            bad = int((observed.view('<u4') != expected.view('<u4')).sum())
            records.append({'stage': stage.name, 'check': 'moments bitwise vs tgp_moments over the stored C',
                            'words': int(expected.size), 'mismatches': bad})
        elif stage.spec and stage.spec[0] == 'moments_finish':
            _, moments, shifted, mean, denom, width, eps = stage.spec
            em, ed = finish_reference(data[moments], data[shifted], width, eps)
            records.append({'stage': stage.name, 'check': 'mean and denom bitwise vs the FP32 finish over the observed P, C',
                            'words': int(2 * em.size),
                            'mismatches': int((data[mean][:em.size].view('<u4') != em.view('<u4')).sum()
                                              + (data[denom][:ed.size].view('<u4') != ed.view('<u4')).sum())})
    return {'stages': records, 'pass': all(r['mismatches'] == 0 for r in records)}
