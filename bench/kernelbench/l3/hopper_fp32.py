"""Hopper strict FP32 GEMM moves of the Level 3 tuner (#1425): the GH200 L2 FP32 GEMM schedules of #1380/#1382.

Tuner wiring only: no compiler, printer or proof change. Everything here is gated on the bench profile: `enabled()`
is true only under `KCERT_PROFILE=h100@v0` (and there unless `KCERT_L3_HOPPER_FP32=0`), so the a100@v0 moves and
kernels are unchanged. The default plans (plans.baseline) are unchanged on every profile: these are moves.

What the compiler admits, and so what is offered (study/compiler_requests/l3-autotune/DESIGN.md, `## Issue #1425`):

- 128 x 128 x 8 tiles (`TILES`): (128, 128, 8, 32, 64, 4, 2), the 32 x 64-warp register tile of the GH200 L1/L2
  sweeps (#14/#15 tiled, L2 #55), and (128, 128, 8, 64, 64, 4, 2), the 64 x 64-warp register tile that the #1382 L2
  split-K proxy ran at 0.970x of cuBLAS for M = 128, N = 16384, K = 16384 with 2 slices (256 CTAs, two per SM of
  the 132). They are offered for the fused-epilogue tile GEMM (gemm_tiles) and for the batched split-K partials
  (gemm_splitk 'fma'), after the existing tiles, so every first move is unchanged.
- The stagger-K8 carry (`emit/OrderedTileGemmPrinter.v` selector 5, request string `stagger-k8`; #1330, #1380):
  `gt_stagger_k8_validb` admits only the strict FMA, row-major A, transposed B, **unbatched** source at the
  128 x 128 x 8 tile with 64 x 64 warps (tm 16, tn 8). The fused GEMM-epilogue printer
  (`emit/OrderedGemmEpiloguePrinter.v`) fixes `gtp_stagger_k8 := false`, and the split-K partials are a batched
  source, so neither a fused stagger-K8 epilogue nor a split-K stagger-K8 is admitted. What the tuner can offer is
  `gemm_stagger`: the unbatched TN ordered GEMM (`contraction.ordered_fp32_tiles [tile] ["stagger-k8"]`) into an
  [M, N] workspace, then the S = 1 ordered reduce of splitk.LinearSplit (+0 + C, + bias[c], then the tail).

Numerics of `gemm_stagger`: the GEMM word is the construction kernel's k-ascending FMA chain from +0 (stagger-K8
changes the schedule, not the chain), which is never -0, so +0 + C = C, and the reduce's bias add and ReLU are the
construction kernels' operations: 'ordered' (checked bitwise against the strict baseline).
"""
from __future__ import annotations

import math
import os

import lower
import splitk
from bench.common import target as bench_target

PROFILE = 'h100@v0'
GEMM_PASS = 'contraction.ordered_fp32_tiles'
STAGGER = 'stagger-k8'
STAGGER_TILE = (128, 128, 8, 64, 64, 4, 2)
TILES = ((128, 128, 8, 32, 64, 4, 2), STAGGER_TILE)


def enabled():
    """Offered only under the h100@v0 bench profile (KCERT_PROFILE), and there unless KCERT_L3_HOPPER_FP32=0."""
    return bench_target.PROFILE == PROFILE and os.environ.get('KCERT_L3_HOPPER_FP32', '1') == '1'


def tiles():
    """The extra GEMM tiles of this profile (appended after plans.TILES)."""
    return list(TILES) if enabled() else []


def split_starts(info, plan, fits):
    """The 2-slice strict split-K at each 128 x 128 x 8 tile (the #1382 proxy: 256 CTAs for M = 128 on the 132 SMs),
    from any plan that is not already a strict split-K. Without them the beam reaches these partials only through the
    first admissible split-K tile, whose 'partials' moves a round later rarely keep a beam slot (#1's 128 x 16384 x 16384
    layers, i1425). `fits(rows)` is plans.plan_moves' batched-tile filter."""
    if not enabled() or not info['b_transposed'] or info['k'] % 2 or (
            plan['kind'] == 'gemm_splitk' and plan['body'] == 'fma'):
        return []
    return [{'kind': 'gemm_splitk', 'body': 'fma', 'slices': 2, 'partials': t, 'reduce': [2, 256]}
            for t in fits(2 * info['m']) if tuple(t) in TILES]


def stagger_ok(info):
    """The unbatched TN stagger-K8 GEMM fits: a transposed B (a Linear weight) and a 128 x 128 tile inside the
    output (an unbatched tile shifts its origin at the edges)."""
    return enabled() and info['b_transposed'] and info['m'] >= STAGGER_TILE[0] and info['n'] >= STAGGER_TILE[1]


def stagger_moves(info, plan, blocks):
    """Into `gemm_stagger` (its reduce at block 256) from any other GEMM plan; from it, the reduce block."""
    if not stagger_ok(info):
        return []
    if plan['kind'] != 'gemm_stagger':
        return [{'kind': 'gemm_stagger', 'tile': list(STAGGER_TILE), 'block': 256}]
    return [dict(plan, block=b) for b in blocks if b != plan['block']]


def stagger_kernels(info, plan, tail, out):
    """C = A W^T by the unbatched stagger-K8 ordered GEMM into an [M, N] workspace, then the S = 1 reduce with the
    bias and the tail into `out`."""
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    if not info['b_transposed']:
        raise lower.Unsupported('gemm_stagger', 'row-major B')
    if list(plan['tile']) != list(STAGGER_TILE):
        raise lower.Unsupported('gemm_stagger', f"stagger-K8 needs the {list(STAGGER_TILE)} tile")
    m, n, k = info['m'], info['n'], info['k']
    shape = LayoutShape(m, n, k, 'l3_stagger_gemm', b_transposed=True)
    sizes = shape.sizes
    workspace = f"ws:{info['out'][0]}:stagger:{m * n}"
    gemm = lower.Kernel(
        family='gemm_partials', source=shape.source(), contract=shape.contract(),
        witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, n, k]),
        steps=[(GEMM_PASS, [], list(plan['tile']), [STAGGER])],
        arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', workspace, 0),
                   ('integer', m), ('integer', n), ('integer', k)],
        notes={'m': m, 'n': n, 'k': k, 'slices': 1, 'body': 'stagger'})
    s = splitk.LinearSplit(m, n, k, 1, tail=('bias',) + tuple(tail))
    w = s.words
    row = 7                                   # the reduce source's row loop (as for gemm_splitk and gemm_rne)
    reducer = lower.Kernel(
        family='gemm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
        witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True), (4 * w['bias'], False)], [s.m]),
        steps=[('loop.map_output_folds', [row], [math.ceil(m * n / plan['block']), plan['block']], [])],
        arguments=[('buffer', workspace, 0), ('buffer', *out), ('buffer', *info['bias']), ('integer', s.m)],
        notes={'m': m, 'n': n, 'slices': 1, 'tail': list(tail)})
    return [gemm, reducer], {workspace: m * n}
