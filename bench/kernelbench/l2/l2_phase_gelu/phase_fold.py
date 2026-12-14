"""L2 #36's channel minimum folded into the guard-free im2col wgmma phase convs (#1094), as stages of the wgmma phase
route (wgmma.py, `phase_fold=True`).

#36's tail after the ConvTranspose2d is a channel minimum, a sum over height, GELU and an add. On today's phase route
(wgmma.py) the four phase convs write y_j (4 x 16 x 128 x ~16.5 K words, 541 MB) and the minimum stage reads all of it
back (aligned.channel_minimum, re-indexed per phase). Here:

- `fold_stage(d, j, grid)`: phase j's conv with the channel minimum folded into its accumulator store. Its source
  (`fold_source(d)`) is kernelbench_l2_32/fold.fold_source at scale 1.0: the bias-free NHWC convolution of
  nhwc.flattened(d) with its row loop over images and its term fold inside the channel fold

      for b < images, p < OP_j:   m_j[b*OP_j + p] = the +inf-seeded ordered minimum over k < 128 of
                                                     (conv_j(b, k, p) + b0[k]) * 1.0

  with aligned.channel_minimum's select (keep the accumulator when it is NaN or <= the lane), the plain form of
  WgmmaConvFoldRecipe at kind WcmMinOne. The phase convs (IC 64, OC 128; 1x1, 1x2, 2x1 and 2x2 taps with symmetric
  padding T - 1) are in the planar OC = 128 im2col class, so the existing fold plan (emit/WgmmaConvFoldPlan.v
  wcm_native_plan_of) selects them: no new kernel, plan, tensor map or theorem. The core prints the guard-free im2col
  kernel with the quad-butterfly minimum (emit/WgmmaConvPrinter.v wc_fold_body, WgmmaFoldQuad.wfold_quad_min_source),
  and the relation is tf32-wgmma-conv-fold-output-budget/v1 (Tf32PipelineStage.wcm_mixed_stage_sound at
  WcmOpMin 1.0). Each m_j covers its whole phase plane, the spare fringe row or column (which no later stage reads)
  included: the per-phase output map is m_j's own layout, applied by the next stage.
- `phase_sum(g, phases, ...)`: exact; the height sum over the per-pixel minima, through the per-phase output map

      sum[r*OW + w] = the +0-seeded FP32 sum over h = 0..OH-1, in increasing h, of
                      m_{2*(h mod 2) + (w mod 2)}[r*OP_j + (h div 2)*width_j + (w div 2) + offset_j]

  where (OP_j, width_j, offset_j) = wgmma_phase.phase_index(g, j). The word it reads at (h, w) is the word
  aligned.channel_minimum writes at `minimum[r*OP + h*OW + w]` (the same channel fold of the same conv words), and
  its order is workload.sum_stage's (sources.segment_fold: +0, then h = 0..OH-1), so `sum` is today's word for word.
  The minimum stage and its buffer disappear; the select of the phase and the four loads follow channel_minimum.

The height sum is not folded into the conv epilogue: it runs over output rows that lie in different tiles of
different CTAs and in two phases, and an exact FP32 sum needs one fixed order over them; no CTA owns a column. The
fixed, certified order is the source's own (h = 0..OH-1) in this small exact stage over 16 x 65,536 minima (4 MB).
GELU and the add stay in workload.finish, unchanged.

Stages (`wgmma.spec(phase_fold=True)`): 0 transpose, 1-3 weight0 / weight12 / weight3, 4-7 fold0..3 (m_j), 8 sum
(phase_sum), 9 out (workload.finish). No y_j, no `minimum`.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import workload as C
from bench.kernelbench.l2.l2_32 import fold as F32
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.gemm import stages as G

RELATION = 'tf32-wgmma-conv-fold-output-budget/v1'
SCALE = '1.0'


def fold_source(d) -> bytes:
    """The fused minimum source of the phase conv d (the plain fold form of WgmmaConvFoldRecipe at scale 1.0)."""
    return F32.fold_source(d, scale=SCALE)


def fold_contract(d):
    """The v1 conv contract with the bias view: NHWC 0, KRSC 1, b0 2 (OC words), m_j 3 (images * OP_j), images 4."""
    return F32.fold_contract(d)


def fold_stage(d, j, grid, input_stage=0, weight_stage=1):
    """Phase j's fold stage into m_j, contraction.tf32_wgmma [grid] [guard-free] (the fold prints only the guard-free
    kernel: KCERT_WGMMA_CONV_PREMISED=1 or KCERT_WGMMA_CONV_PINGPONG=1)."""
    if not W.premised_requested():
        raise ValueError('the phase fold needs the guard-free kernel: KCERT_WGMMA_CONV_PREMISED=1 or '
                         'KCERT_WGMMA_CONV_PINGPONG=1')
    if not W.im2col_shape(d) or d.oc != 128 or len(d.spatial) != 2:
        raise ValueError('the phase fold serves the planar OC = 128 im2col conv class')
    return Stage(f'fold{j}', fold_source(d), fold_contract(d), ['nhwc', f'w{j}', 'b0', f'm{j}', ('scalar', 'images')],
                 [(W.PASS, [], [grid], [W.premised_variant()])], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': input_stage}, {'stage': weight_stage}, 'caller', None, None])


def phase_sum(g, phases, indices, block=64, unroll=8):
    """sum[r*OW + w] = the ordered +0-seeded sum over h < OH of m_j at (h div 2, w div 2) of phase j = 2*(h mod 2) +
    (w mod 2), `indices[j]` = (OP_j, width_j, offset_j) (wgmma_phase.phase_index). Owners (r, w), r < images; the
    schedule is workload.sum_stage's (the unroll hint on the fold, map_output_folds_tiled over images x OW)."""
    oh, ow = g.out
    buffers = [(f'm{j}', g.batches * d.out_plane) for j, d in enumerate(phases)] + [('sum', g.batches * ow)]
    views = G.Views(buffers, ['images'])
    e = G.Emitter()
    planes = list(dict.fromkeys(plane for plane, _, _ in indices))
    widths = list(dict.fromkeys(width for _, width, _ in indices))
    two = e.index(2)
    bases = [f'%base{n} = arith.muli %r, {e.index(plane)} : index' for n, plane in enumerate(planes)]
    shape = [f'%wq = arith.divui %column, {two} : index',
             f'%wr = arith.remui %column, {two} : index',
             '%even_w = arith.cmpi eq, %wr, %zero : index']
    body = [f'%hq = arith.divui %h, {two} : index',
            f'%hr = arith.remui %h, {two} : index',
            '%even_h = arith.cmpi eq, %hr, %zero : index']
    for m, width in enumerate(widths):
        body += [f'%hbase{m} = arith.muli %hq, {e.index(width)} : index',
                 f'%local{m} = arith.addi %hbase{m}, %wq : index']
    for j, (plane, width, offset) in enumerate(indices):
        n, m = planes.index(plane), widths.index(width)
        if offset:
            body += [f'%near{j} = arith.addi %base{n}, %local{m} : index',
                     f'%addr{j} = arith.addi %near{j}, {e.index(offset)} : index']
        else:
            body.append(f'%addr{j} = arith.addi %base{n}, %local{m} : index')
        body.append(views.load(f'm{j}', f'%addr{j}', f'%v{j}'))
    body += ['%even = arith.select %even_w, %v0, %v1 : f32',
             '%odd = arith.select %even_w, %v2, %v3 : f32',
             '%word = arith.select %even_h, %even, %odd : f32',
             '%next = arith.addf %acc, %word : f32',
             'scf.yield %next : f32']
    initial = e.f32(0.0)
    rows, columns = e.index(oh), e.index(ow)
    store = views.store('sum', '%out_idx', '%folded')
    root = e.root()
    loop = f"""      scf.for %r = %zero to %images step %one {{
{G.indent(bases, 8)}        %out_base = arith.muli %r, {columns} : index
        scf.for %column = %zero to {columns} step %one {{
{G.indent(shape, 10)}          %folded = scf.for %h = %zero to {rows} step %one iter_args(%acc = {initial}) -> (f32) {{
{G.indent(body, 12)}          }}
          %out_idx = arith.addi %out_base, %column : index
          {store}
        }}
      }}
"""
    site = len(root)
    steps = []
    if unroll:
        steps.append(('loop.unroll_hint', [site, len(bases) + 1, len(shape)], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', [site], [g.batches, block, tiles(ow, block)], ['static_launch']))
    contract = buffer_contract([(words, name == 'sum') for name, words in buffers], g.batches)
    return Stage('sum', G.function('phase_sum', views, root, loop), contract,
                 [*(name for name, _ in buffers), ('scalar', 'images')], steps)


def minimum_reference(torch, y, b0):
    """The source-order trace of fold_j over phase words y [B, OC, H, W] (torch, on any device): the +inf-seeded
    minimum over k = 0..OC-1 of (y[:, k] + b0[k]) * 1, keeping the accumulator when it is NaN or <= the lane.
    Returns [B, H*W] float32."""
    acc = torch.full((y.shape[0], *y.shape[2:]), float('inf'), dtype=torch.float32, device=y.device)
    one = torch.tensor(1.0, dtype=torch.float32, device=y.device)
    for k in range(y.shape[1]):
        lane = (y[:, k] + b0[k]) * one
        acc = torch.where((acc <= lane) | torch.isnan(acc), acc, lane)
    return acc.reshape(y.shape[0], -1)


def gather_minimum(g, indices, minima, target):
    """Place the per-phase minima (each [B, OP_j], a tensor or array) at the logical [B, OH, OW] minimum through the
    phase output map: target[:, h, w] = m_j[(h div 2 + off_h)*width_j + w div 2 + off_w] (wgmma_phase.logical's map)."""
    from bench.kernelbench.l2.common import wgmma_phase as P
    oh, ow = g.out
    for (ah, aw), (pa, pb), (plane, width, _), m in zip(P.axes(g), P.PHASES, indices, minima):
        z = m.reshape(m.shape[0], plane // width, width)
        target[:, pa::2, pb::2] = z[:, ah.offset:ah.offset + ah.live, aw.offset:aw.offset + aw.live]
    return target

