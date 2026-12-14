"""KernelBench L2 #42: ConvTranspose2d(64, 128, 3) -> global average pool -> + bias -> logsumexp(dim=1) -> sum ->
* 10, through the real-number identity of its global mean.

The transposed convolution has stride 1 and no padding, so every input word reaches every tap once inside the
514 x 514 output. The global mean of output channel `oc` of batch `b` is therefore, in the reals,
`conv_bias[oc] + (1/514^2) sum_ic (sum_taps w[ic, oc, tap]) * (sum_{h,w} x[b, ic, h, w])`
(`l2l42_mean_identity`, kernelbench_l2_lse_conv/ChainPolicy.v). The pipeline computes this form; the 618 GFLOP
convolution is not evaluated. One exact `SourcePipeline` of five registered stages:

1. `partial`: per plane `r = b*64 + ic` and column `w`, the FP32 sum from +0 over the 512 rows `h`. `partial`,
   `[1024, 512]` (`loop.map_output_folds`).
2. `total`: per plane, the FP32 sum from +0 of its 512 partials in increasing `w`. `S`, `[1024]`.
3. `taps`: per `(ic, oc)`, the FP32 sum from +0 of the 9 weight words in `(kh, kw)` order. `wsum`, `[64*128]`.
4. `mean`: per `(b, oc)`, the FP32 sum from +0 over `ic` of `S[b, ic] * wsum[ic, oc]`, then `/ 264196`,
   `+ conv_bias[oc]`, `+ bias[oc]`. `v`, `[16*128]`.
5. `lse`: per batch, the channel logsumexp of the 128 words (`reductions.channel_lse`), then `* 10` (the Model's
   sum over the two unit axes is the word itself). `out`, `[16]`.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import reductions, sources
from bench.kernelbench.l2.l2_lse_conv import stages

PROBLEM = 42
FILE = '42_ConvTranspose2d_GlobalAvgPool_BiasAdd_LogSumExp_Sum_Multiply.py'
BATCH, IC, OC, SIZE, KERNEL = 16, 64, 128, 512, 3


class Geometry:
    def __init__(self, batch=BATCH, ic=IC, oc=OC, size=SIZE, kernel=KERNEL):
        self.batches, self.ic, self.oc, self.size, self.kernel = batch, ic, oc, size, kernel
        self.out = size + kernel - 1
        self.planes = batch * ic
        self.inputs = batch * ic * size * size
        self.taps = kernel * kernel
        self.weights = ic * oc * self.taps
        self.rows = self.planes            # the caller capacity of the first stage
        self.divisor = float(self.out * self.out)


def geometry(batch=BATCH, ic=IC, oc=OC, size=SIZE):
    return Geometry(batch, ic, oc, size)


def spec(batch=BATCH, ic=IC, oc=OC, size=SIZE, partial_block=512, partial_unroll=8, total_block=32,
         tap_block=32, mean_block=128, lse_block=32):
    g = geometry(batch, ic, oc, size)
    n = g.size
    text, views, info = sources.segment_fold('plane_partial', rows=g.planes, columns=n, count=n, pitch=n,
                                             row_stride=n * n)
    steps = [('loop.unroll_hint', info['fold_site'], [partial_unroll], [])] if partial_unroll else []
    steps.append(('loop.map_output_folds', info['map_site'], [g.planes, min(partial_block, n)], []))
    partial = Stage('partial', text, buffer_contract(views, g.planes), ['x', 'partial', ('scalar', 'rows')], steps)
    text, views, info = sources.segment_fold('plane_total', rows=g.planes, columns=1, count=n, pitch=1, row_stride=n)
    total = Stage('total', text, buffer_contract(views, g.planes), ['partial', 'S', ('scalar', 'rows')],
                  [('loop.unroll_hint', info['fold_site'], [16], []),
                   ('loop.map_output_folds', info['map_site'], [g.planes, total_block], [])])
    text, views, info = sources.segment_fold('tap_sum', rows=g.ic * g.oc, columns=1, count=g.taps, pitch=1,
                                             row_stride=g.taps)
    taps = Stage('taps', text, buffer_contract(views, g.ic * g.oc), ['w', 'wsum', ('scalar', 'tap_rows')],
                 [('loop.map_output_folds', info['map_site'], [g.ic * g.oc, tap_block], [])])
    text, views, info = stages.dot_fold('plane_dot', rows=g.batches, columns=g.oc, count=g.ic,
                                        epilogue=[('divf', 'divisor'), ('addf', 'c:conv_bias'), ('addf', 'c:bias')],
                                        constants=[('divisor', g.divisor)])
    mean = Stage('mean', text, buffer_contract(views, g.batches), ['S', 'wsum', 'conv_bias', 'bias', 'v',
                                                                   ('scalar', 'batches')],
                 [('loop.map_output_folds', info['map_site'], [g.batches, mean_block], [])])
    text, views, info = reductions.channel_lse('channel_lse', rows=g.batches, channels=g.oc, plane=1,
                                               epilogue=[('mulf', 'ten')], constants=[('ten', 10.0)])
    lse = Stage('lse', text, buffer_contract(views, g.batches), ['v', 'out', ('scalar', 'batches')],
                [('loop.map_output_folds_tiled', info['map_site'], [g.batches, lse_block, 1], ['static_launch'])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc),
                   Allocation('bias', g.oc), Allocation('partial', g.planes * n), Allocation('S', g.planes),
                   Allocation('wsum', g.ic * g.oc), Allocation('v', g.batches * g.oc), Allocation('out', g.batches)]
    s = PipelineSpec(allocations, [('rows', 0), ('tap_rows', 0), ('batches', 0)], [partial, total, taps, mean, lse])
    s.geometry, s.rows_capacity = g, g.planes
    s.full = {'rows': g.planes, 'tap_rows': g.ic * g.oc, 'batches': g.batches}
    return s


def trace(torch, x, w, conv_bias, bias, g):
    """Torch FP32 trace of the five stages in source order: (partial, S, wsum, v, out)."""
    from bench.kernelbench.l2.l2_lse_conv import trace as T
    planes = x.reshape(-1, g.size, g.size)
    partial = torch.zeros((planes.shape[0], g.size), device=x.device, dtype=torch.float32)
    for h in range(g.size):
        partial = partial + planes[:, h, :]
    S = torch.zeros(planes.shape[0], device=x.device, dtype=torch.float32)
    for k in range(g.size):
        S = S + partial[:, k]
    taps = w.reshape(g.ic * g.oc, g.taps)
    wsum = torch.zeros(g.ic * g.oc, device=x.device, dtype=torch.float32)
    for k in range(g.taps):
        wsum = wsum + taps[:, k]
    batches = planes.shape[0] // g.ic
    Sm, Wm = S.reshape(batches, g.ic), wsum.reshape(g.ic, g.oc)
    acc = torch.zeros((batches, g.oc), device=x.device, dtype=torch.float32)
    for ic in range(g.ic):
        acc = acc + Sm[:, ic:ic + 1] * Wm[ic:ic + 1, :]
    v = acc / torch.full_like(acc, g.divisor) + conv_bias.reshape(1, -1) + bias.reshape(1, -1)
    m, s, e = T.channel_lse_trace(torch, v.reshape(batches, g.oc, 1))
    out = e.reshape(-1) * torch.full_like(e.reshape(-1), 10.0)
    return partial, S, wsum, v, out, m.reshape(-1), s.reshape(-1)
