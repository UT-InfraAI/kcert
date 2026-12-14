"""KernelBench L2 #58: ConvTranspose3d(3, 16, 3, stride 2, padding 1) -> logsumexp(dim=1) -> x * sigmoid(x + 3) / 6
-> - bias -> clamp(-1, 1).

One exact `SourcePipeline` of two registered stages over the caller's tensors:

1. `conv`: the strict FP32 gather form of the transposed convolution without its bias, mapped by
   `contraction.ordered_fp32_conv` with a phase launch (the #50 / #96 convolution). `y`, `[B*16, 31*63*63]`.
2. `lse`: per batch and position, the channel logsumexp of `v_c = y_c + conv_bias[c]`
   (`kernelbench_l2_common.reductions.channel_lse`: the ordered max, the ordered sum from +0 of the declared
   `exp(v - max)`, `log(sum) + max` with the declared logarithm), then the Model's epilogue in its order:
   `q = e + 3`, the stable sigmoid `s` of `q` (#485), `(s * e) / 6`, `- bias[0]`, `clamp(-1, 1)`. `out`, `[B, 123039]`.

The pinned eager convolution is FP32 (cuDNN, 3 input channels). The bound of the chain against the exact Model is
`l2l58_chain_error` (kernelbench_l2_lse_conv/ChainPolicy.v).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, reductions

PROBLEM = 58
FILE = '58_ConvTranspose3d_LogSumExp_HardSwish_Subtract_Clamp.py'
BATCH, IC, OC = 128, 3, 16
SPATIAL, KERNEL, STRIDE, PADDING = (16, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1)
CONV_LAUNCH = [8, 32, 16, 512, 0]
LSE_BLOCK = 256
CONSTANTS = [('zero', 0.0), ('one', 1.0), ('minus_one', -1.0), ('three', 3.0), ('six', 6.0), ('low', -1.0),
             ('high', 1.0)]
PROLOGUE = [('addf', 'c:conv_bias')]
EPILOGUE = [('save', 'e'), ('addf', 'three'), ('sigmoid', ('zero', 'one', 'minus_one')), ('mulf', 'e'),
            ('divf', 'six'), ('subf', 's:bias'), ('clamp', ('low', 'high'))]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, None, None, 1)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_launch=None, lse_block=LSE_BLOCK, lse_unroll=0):
    g = geometry(batch, spatial, ic, oc)
    plane = g.out_plane
    conv, launch = convs.transposed_stage(g, conv_launch or CONV_LAUNCH)
    text, views, info = reductions.channel_lse('conv_channel_lse', rows=g.batches, channels=oc, plane=plane,
                                               prologue=PROLOGUE, epilogue=EPILOGUE, constants=CONSTANTS)
    steps = []
    if lse_unroll:
        steps += [('loop.unroll_hint', info['max_site'], [lse_unroll], []),
                  ('loop.unroll_hint', info['sum_site'], [lse_unroll], [])]
    tiles = -(-plane // lse_block)
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.batches, lse_block, tiles], ['static_launch']))
    lse = Stage('lse', text, buffer_contract(views, g.batches), ['y', 'conv_bias', 'bias', 'out', ('scalar', 'batches')],
                steps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('bias', 1), Allocation('y', g.outputs), Allocation('out', info['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0), ('batches', 0)], [conv, lse])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': launch, 'lse': [g.batches, lse_block, tiles]}
    s.full = {'rows': g.rows, 'batches': g.batches}
    return s


def trace(torch, y, conv_bias, bias, batches):
    """The lse stage on FP32 tensors (kernelbench_l2_lse_conv.trace): y [batches*oc, plane] -> (v, m, S, out)."""
    from bench.kernelbench.l2.l2_lse_conv import trace as T
    oc = conv_bias.numel()
    v = y.reshape(batches, oc, -1) + conv_bias.reshape(1, oc, 1)
    m, S, e = T.channel_lse_trace(torch, v)
    k = {n: torch.full_like(e, value) for n, value in CONSTANTS}
    k['s:bias'] = bias.reshape(1, 1).expand_as(e).contiguous()
    out = T.apply_trace(torch, EPILOGUE, e, k)
    return v, m, S, e, out
