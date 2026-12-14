"""KernelBench L2 #13: ConvTranspose3d(16, 64, 3, stride 1, padding 1) -> mean over depth -> + bias -> softmax over
channels -> tanh -> * 2 (#498).

**The regrouping.** The Model's depth mean of a stride-1, padding-1 transposed convolution over `D = 32` depth
planes is, in the reals,

    mean_d convT(x)[b, o, d, h, w] = conv_bias[o] + (1/32) sum_{i, kd, a, c} W'[o, i, kd, a, c] P_kd[b, i, h + a - 1, w + c - 1]

with `W'[o, i, kd, a, c] = w[i, o, kd, 2 - a, 2 - c]` (the transposed weight with its height and width taps flipped)
and the depth sums `P_0 = sum_{d=1..31} x_d`, `P_1 = sum_{d=0..31} x_d`, `P_2 = sum_{d=0..30} x_d` of each input
channel (zero outside the plane): output depth `d` reads input depth `d + 1 - kd`, and summing over `d` covers
those depth ranges. The right side is a direct Conv3d over the `[B, 16, 3, 128, 128]` planes with kernel
`(3, 3, 3)` and padding `(0, 1, 1)`: 432 terms per output instead of the transposed convolution's 432 terms at each
of the 32 depth planes. The regrouping is an identity of the real terms (a reindexing of the double sum); it is
proved in `DepthMeanPolicy.v` (`d13_model_identity`, `d13_prepared_products`), then connected to the numerical
reference by `ChainPolicy.l2c13_exact_model`. The term multisets on small geometries (`run.py`) and the comparison
against the Model's own FP64 chain provide independent finite checks.

One exact `SourcePipeline` of five registered stages:

1. `total`: per input row `b*16 + i` and column `(h, w)`, the ordered FP32 sum from +0 of the 32 depth words
   (`reductions.row_fold`). `total`, `[B*16, 16384]`.
2. `planes`: `P_1 = total`, `P_0 = fl(total - x_0)`, `P_2 = fl(total - x_31)`, interleaved as `[B, 16, 3, 128, 128]`
   (`loop.parallelize`; both loads are in range for every element, and a select keeps `total` for `P_1`).
3. `prelay`: the weight `W'` (`loop.parallelize`, a gather of the caller's weight words).
4. `conv`: the strict FP32 direct convolution of `planes` with `W'`, without bias, mapped by
   `contraction.ordered_fp32_conv` with a GEMM tile (#434). `y`, `[B*64, 16384]`.
5. `softmax`: per batch and position, the softmax over the 64 channels (`reductions.channel_softmax`) of
   `fl(fl(fl(y / 32) + conv_bias[c]) + bias[c])`, then the stable tanh of #485 and `* 2`, stored at every channel.

The pinned eager convolution runs TF32 (cuDNN); this pipeline is exact FP32 up to the declared exponential. The
relation to the exact real Model is the proved bound `l2c13_original` of kernelbench_l2_softmax_conv/ChainPolicy.v
(with the depth-sum envelopes `l2c_total_error`, `l2c_edge_error`).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, reductions
from bench.kernelbench.l2.common.sources import Text

PROBLEM = 13
FILE = '13_ConvTranspose3d_Mean_Add_Softmax_Tanh_Scaling.py'
BATCH, IC, OC = 16, 16, 64
SPATIAL = (32, 128, 128)
SCALE = 2.0
CONV_TILE = [64, 128, 4, 32, 64, 2, 1]
BLOCK = 256
TANH = ('zero', 'one', 'two', 'minus_two', 'minus_one')


def _index(v):
    return f'arith.constant {v} : index'


def _module(name, args, body):
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{body}      gpu.return
    }}
  }}
}}
'''.encode()


def planes_source(batch, ic, spatial):
    """The zero-padded depth-sum planes [B, IC, 3, H + 2, W + 2]: at padded position (hp, wp) of plane k of input row
    `row = b*IC + i`, with (h, w) = (hp - 1, wp - 1) computed as (hp + H - 1) mod H and (wp + W - 1) mod W,
    `k == 1 ? total : fl(total - x[edge_k])` (edge_0 = depth 0, edge_2 = depth D-1) inside the plane and +0 on the
    border, for every i < count. Every load is in range for every element (the border loads are discarded by the
    select). Arguments: total, x, planes, count."""
    D, H, W = spatial
    hw, Hp, Wp = H * W, H + 2, W + 2
    rows = batch * ic
    totals, inputs, outputs = rows * hw, rows * D * hw, rows * 3 * Hp * Wp
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('two', 2), ('three', 3), ('padded_plane', Hp * Wp), ('padded_width', Wp),
                 ('height', H), ('width', W), ('height_less', H - 1), ('width_less', W - 1), ('plane', hw),
                 ('depth_stride', D * hw), ('last', (D - 1) * hw)):
        root.op(n, _index(v))
    root.op('fzero', 'arith.constant 0.0 : f32')
    site = len(root.lines)
    t = Text(8)
    t.op('pcol', 'arith.remui %i, %padded_plane : index')
    t.op('q', 'arith.divui %i, %padded_plane : index')
    t.op('hp', 'arith.divui %pcol, %padded_width : index')
    t.op('wp', 'arith.remui %pcol, %padded_width : index')
    t.op('hs', 'arith.addi %hp, %height_less : index')
    t.op('h', 'arith.remui %hs, %height : index')
    t.op('ws', 'arith.addi %wp, %width_less : index')
    t.op('w', 'arith.remui %ws, %width : index')
    t.op('h_low', 'arith.cmpi uge, %hp, %one : index')
    t.op('h_high', 'arith.cmpi ule, %hp, %height : index')
    t.op('w_low', 'arith.cmpi uge, %wp, %one : index')
    t.op('w_high', 'arith.cmpi ule, %wp, %width : index')
    t.op('in_h', 'arith.andi %h_low, %h_high : i1')
    t.op('in_w', 'arith.andi %w_low, %w_high : i1')
    t.op('inside', 'arith.andi %in_h, %in_w : i1')
    t.op('k', 'arith.remui %q, %three : index')
    t.op('row', 'arith.divui %q, %three : index')
    t.op('hrow', 'arith.muli %h, %width : index')
    t.op('col', 'arith.addi %hrow, %w : index')
    t.op('tbase', 'arith.muli %row, %plane : index')
    t.op('tindex', 'arith.addi %tbase, %col : index')
    t.op('t', f'memref.load %total[%tindex] : memref<{totals}xf32>')
    t.op('half', 'arith.divui %k, %two : index')
    t.op('edge', 'arith.muli %half, %last : index')
    t.op('xbase', 'arith.muli %row, %depth_stride : index')
    t.op('xrow', 'arith.addi %xbase, %edge : index')
    t.op('xindex', 'arith.addi %xrow, %col : index')
    t.op('e', f'memref.load %x[%xindex] : memref<{inputs}xf32>')
    t.op('d', 'arith.subf %t, %e : f32')
    t.op('middle', 'arith.cmpi eq, %k, %one : index')
    t.op('sum', 'arith.select %middle, %t, %d : f32')
    t.op('v', 'arith.select %inside, %sum, %fzero : f32')
    t.raw(f'memref.store %v, %planes[%i] : memref<{outputs}xf32>')
    body = root.text() + '      scf.for %i = %zero to %count step %one {\n' + t.text() + '      }\n'
    args = [f'%total: memref<{totals}xf32>', f'%x: memref<{inputs}xf32>', f'%planes: memref<{outputs}xf32>',
            '%count: index']
    views = [(totals, False), (inputs, False), (outputs, True)]
    return _module('depth_planes', args, body), views, {'site': site, 'count': outputs}


def prelay_source(ic, oc):
    """wp[((o*IC + i)*3 + kd)*9 + a*3 + c] = w[((i*OC + o)*3 + kd)*9 + (2 - a)*3 + (2 - c)] for every i < count.
    Arguments: w, wp, count."""
    n = ic * oc * 27
    root = Text(6)
    for name, v in (('zero', 0), ('one', 1), ('two', 2), ('three', 3), ('nine', 9), ('taps', 27),
                    ('in_channels', ic), ('out_channels', oc)):
        root.op(name, _index(v))
    site = len(root.lines)
    t = Text(8)
    t.op('tap', 'arith.remui %i, %taps : index')
    t.op('rest', 'arith.divui %i, %taps : index')
    t.op('ic', 'arith.remui %rest, %in_channels : index')
    t.op('oc', 'arith.divui %rest, %in_channels : index')
    t.op('kd', 'arith.divui %tap, %nine : index')
    t.op('hw', 'arith.remui %tap, %nine : index')
    t.op('a', 'arith.divui %hw, %three : index')
    t.op('c', 'arith.remui %hw, %three : index')
    t.op('a2', 'arith.muli %a, %two : index')          # 2 - a = (2a + 2) mod 3 for a < 3
    t.op('a22', 'arith.addi %a2, %two : index')
    t.op('kh', 'arith.remui %a22, %three : index')
    t.op('c2', 'arith.muli %c, %two : index')
    t.op('c22', 'arith.addi %c2, %two : index')
    t.op('kw', 'arith.remui %c22, %three : index')
    t.op('row0', 'arith.muli %ic, %out_channels : index')
    t.op('row', 'arith.addi %row0, %oc : index')
    t.op('base', 'arith.muli %row, %taps : index')
    t.op('kd9', 'arith.muli %kd, %nine : index')
    t.op('kh3', 'arith.muli %kh, %three : index')
    t.op('kdh', 'arith.addi %kd9, %kh3 : index')
    t.op('kdhw', 'arith.addi %kdh, %kw : index')
    t.op('index', 'arith.addi %base, %kdhw : index')
    t.op('wv', f'memref.load %w[%index] : memref<{n}xf32>')
    t.raw(f'memref.store %wv, %wp[%i] : memref<{n}xf32>')
    body = root.text() + '      scf.for %i = %zero to %count step %one {\n' + t.text() + '      }\n'
    return (_module('prelay', [f'%w: memref<{n}xf32>', f'%wp: memref<{n}xf32>', '%count: index'], body),
            [(n, False), (n, True)], {'site': site, 'count': n})


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    """The direct Conv3d over the zero-padded depth-sum planes (the Model's padding 1 is in the planes)."""
    D, H, W = spatial
    return Conv(batch * oc, oc, ic, (3, H + 2, W + 2), (3, 3, 3))


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, total_block=128, softmax_block=128):
    D, H, W = spatial
    hw = H * W
    g = geometry(batch, spatial, ic, oc)
    assert g.out == (1, H, W)
    rows_in = batch * ic
    text, views, ti = reductions.row_fold('depth_total', rows=rows_in, columns=hw, count=D, pitch=hw,
                                          row_stride=D * hw, fold='sum')
    total = Stage('total', text, buffer_contract(views, rows_in), ['x', 'total', ('scalar', 'rows_total')],
                  [('loop.map_output_folds_tiled', ti['map_site'], [rows_in, total_block, -(-hw // total_block)],
                    ['static_launch'])])
    text, views, pi = planes_source(batch, ic, spatial)
    planes = Stage('planes', text, buffer_contract(views, pi['count']), ['total', 'x', 'planes', ('scalar', 'count')],
                   [('loop.parallelize', [pi['site']], [min(65535, -(-pi['count'] // BLOCK)), BLOCK], [])])
    text, views, wi = prelay_source(ic, oc)
    prelay = Stage('prelay', text, buffer_contract(views, wi['count']), ['w', 'wp', ('scalar', 'weights')],
                   [('loop.parallelize', [wi['site']], [-(-wi['count'] // BLOCK), BLOCK], [])])
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE, x='planes', w='wp')
    text, views, sm = reductions.channel_softmax(
        'channel_softmax_tanh', rows=batch, width=oc, columns=hw, channel_views=('conv_bias', 'bias'),
        constants=[('n32', float(D)), ('zero', 0.0), ('one', 1.0), ('two', 2.0), ('minus_two', -2.0), ('minus_one', -1.0)],
        prologue=[('divf', 'n32'), ('addf', 'conv_bias'), ('addf', 'bias')], epilogue=[('tanh', TANH), ('mulf', 'two')])
    softmax = Stage('softmax', text, buffer_contract(views, batch), ['y', 'conv_bias', 'bias', 'out', ('scalar', 'batches')],
                    [('loop.map_output_folds_tiled', sm['map_site'], [batch, softmax_block, -(-hw // softmax_block)],
                      ['static_launch'])])
    allocations = [Allocation('x', rows_in * D * hw), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('bias', oc), Allocation('total', rows_in * hw), Allocation('planes', g.inputs),
                   Allocation('wp', g.weights), Allocation('y', g.outputs), Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('rows_total', 0), ('count', 0), ('weights', 0), ('batches', 0)],
                     [total, planes, prelay, conv, softmax])
    s.geometry, s.rows_capacity, s.spatial = g, g.rows, tuple(spatial)
    s.launches = {'conv': tile}
    s.full = {'rows': g.rows, 'rows_total': rows_in, 'count': pi['count'], 'weights': wi['count'], 'batches': batch}
    return s


def activities(s):
    g = s.geometry
    _, H, W = s.spatial
    two = min(2, g.batches)
    return [dict(s.full), {'rows_total': two*g.ic, 'count': two*g.ic*3*(H+2)*(W+2),
                           'weights': s.full['weights'], 'rows': min(g.rows, g.oc+1), 'batches': 1},
            {k: 0 for k in s.full}]
