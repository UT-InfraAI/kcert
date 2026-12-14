"""KernelBench L2 #15 (#486): ConvTranspose3d(16, 32, 3, stride 2, padding 1) on `[16, 16, 16, 32, 32]` ->
BatchNorm3d(32) (training: batch statistics) -> `x - mean(x, dim=(2, 3, 4))`, as one checked mixed SourcePipeline.

**The exact identity.** With per-channel `gamma`, `beta` and the conv bias `b`, BN(v)_i - mean_s BN(v)_i
= gamma_c (v_i - mean_s v) / S_c for every slice s = (b, c) (`policy_center_after_norm`), and the bias cancels
(`policy_norm_shift`): the output is `gamma_c (y_i - mu_bc(y)) / S_c(y)` with y the bias-free convolution,
mu_bc its mean over the slice and S_c = sqrt(var_c + eps) its batch statistics over the channel.

**The phase decomposition.** Output o = 2m + r of a stride-2, padding-1, kernel-3 transposed axis reads input m
with tap 1 (r = 0) or inputs m and m + 1 with taps 2 and 0 (r = 1). Per depth residue r_d, one TF32 direct
convolution (`kernelbench_conv_standard.workload.source`) computes every (h, w) residue at once:
- the 4 (h, w) residues are 4 blocks of 32 output channels, `oc' = (r_h*2 + r_w)*32 + c` (128 channels);
- h and w use a 2-tap window with padding 1: window j reads inputs j - 1 and j; residue 0 at j = h/2 weights
  them (0, w[1]), residue 1 at j = (h+1)/2 weights them (w[2], w[0]). One output in the window grid is
  j = (h + 1) // 2 for both residues;
- depth: r_d = 0 is the 1-tap kernel (w[1]) without padding (16 outputs, d = 2 md); r_d = 1 the 2-tap kernel
  (w[2], w[0]) without padding (15 outputs, d = 2 md + 1).
The pre-laid weights (exact gathers, `prelayout`) hold +0 for the absent taps: an FMA with a +0 TF32 operand and a
finite input leaves the accumulator's value unchanged, and the exact sum over the window is the transposed
convolution's sum (tested on small shapes: the term multisets are equal).

Stages (L = additions on a leaf-to-root path):
1. `prelay0`, `prelay1` (exact): the pre-laid weights, `loop.parallelize`.
2. `conv0`, `xcopy`, `conv1` (a100-tf32-mma/v1, #443, and an exact copy): the two phase convolutions into Y0
   `[16*128, 16*33*33]` and Y1 `[16*128, 15*33*33]`, `contraction.tf32_mma [216]`, their weights declared as produced
   by stages 1. The mixed checker declares a budget stage's input as the caller's only if no earlier stage binds it,
   so `conv1` reads `x1`, an exact copy of `x` (`loop.parallelize`, `loop.vectorize 4`).
3. `shift` (exact): `k[c]` = the first output of channel c of batch 0 (Y0 word (0, c, 0, 0, 0)).
4. `moments0`, `moments1`: per slice (b, c), owners (md, w) fold over the 63 rows h from +0 `d = y - k[c]`,
   `d*d`, reading the logical position (2 md + r_d, h, w) of the phase workspace.
5. `combine0`, `combine1`: per slice, owners w fold over md (16, 15).
6. `totals`: per slice, the fold over w (63) of `c0 + c1` (both carries): U1, U2.
7. `smean`: per slice, `mean = k[c] + (0 + U1)/123039`.
8. `ctotals`: per channel, the fold over the 16 batches of U1, U2; `cstats` (`norms.stats`): `denom = sqrt(var +
   eps)` over D = 16 * 123039.
9. `final` (exact, `loop.parallelize`): every output in NCDHW order, `((y - mean[b, c]) / denom[c]) * gamma[c]`
   with y the word of its depth residue's workspace (a select between the two in-range loads).
"""
from __future__ import annotations
from math import prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, buffer_contract
from bench.kernelbench.l2.common import norms
from bench.kernelbench.l2.common.sources import Text, f32
from bench.kernelbench.l2.l2_norm_chain import stages
from bench.kernelbench.l2.l2_norm_chain.workload import MixedSpec, tf32_stage, TF32_GRID, EPS

P15 = dict(number=15, file='15_ConvTranspose3d_BatchNorm_Subtract.py', batch=16, ic=16, oc=32, spatial=(16, 32, 32),
           kernel=3, stride=2, padding=1)
BLOCK = 256


def _index(v):
    return f'arith.constant {v} : index'


class Geometry:
    """The transposed convolution and its two depth-phase direct convolutions."""

    def __init__(self, batch=P15['batch'], ic=P15['ic'], oc=P15['oc'], spatial=P15['spatial']):
        self.batches, self.ic, self.oc, self.spatial = batch, ic, oc, tuple(spatial)
        D, H, W = spatial
        self.out = (2 * D - 1, 2 * H - 1, 2 * W - 1)       # (n-1)*2 - 2 + 3
        self.out_plane = prod(self.out)
        self.outputs = batch * oc * self.out_plane
        self.inputs = batch * ic * prod(spatial)
        self.weights = ic * oc * 27
        self.window = (H + 1, W + 1)                       # 2-tap windows with padding 1
        self.depths = (D, D - 1)                           # md extents of r_d = 0, 1
        self.phase = [Conv(batch * 4 * oc, 4 * oc, ic, spatial, (1 + r, 2, 2), padding=(0, 1, 1)) for r in (0, 1)]
        for r, g in enumerate(self.phase):
            assert g.out == (self.depths[r],) + self.window, g.out
        self.slice = self.out_plane
        self.slices = batch * oc

    def key(self):
        return dict(batch=self.batches, ic=self.ic, oc=self.oc, spatial=list(self.spatial), out=list(self.out))


def prelayout_source(G: Geometry, r: int) -> bytes:
    """W_r[oc', ic, tap] for oc' = (r_h*2 + r_w)*OC + c: the transposed weight W[ic, c, Kd, Kh, Kw] with, per axis
    of residue q and window tap a, K = (2q + a) mod 3 (q = 1: taps 2, 0; q = 0: tap 1), and +0 where 2q + a = 0
    (the absent tap). Depth: r = 0 has one tap (K = 1); r = 1 two taps (q = 1)."""
    g = G.phase[r]
    n, taps, oc4, ic, oc = g.weights, g.taps, g.oc, g.ic, G.oc
    t = Text(8)
    t.op('tap', 'arith.remui %i, %taps : index')
    t.op('rest', 'arith.divui %i, %taps : index')
    t.op('ic', 'arith.remui %rest, %in_channels : index')
    t.op('ocp', 'arith.divui %rest, %in_channels : index')
    t.op('c', 'arith.remui %ocp, %out_channels : index')
    t.op('ph', 'arith.divui %ocp, %out_channels : index')
    t.op('rh', 'arith.divui %ph, %two : index')
    t.op('rw', 'arith.remui %ph, %two : index')
    if r == 0:
        t.op('ah', 'arith.divui %tap, %two : index')
        t.op('kd', 'arith.addi %zero, %one : index')
    else:
        t.op('ad', 'arith.divui %tap, %four : index')
        t.op('ahr', 'arith.divui %tap, %two : index')
        t.op('ah', 'arith.remui %ahr, %two : index')
        t.op('adx', 'arith.addi %ad, %two : index')
        t.op('kd', 'arith.remui %adx, %three : index')
    t.op('aw', 'arith.remui %tap, %two : index')
    for axis in ('h', 'w'):
        t.op(f'x{axis}2', f'arith.muli %r{axis}, %two : index')
        t.op(f'x{axis}', f'arith.addi %x{axis}2, %a{axis} : index')
        t.op(f'k{axis}', f'arith.remui %x{axis}, %three : index')
        t.op(f'in{axis}', f'arith.cmpi uge, %x{axis}, %one : index')
    t.op('present', 'arith.andi %inh, %inw : i1')
    t.op('row0', 'arith.muli %ic, %out_channels : index')
    t.op('row', 'arith.addi %row0, %c : index')
    t.op('base', 'arith.muli %row, %kernel_taps : index')
    t.op('kd9', 'arith.muli %kd, %nine : index')
    t.op('kh3', 'arith.muli %kh, %three : index')
    t.op('kdh', 'arith.addi %kd9, %kh3 : index')
    t.op('kdhw', 'arith.addi %kdh, %kw : index')
    t.op('index', 'arith.addi %base, %kdhw : index')
    t.op('w', f'memref.load %weight[%index] : memref<{G.weights}xf32>')
    t.op('v', 'arith.select %present, %w, %fzero : f32')
    t.raw(f'memref.store %v, %prelaid[%i] : memref<{n}xf32>')
    root = ''.join(f'      %{name} = {value}\n' for name, value in (
        ('zero', _index(0)), ('one', _index(1)), ('two', _index(2)), ('three', _index(3)), ('four', _index(4)),
        ('nine', _index(9)), ('count', _index(n)), ('taps', _index(taps)), ('in_channels', _index(ic)),
        ('out_channels', _index(oc)), ('kernel_taps', _index(27)), ('fzero', 'arith.constant 0.0 : f32')))
    body = f'''{root}      scf.for %i = %zero to %count step %one {{
{t.text()}      }}
'''
    del oc4
    return stages._module(f'prelay{r}', [f'%weight: memref<{G.weights}xf32>', f'%prelaid: memref<{n}xf32>'], body)


PRELAY_SITE = 12   # root constants before the loop


def _logical(t, G: Geometry, r: int, b, c, md, h, w, prefix='', depth='%phase_depth'):
    """The Y_r address of logical output (b, c, d = 2 md + r, h, w): row (b*4 + r_h*2 + r_w)*OC + c,
    position (md, (h+1)//2, (w+1)//2) of the (nd, 33, 33) phase plane."""
    nd = G.depths[r]
    Wh, Ww = G.window
    p = prefix
    t.op(f'{p}rh', f'arith.remui {h}, %two : index')
    t.op(f'{p}rw', f'arith.remui {w}, %two : index')
    t.op(f'{p}hn', f'arith.addi {h}, %one : index')
    t.op(f'{p}jh', f'arith.divui %{p}hn, %two : index')
    t.op(f'{p}wn', f'arith.addi {w}, %one : index')
    t.op(f'{p}jw', f'arith.divui %{p}wn, %two : index')
    t.op(f'{p}ph2', f'arith.muli %{p}rh, %two : index')
    t.op(f'{p}ph', f'arith.addi %{p}ph2, %{p}rw : index')
    t.op(f'{p}b4', f'arith.muli {b}, %four : index')
    t.op(f'{p}bp', f'arith.addi %{p}b4, %{p}ph : index')
    t.op(f'{p}rowc', f'arith.muli %{p}bp, %out_channels : index')
    t.op(f'{p}row', f'arith.addi %{p}rowc, {c} : index')
    t.op(f'{p}rowd', f'arith.muli %{p}row, {depth} : index')
    t.op(f'{p}plane', f'arith.addi %{p}rowd, {md} : index')
    t.op(f'{p}planeh', f'arith.muli %{p}plane, %window_h : index')
    t.op(f'{p}hrow', f'arith.addi %{p}planeh, %{p}jh : index')
    t.op(f'{p}hroww', f'arith.muli %{p}hrow, %window_w : index')
    return t.op(f'{p}address', f'arith.addi %{p}hroww, %{p}jw : index')


def _logical_constants(root, G, r):
    root.op('two', _index(2))
    root.op('four', _index(4))
    root.op('out_channels', _index(G.oc))
    root.op('phase_depth', _index(G.depths[r]))
    root.op('window_h', _index(G.window[0]))
    root.op('window_w', _index(G.window[1]))


def moments_source(G: Geometry, r: int):
    """Per slice g = b*OC + c, owners (md, w): from +0 over h < H_out, d = Y_r[logical (b, c, 2md+r, h, w)] - k[c],
    carries += d, += d*d; stored at g*owners + j. Arguments: y_r, k, s1, s2, slices."""
    nd, (Ho, Wo) = G.depths[r], G.out[1:]
    owners = nd * Wo
    inputs = G.phase[r].outputs
    outputs = G.slices * owners
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('owners', owners), ('count', Ho), ('width', Wo), ('channels', G.oc)):
        root.op(n, _index(v))
    _logical_constants(root, G, r)
    root.op('initial', 'arith.constant 0.0 : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('out_base', 'arith.muli %g, %owners : index')
    row.op('b', 'arith.divui %g, %channels : index')
    row.op('c', 'arith.remui %g, %channels : index')
    col = Text(10)
    col.op('md', 'arith.divui %j, %width : index')
    col.op('w', 'arith.remui %j, %width : index')
    col.op('shift', f'memref.load %shift_k[%c] : memref<{G.oc}xf32>')
    fold = Text(12)
    address = _logical(fold, G, r, '%b', '%c', '%md', '%h', '%w')
    fold.op('v', f'memref.load %y[{address}] : memref<{inputs}xf32>')
    fold.op('d', 'arith.subf %v, %shift : f32')
    fold.op('q', 'arith.mulf %d, %d : f32')
    fold.op('a_next', 'arith.addf %a, %d : f32')
    fold.op('b_next', 'arith.addf %bb, %q : f32')
    body = f'''{root.text()}      scf.for %g = %zero to %slices step %one {{
{row.text()}        scf.for %j = %zero to %owners step %one {{
{col.text()}          %u1, %u2 = scf.for %h = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {{
{fold.text()}            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %j : index
          memref.store %u1, %s1[%out_index] : memref<{outputs}xf32>
          memref.store %u2, %s2[%out_index] : memref<{outputs}xf32>
        }}
      }}
'''
    args = [f'%y: memref<{inputs}xf32>', f'%shift_k: memref<{G.oc}xf32>', f'%s1: memref<{outputs}xf32>',
            f'%s2: memref<{outputs}xf32>', '%slices: index']
    views = [(inputs, False), (G.oc, False), (outputs, True), (outputs, True)]
    return stages._module(f'moments{r}', args, body), views, {
        'map_site': [sites], 'fold_site': [sites, len(row.lines), len(col.lines)], 'owners': owners, 'outputs': outputs}


def totals_source(G: Geometry):
    """Per slice g: from +0 over w < W_out, u1 += c0_1[g, w] + c1_1[g, w], u2 += c0_2[g, w] + c1_2[g, w]; stores
    U1[g], U2[g]. Arguments: a1, a2 (r_d = 0 partials), b1, b2 (r_d = 1), U1, U2, slices."""
    Wo, n = G.out[2], G.slices
    root = Text(6)
    for name, v in (('zero', 0), ('one', 1), ('columns', Wo)):
        root.op(name, _index(v))
    root.op('initial', 'arith.constant 0.0 : f32')
    sites = len(root.lines)
    m = n * Wo
    body = f'''{root.text()}      scf.for %g = %zero to %slices step %one {{
        %base = arith.muli %g, %columns : index
        scf.for %slot = %zero to %one step %one {{
          %u1, %u2 = scf.for %w = %zero to %columns step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {{
            %row_index = arith.addi %base, %w : index
            %index = arith.addi %row_index, %slot : index
            %p1 = memref.load %a1[%index] : memref<{m}xf32>
            %q1 = memref.load %b1[%index] : memref<{m}xf32>
            %t1 = arith.addf %p1, %q1 : f32
            %a_next = arith.addf %a, %t1 : f32
            %p2 = memref.load %a2[%index] : memref<{m}xf32>
            %q2 = memref.load %b2[%index] : memref<{m}xf32>
            %t2 = arith.addf %p2, %q2 : f32
            %b_next = arith.addf %bb, %t2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %g, %slot : index
          memref.store %u1, %U1[%out_index] : memref<{n}xf32>
          memref.store %u2, %U2[%out_index] : memref<{n}xf32>
        }}
      }}
'''
    args = [f'%a1: memref<{m}xf32>', f'%a2: memref<{m}xf32>', f'%b1: memref<{m}xf32>', f'%b2: memref<{m}xf32>',
            f'%U1: memref<{n}xf32>', f'%U2: memref<{n}xf32>', '%slices: index']
    views = [(m, False)] * 4 + [(n, True), (n, True)]
    return stages._module('totals', args, body), views, {'map_site': [sites], 'fold_site': [sites, 1, 0]}


def slice_mean_source(G: Geometry):
    """Per slice g = b*OC + c: mean[g] = k[c] + (0 + U1[g]) / D_s (a one-term fold). Arguments: k, U1, mean, slices."""
    n = G.slices
    root = Text(6)
    for name, v in (('zero', 0), ('one', 1), ('channels', G.oc)):
        root.op(name, _index(v))
    root.op('initial', 'arith.constant 0.0 : f32')
    root.op('count_f', f'arith.constant {f32(float(G.slice))} : f32')
    sites = len(root.lines)
    body = f'''{root.text()}      scf.for %g = %zero to %slices step %one {{
        %c = arith.remui %g, %channels : index
        scf.for %slot = %zero to %one step %one {{
          %shift = memref.load %shift_k[%c] : memref<{G.oc}xf32>
          %u1 = scf.for %t = %zero to %one step %one iter_args(%a = %initial) -> (f32) {{
            %index = arith.addi %g, %t : index
            %p1 = memref.load %U1[%index] : memref<{n}xf32>
            %a_next = arith.addf %a, %p1 : f32
            scf.yield %a_next : f32
          }}
          %m1 = arith.divf %u1, %count_f : f32
          %average = arith.addf %shift, %m1 : f32
          %out_index = arith.addi %g, %slot : index
          memref.store %average, %mean[%out_index] : memref<{n}xf32>
        }}
      }}
'''
    args = [f'%shift_k: memref<{G.oc}xf32>', f'%U1: memref<{n}xf32>', f'%mean: memref<{n}xf32>', '%slices: index']
    views = [(G.oc, False), (n, False), (n, True)]
    return stages._module('smean', args, body), views, {'map_site': [sites], 'fold_site': [sites, 1, 1]}


def final_source(G: Geometry):
    """out[i] = ((y - mean[b*OC + c]) / denom[c]) * gamma[c] for every active output i = ((b*OC + c)*D + d)*H*W +
    h*W + w (row-major), where y is the phase-workspace word of (b, c, d, h, w): `select(d even, Y0[.., d/2, ..],
    Y1[.., (d/2) mod D1, ..])`. Both loads are in range for every d; the unselected one is the word of the
    neighbouring depth plane. Arguments: y0, y1, mean, denom, gamma, out, count."""
    Do, Ho, Wo = G.out
    outputs = G.outputs
    root = Text(6)
    for name, v in (('zero', 0), ('one', 1), ('width', Wo), ('height', Ho), ('out_depth', Do), ('channels', G.oc),
                    ('depth0', G.depths[0]), ('depth1', G.depths[1]), ('two', 2), ('four', 4), ('out_channels', G.oc),
                    ('window_h', G.window[0]), ('window_w', G.window[1])):
        root.op(name, _index(v))
    sites = len(root.lines)
    t = Text(8)
    t.op('w', 'arith.remui %i, %width : index')
    t.op('i1', 'arith.divui %i, %width : index')
    t.op('h', 'arith.remui %i1, %height : index')
    t.op('i2', 'arith.divui %i1, %height : index')
    t.op('d', 'arith.remui %i2, %out_depth : index')
    t.op('g', 'arith.divui %i2, %out_depth : index')
    t.op('b', 'arith.divui %g, %channels : index')
    t.op('c', 'arith.remui %g, %channels : index')
    t.op('half', 'arith.divui %d, %two : index')
    t.op('parity', 'arith.remui %d, %two : index')
    t.op('even', 'arith.cmpi eq, %parity, %zero : index')
    t.op('md1', 'arith.remui %half, %depth1 : index')
    a0 = _logical(t, G, 0, '%b', '%c', '%half', '%h', '%w', prefix='p', depth='%depth0')
    a1 = _logical(t, G, 1, '%b', '%c', '%md1', '%h', '%w', prefix='q', depth='%depth1')
    t.op('v0', f'memref.load %y0[{a0}] : memref<{G.phase[0].outputs}xf32>')
    t.op('v1', f'memref.load %y1[{a1}] : memref<{G.phase[1].outputs}xf32>')
    t.op('v', 'arith.select %even, %v0, %v1 : f32')
    t.op('mu', f'memref.load %mean[%g] : memref<{G.slices}xf32>')
    t.op('sd', f'memref.load %denom[%c] : memref<{G.oc}xf32>')
    t.op('ga', f'memref.load %gamma[%c] : memref<{G.oc}xf32>')
    t.op('s', 'arith.subf %v, %mu : f32')
    t.op('n', 'arith.divf %s, %sd : f32')
    t.op('o', 'arith.mulf %n, %ga : f32')
    t.raw(f'memref.store %o, %out[%i] : memref<{outputs}xf32>')
    body = root.text() + '      scf.for %i = %zero to %count step %one {\n' + t.text() + '      }\n'
    args = [f'%y0: memref<{G.phase[0].outputs}xf32>', f'%y1: memref<{G.phase[1].outputs}xf32>',
            f'%mean: memref<{G.slices}xf32>', f'%denom: memref<{G.oc}xf32>', f'%gamma: memref<{G.oc}xf32>',
            f'%out: memref<{outputs}xf32>', '%count: index']
    views = [(G.phase[0].outputs, False), (G.phase[1].outputs, False), (G.slices, False), (G.oc, False), (G.oc, False),
             (outputs, True)]
    return stages._module('final', args, body), views, {'site': sites, 'count': outputs}


def copy_source(elements: int) -> bytes:
    """xcopy (exact): dst[i] = src[i] for i < count (a constant bound)."""
    body = (f'      %zero = arith.constant 0 : index\n      %one = arith.constant 1 : index\n'
            f'      %count = arith.constant {elements} : index\n'
            '      scf.for %i = %zero to %count step %one {\n'
            f'        %v = memref.load %src[%i] : memref<{elements}xf32>\n'
            f'        memref.store %v, %dst[%i] : memref<{elements}xf32>\n'
            '      }\n')
    return stages._module('xcopy', [f'%src: memref<{elements}xf32>', f'%dst: memref<{elements}xf32>'], body)


def spec15(batch=P15['batch'], spatial=P15['spatial'], ic=P15['ic'], oc=P15['oc'], grid=TF32_GRID, moments_block=64,
           moments_unroll=7, combine_block=64, stats_block=32):
    G = Geometry(batch, ic, oc, spatial)
    Do, Ho, Wo = G.out
    st = []
    for r in (0, 1):
        g = G.phase[r]
        st.append(Stage(f'prelay{r}', prelayout_source(G, r), buffer_contract([(G.weights, False), (g.weights, True)], 0),
                        ['w', f'wp{r}'], [('loop.parallelize', [PRELAY_SITE], [-(-g.weights // BLOCK), BLOCK], [])]))
        st[-1].contract['scalars'] = []
    # The mixed checker declares a budget stage's input as 'caller' only if no earlier stage binds it, so the second
    # convolution reads an exact copy of x (stage 3).
    st.append(tf32_stage(G.phase[0], x='x', w='wp0', y='y0', rows='rows0', weight_producer={'stage': 0}, grid=grid,
                         name='conv0'))
    copy = Stage('xcopy', copy_source(G.inputs), buffer_contract([(G.inputs, False), (G.inputs, True)], 0), ['x', 'x1'],
                 [('loop.parallelize', [3], [min(65535, -(-G.inputs // (4 * BLOCK))), BLOCK], []),
                  ('loop.vectorize', [10], [4], [])])
    copy.contract['scalars'] = []
    st.append(copy)
    conv1 = tf32_stage(G.phase[1], x='x1', w='wp1', y='y1', rows='rows1', weight_producer={'stage': 1}, grid=grid,
                       name='conv1')
    conv1.producers[0] = {'stage': 3}
    st.append(conv1)
    text, views, k = stages.first_shift('bn_shift', groups=oc, group_stride=G.depths[0] * G.window[0] * G.window[1],
                                        inputs=G.phase[0].outputs, channels=oc, prologue=[])
    st.append(Stage('shift', text, buffer_contract(views, oc), ['y0', 'k', ('scalar', 'channels')],
                    [('loop.map_output_folds', k['map_site'], [oc, stats_block], [])]))
    info = {}
    for r in (0, 1):
        text, views, m = moments_source(G, r)
        info[f'moments{r}'] = m
        steps = [('index.narrow_readonly', m['fold_site'], [32], [])]
        if moments_unroll:
            steps.append(('loop.unroll_hint', m['fold_site'], [moments_unroll], []))
        steps.append(('loop.map_output_folds_tiled', m['map_site'], [G.slices, moments_block, -(-m['owners'] // moments_block)],
                      ['static_launch']))
        st.append(Stage(f'moments{r}', text, buffer_contract(views, G.slices), [f'y{r}', 'k', f's1_{r}', f's2_{r}',
                        ('scalar', 'slices')], steps))
    for r in (0, 1):
        text, views, c = norms.moments_fold(f'combine{r}', groups=G.slices, digits=[(Wo, 1)],
                                            group_stride=info[f'moments{r}']['owners'], count=G.depths[r], pitch=Wo,
                                            inputs=info[f'moments{r}']['outputs'], mode='partial')
        info[f'combine{r}'] = c
        st.append(Stage(f'combine{r}', text, buffer_contract(views, G.slices),
                        [f's1_{r}', f's2_{r}', f'c1_{r}', f'c2_{r}', ('scalar', 'slices')],
                        [('index.narrow_readonly', c['fold_site'], [32], []),
                         ('loop.map_output_folds_tiled', c['map_site'], [G.slices, combine_block, -(-c['owners'] // combine_block)],
                          ['static_launch'])]))
    text, views, t = totals_source(G)
    st.append(Stage('totals', text, buffer_contract(views, G.slices), ['c1_0', 'c2_0', 'c1_1', 'c2_1', 'U1', 'U2',
                    ('scalar', 'slices')],
                    [('index.narrow_readonly', t['fold_site'], [32], []), ('loop.unroll_hint', t['fold_site'], [9], []),
                     ('loop.map_output_folds', t['map_site'], [G.slices, stats_block], [])]))
    text, views, sm = slice_mean_source(G)
    st.append(Stage('smean', text, buffer_contract(views, G.slices), ['k', 'U1', 'mean', ('scalar', 'slices')],
                    [('loop.map_output_folds', sm['map_site'], [G.slices, stats_block], [])]))
    text, views, ct = norms.moments_fold('ctotals', groups=oc, digits=[(1, 1)], group_stride=1, count=batch, pitch=oc,
                                         inputs=G.slices, mode='partial')
    st.append(Stage('ctotals', text, buffer_contract(views, oc), ['U1', 'U2', 'T1', 'T2', ('scalar', 'channels')],
                    [('index.narrow_readonly', ct['fold_site'], [32], []),
                     ('loop.map_output_folds', ct['map_site'], [oc, stats_block], [])]))
    text, views, cs = norms.stats('cstats', groups=oc, count=1, elements=batch * G.slice, epsilon=EPS, inputs=1,
                                  partials=oc, shift_view=True)
    st.append(Stage('cstats', text, buffer_contract(views, oc), ['k', 'T1', 'T2', 'cmean', 'denom', ('scalar', 'channels')],
                    [('loop.map_output_folds', cs['map_site'], [oc, stats_block], [])]))
    text, views, f = final_source(G)
    info['final'] = f
    st.append(Stage('final', text, buffer_contract(views, f['count']), ['y0', 'y1', 'mean', 'denom', 'gamma', 'out',
                    ('scalar', 'count')],
                    [('loop.parallelize', [f['site']], [min(65535, -(-f['count'] // BLOCK)), BLOCK], [])]))
    allocations = [Allocation('x', G.inputs), Allocation('w', G.weights), Allocation('gamma', oc), Allocation('x1', G.inputs),
                   Allocation('wp0', G.phase[0].weights), Allocation('wp1', G.phase[1].weights),
                   Allocation('y0', G.phase[0].outputs), Allocation('y1', G.phase[1].outputs), Allocation('k', oc)]
    for r in (0, 1):
        allocations += [Allocation(f's1_{r}', info[f'moments{r}']['outputs']), Allocation(f's2_{r}', info[f'moments{r}']['outputs'])]
    for r in (0, 1):
        allocations += [Allocation(f'c1_{r}', info[f'combine{r}']['outputs']), Allocation(f'c2_{r}', info[f'combine{r}']['outputs'])]
    allocations += [Allocation('U1', G.slices), Allocation('U2', G.slices), Allocation('mean', G.slices),
                    Allocation('T1', oc), Allocation('T2', oc), Allocation('cmean', oc), Allocation('denom', oc),
                    Allocation('out', G.outputs)]
    scalars = [('rows0', 0), ('rows1', 0), ('channels', 0), ('slices', 0), ('count', 0)]
    s = MixedSpec(allocations, scalars, st)
    s.geometry, s.rows_capacity = G, G.phase[0].rows
    s.info = dict(info, path_slice=Ho + G.depths[0] + 2 + Wo + 1, path_channel=Ho + G.depths[0] + 2 + Wo + batch + 1)
    s.full = {'rows0': G.phase[0].rows, 'rows1': G.phase[1].rows, 'channels': oc, 'slices': G.slices,
              'count': f['count']}
    return s
