"""#34's suffix as one gathered warp-row LayerNorm stage (`loop.warp_row_layernorm`, gathered order).

The stage reads the four phase-pair contraction outputs once and writes `out` once. Its source is the
scalar per-output reference of the warp-row LayerNorm form with a gather element in place of the
contiguous load: every element of an output row is the `unpack` gather of the four `packed_y` buffers
(two width-phase runs of one of four phase-pair buffers, chosen by the row's depth and height parity)
plus the row's channel bias, `word + bias[channel]`. The statistics are the form's explicit orders:
`G` lane folds (lane `j` adds columns `j, j + G, ...` from +0), the oriented halving tree, `mean =
sum / W`; the centered squares `(x - mean)^2` in the same lane folds and tree, `var = sum / W`,
`root = sqrt(var + eps)`; then `(x - mean) / root`, the affine, PyTorch's exact GELU with the
declared erf, and the fixed output scale. Every step is a correctly rounded FP32 operation.

The order is not the current plan's ordered one-pass shifted moments (`stats`), so the stage is in the
`reordered` class; `trace_tail` is its independent NumPy mirror (bitwise).

`VolumeElement` and `volume_stage` (#964) are the same stage after the eight 3D phase planes of the volumetric wgmma
route (wgmma3d.py, `fused_tail`). The element reads the logical word from phase (d mod 2, h mod 2, w mod 2) at one
address, plus the channel bias: every #34 phase plane has the same computed extents, and parity r has offset r on
every axis.
"""
from __future__ import annotations

import struct

import numpy as np

from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
from bench.kernelbench.l2.gemm.stages import ERF, SQRT1_2
from bench.kernelbench.l2.l2_gemm_groupnorm.workload import EPS

PASS = 'loop.warp_row_layernorm'
NAME = 'ln_gelu'


def word(value):
    return f'0x{struct.unpack("<I", struct.pack("<f", value))[0]:08X}'


class Element:
    """The gather element at flat output index `index` (the `unpack` body, then the channel bias)."""

    def __init__(self, g, flat, scale=1.0):
        _, height, width = g.out
        self.g, self.flat = g, flat
        self.constants = {
            'plane': g.out_plane, 'oc': g.oc, 'hw': height * width, 'width': width, 'two': 2,
            'windows': g.spatial[0] + 1, 'packed_oc': flat.oc, 'packed_h': flat.out[0], 'packed_w': flat.out[1]}

    def inputs(self):
        """The element's views (name: memref type), the stage's leading arguments."""
        return {f'packed_y{b}': f'memref<{self.flat.outputs}xf32>' for b in range(4)}

    def lines(self, tag, index, views):
        k = lambda name: f'%k_{name}'
        n = lambda name: f'%{tag}{name}'
        out = [
            f'{n("row")} = arith.divui {index}, {k("plane")} : index',
            f'{n("channel")} = arith.remui {n("row")}, {k("oc")} : index',
            f'{n("batch")} = arith.divui {n("row")}, {k("oc")} : index',
            f'{n("position")} = arith.remui {index}, {k("plane")} : index',
            f'{n("depth")} = arith.divui {n("position")}, {k("hw")} : index',
            f'{n("within")} = arith.remui {n("position")}, {k("hw")} : index',
            f'{n("height")} = arith.divui {n("within")}, {k("width")} : index',
            f'{n("width")} = arith.remui {n("within")}, {k("width")} : index',
        ]
        for axis in ('depth', 'height', 'width'):
            out += [f'{n("p_" + axis)} = arith.remui {n(axis)}, {k("two")} : index',
                    f'{n("q_" + axis)} = arith.divui {n(axis)}, {k("two")} : index',
                    f'{n("w_" + axis)} = arith.addi {n("p_" + axis)}, {n("q_" + axis)} : index']
        out += [
            f'{n("phase_d")} = arith.muli {n("p_depth")}, {k("two")} : index',
            f'{n("group")} = arith.addi {n("phase_d")}, {n("p_height")} : index',
            f'{n("phase_base")} = arith.muli {n("p_width")}, {k("oc")} : index',
            f'{n("packed_channel")} = arith.addi {n("phase_base")}, {n("channel")} : index',
            f'{n("batch_base")} = arith.muli {n("batch")}, {k("windows")} : index',
            f'{n("image")} = arith.addi {n("batch_base")}, {n("w_depth")} : index',
            f'{n("image_base")} = arith.muli {n("image")}, {k("packed_oc")} : index',
            f'{n("packed_row")} = arith.addi {n("image_base")}, {n("packed_channel")} : index',
            f'{n("row_base")} = arith.muli {n("packed_row")}, {k("packed_h")} : index',
            f'{n("packed_line")} = arith.addi {n("row_base")}, {n("w_height")} : index',
            f'{n("line_base")} = arith.muli {n("packed_line")}, {k("packed_w")} : index',
            f'{n("address")} = arith.addi {n("line_base")}, {n("w_width")} : index',
            f'{n("upper")} = arith.cmpi uge, {n("group")}, {k("two")} : index',
            f'{n("odd_group")} = arith.cmpi eq, {n("p_height")}, %one : index',
        ]
        out += [f'{n(f"v{b}")} = memref.load %packed_y{b}[{n("address")}] : {views[f"packed_y{b}"]}' for b in range(4)]
        out += [
            f'{n("lower_word")} = arith.select {n("odd_group")}, {n("v1")}, {n("v0")} : f32',
            f'{n("upper_word")} = arith.select {n("odd_group")}, {n("v3")}, {n("v2")} : f32',
            f'{n("word")} = arith.select {n("upper")}, {n("upper_word")}, {n("lower_word")} : f32',
            f'{n("bias")} = memref.load %bias[{n("channel")}] : {views["bias"]}',
            f'{n("value")} = arith.addf {n("word")}, {n("bias")} : f32',
        ]
        return out, n('value')


class VolumeElement:
    """The gather element of the 3D phase route (wgmma3d.py): the logical NCDHW word at flat output index `index`,
    read from the eight phase planes y0..y7 (phase j = 4 (d mod 2) + 2 (h mod 2) + (w mod 2), wgmma_volume.PHASES),
    then the channel bias. Every #34 phase plane is [rows, CD, CH, CW] with the same computed extents, and parity r
    has offset r on every axis, so y[2u + r] = y_j[u + r] on every axis (wgmma_volume.logical). That is one address,
    ((row CD + q_d + r_d) CH + q_h + r_h) CW + q_w + r_w, in all eight planes. The eight words are loaded and the
    parities select one (width, then height, then depth), as wgmma_volume.gather does with per-phase addresses."""

    def __init__(self, g):
        from bench.kernelbench.l2.common import wgmma_volume as WV
        phases = WV.phase_convs(g)
        computed = phases[0].out
        for j, (d, t) in enumerate(zip(phases, WV.axes(g))):
            if d.out != computed or tuple(a.offset for a in t) != WV.PHASES[j]:
                raise ValueError('the one-address gather needs equal phase extents and offset r for parity r')
        _, height, width = g.out
        self.g, self.computed, self.plane_words = g, computed, phases[0].outputs
        self.constants = {
            'plane': g.out_plane, 'oc': g.oc, 'hw': height * width, 'width': width, 'two': 2,
            'phase_d': computed[0], 'phase_h': computed[1], 'phase_w': computed[2]}

    def inputs(self):
        return {f'y{j}': f'memref<{self.plane_words}xf32>' for j in range(8)}

    def address_lines(self, tag, index):
        k = lambda name: f'%k_{name}'
        n = lambda name: f'%{tag}{name}'
        out = [
            f'{n("row")} = arith.divui {index}, {k("plane")} : index',
            f'{n("channel")} = arith.remui {n("row")}, {k("oc")} : index',
            f'{n("position")} = arith.remui {index}, {k("plane")} : index',
            f'{n("depth")} = arith.divui {n("position")}, {k("hw")} : index',
            f'{n("within")} = arith.remui {n("position")}, {k("hw")} : index',
            f'{n("height")} = arith.divui {n("within")}, {k("width")} : index',
            f'{n("width")} = arith.remui {n("within")}, {k("width")} : index',
        ]
        for axis in ('depth', 'height', 'width'):
            out += [f'{n("p_" + axis)} = arith.remui {n(axis)}, {k("two")} : index',
                    f'{n("q_" + axis)} = arith.divui {n(axis)}, {k("two")} : index',
                    f'{n("w_" + axis)} = arith.addi {n("p_" + axis)}, {n("q_" + axis)} : index']
        out += [
            f'{n("row_base")} = arith.muli {n("row")}, {k("phase_d")} : index',
            f'{n("plane_d")} = arith.addi {n("row_base")}, {n("w_depth")} : index',
            f'{n("depth_base")} = arith.muli {n("plane_d")}, {k("phase_h")} : index',
            f'{n("plane_h")} = arith.addi {n("depth_base")}, {n("w_height")} : index',
            f'{n("line_base")} = arith.muli {n("plane_h")}, {k("phase_w")} : index',
            f'{n("address")} = arith.addi {n("line_base")}, {n("w_width")} : index',
        ]
        return out

    def lines(self, tag, index, views):
        n = lambda name: f'%{tag}{name}'
        out = self.address_lines(tag, index) + [
            f'{n("odd_d")} = arith.cmpi eq, {n("p_depth")}, %one : index',
            f'{n("odd_h")} = arith.cmpi eq, {n("p_height")}, %one : index',
            f'{n("odd_w")} = arith.cmpi eq, {n("p_width")}, %one : index',
        ]
        out += [f'{n(f"v{j}")} = memref.load %y{j}[{n("address")}] : {views[f"y{j}"]}' for j in range(8)]
        for pair in range(4):
            out.append(f'{n(f"sw{pair}")} = arith.select {n("odd_w")}, {n(f"v{2 * pair + 1}")}, '
                       f'{n(f"v{2 * pair}")} : f32')
        for pair in range(2):
            out.append(f'{n(f"sh{pair}")} = arith.select {n("odd_h")}, {n(f"sw{2 * pair + 1}")}, '
                       f'{n(f"sw{2 * pair}")} : f32')
        out += [
            f'{n("word")} = arith.select {n("odd_d")}, {n("sh1")}, {n("sh0")} : f32',
            f'{n("bias")} = memref.load %bias[{n("channel")}] : {views["bias"]}',
            f'{n("value")} = arith.addf {n("word")}, {n("bias")} : f32',
        ]
        return out, n('value')


def source(g, flat, lanes=32, scale=1.0, name=NAME, element=None):
    """The gathered warp-row LayerNorm source: buffers packed_y0..3 (or the views of `element`), bias, gamma, beta,
    out; scalar `ln_rows`."""
    _, _, width = g.out
    element = Element(g, flat) if element is None else element
    return row_source(width, g.outputs, g.oc, width, element, lanes, name, gelu_scale=scale)


def row_source(width, outputs, bias_size, affine_size, element, lanes, name, *, gelu_scale=None, reciprocal=False,
               continuation=None):
    """Normalize contiguous groups and optionally continue from the affine word and its parameter index."""
    if width % lanes or lanes & (lanes - 1) or not 1 <= width // lanes <= 64:
        raise ValueError('width must be lanes * steps, lanes a power of two, 1 <= steps <= 64')
    steps = width // lanes
    if outputs % width or affine_size % width:
        raise ValueError('output and affine buffers must contain whole groups')
    rows = outputs // width
    views = element.inputs()
    views.update(bias=f'memref<{bias_size}xf32>', gamma=f'memref<{affine_size}xf32>',
                 beta=f'memref<{affine_size}xf32>', out=f'memref<{outputs}xf32>')
    p6, p8, p10, p12 = (' ' * n for n in (6, 8, 10, 12))
    arguments = ', '.join(f'%{view}: {ty}' for view, ty in views.items())
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
             f'    gpu.func @{name}({arguments}, %ln_rows: index) kernel {{']
    lines += [f'{p6}%{key} = arith.constant {value} : index' for key, value in
              [('zero', 0), ('one', 1), ('columns', width), ('steps', steps), ('step_pitch', lanes)]]
    lines += [f'{p6}%col{lane} = arith.constant {lane} : index' for lane in range(lanes)]
    lines += [f'{p6}%k_{key} = arith.constant {value} : index' for key, value in element.constants.items()]
    if affine_size != width:
        lines.append(f'{p6}%affine_size = arith.constant {affine_size} : index')
    floats = [('width_word', word(float(width))), ('positive_zero', '0x00000000'), ('epsilon', word(EPS))]
    if reciprocal:
        floats.append(('reciprocal_one', word(1.0)))
    if gelu_scale is not None:
        floats += [('half', word(0.5)), ('unit', word(1.0)),
                   ('sqrt1_2', f'0x{SQRT1_2:08X}'), ('scale', word(gelu_scale))]
    floats += list(getattr(element, 'floats', ()))
    lines += [f'{p6}%{key} = arith.constant {value} : f32' for key, value in
              floats]
    lines += [f'{p6}scf.for %row = %zero to %ln_rows step %one {{',
              f'{p8}%base = arith.muli %row, %columns : index',
              f'{p8}scf.for %column = %zero to %columns step %one {{']

    def fold(tag, squares):
        results = [f'%{tag}result{j}' for j in range(lanes)]
        carries = [f'%{tag}carry{j}' for j in range(lanes)]
        out = [f'{p10}{", ".join(results)} = scf.for %{tag}step = %zero to %steps step %one iter_args('
               + ', '.join(f'{c} = %positive_zero' for c in carries) + ') -> (' + ', '.join(['f32'] * lanes) + ') {',
               f'{p12}%{tag}offset = arith.muli %{tag}step, %step_pitch : index',
               f'{p12}%{tag}step_base = arith.addi %base, %{tag}offset : index']
        for j in range(lanes):
            out.append(f'{p12}%{tag}index{j} = arith.addi %{tag}step_base, %col{j} : index')
            code, value = element.lines(f'{tag}{j}_', f'%{tag}index{j}', views)
            out += [p12 + line for line in code]
            if squares:
                out += [f'{p12}%{tag}delta{j} = arith.subf {value}, %mean : f32',
                        f'{p12}%{tag}square{j} = arith.mulf %{tag}delta{j}, %{tag}delta{j} : f32']
                value = f'%{tag}square{j}'
            out.append(f'{p12}%{tag}next{j} = arith.addf {carries[j]}, {value} : f32')
        out += [f'{p12}scf.yield ' + ', '.join(f'%{tag}next{j}' for j in range(lanes))
                + ' : ' + ', '.join(['f32'] * lanes), f'{p10}}}']
        return out, results

    def tree(tag, level):
        out, depth = [], 0
        while len(level) > 1:
            half, following = len(level) // 2, []
            for j in range(half):
                result = f'%{tag}{depth}_{j}'
                out.append(f'{p10}{result} = arith.addf {level[j]}, {level[j + half]} : f32')
                following.append(result)
            level, depth = following, depth + 1
        return out, level[0]

    first, first_results = fold('s', False)
    first_tree, total = tree('sumtree', first_results)
    lines += first + first_tree + [f'{p10}%mean = arith.divf {total}, %width_word : f32']
    second, second_results = fold('q', True)
    second_tree, squares = tree('sqtree', second_results)
    head, value = element.lines('h_', '%index', views)
    lines += second + second_tree + [
        f'{p10}%variance = arith.divf {squares}, %width_word : f32',
        f'{p10}%shifted = arith.addf %variance, %epsilon : f32',
        f'{p10}%root = math.sqrt %shifted : f32']
    if reciprocal:
        lines.append(f'{p10}%inv_root = arith.divf %reciprocal_one, %root : f32')
    lines.append(f'{p10}%index = arith.addi %base, %column : index')
    lines += [p10 + line for line in head]
    lines.append(f'{p10}%delta = arith.subf {value}, %mean : f32')
    lines.append(f'{p10}%normalized = arith.mulf %delta, %inv_root : f32' if reciprocal else
                 f'{p10}%normalized = arith.divf %delta, %root : f32')
    affine_index = '%column'
    if affine_size != width:
        affine_index = '%affine_channel'
        lines += [f'{p10}%affine_flat = arith.addi %base, %column : index',
                  f'{p10}{affine_index} = arith.remui %affine_flat, %affine_size : index']
    lines += [
        f'{p10}%weight = memref.load %gamma[{affine_index}] : {views["gamma"]}',
        f'{p10}%scaled = arith.mulf %normalized, %weight : f32',
        f'{p10}%shift = memref.load %beta[{affine_index}] : {views["beta"]}',
        f'{p10}%affine = arith.addf %scaled, %shift : f32']
    result = '%affine'
    if gelu_scale is not None:
        result = '%result'
        lines += [
        f'{p10}%gz = arith.mulf %affine, %sqrt1_2 : f32',
        f'{p10}%gerf = math.erf %gz {ERF} : f32',
        f'{p10}%gh = arith.mulf %affine, %half : f32',
        f'{p10}%gw = arith.addf %unit, %gerf : f32',
        f'{p10}%gelu = arith.mulf %gh, %gw : f32',
        f'{p10}%result = arith.mulf %gelu, %scale : f32']
    if continuation is not None:
        post, result = continuation(result, affine_index)
        lines += [p10 + line for line in post]
    lines += [f'{p10}memref.store {result}, %out[%index] : {views["out"]}', f'{p8}}}', f'{p6}}}',
        f'{p6}gpu.return', '    }', '  }', '}']
    return ('\n'.join(lines) + '\n').encode(), rows


def stage(g, flat, lanes=32, warps=4, word_fixture=False):
    """The fused stage. Bindings: packed_y0..3, bias, gamma, beta, out, ('scalar', 'ln_rows')."""
    text, rows = source(g, flat, lanes)
    width = g.out[-1]
    contract = buffer_contract([*((flat.outputs, False) for _ in range(4)), (g.oc, False), (width, False),
                                (width, False), (g.outputs, True)], rows)
    steps = [] if word_fixture else [(PASS, [], [lanes, warps], [])]
    return Stage(NAME, text, contract, [*(f'packed_y{b}' for b in range(4)), 'bias', 'gamma', 'beta', 'out',
                                        ('scalar', 'ln_rows')], steps)


def volume_stage(g, lanes=32, warps=4):
    """The fused stage after the eight 3D phase planes (VolumeElement). Bindings: y0..y7, bias, gamma, beta, out,
    ('scalar', 'ln_rows'). It is scheduled in word fixtures too: the pass is exact."""
    element = VolumeElement(g)
    text, rows = source(g, None, lanes, element=element)
    width = g.out[-1]
    contract = buffer_contract([*((element.plane_words, False) for _ in range(8)), (g.oc, False), (width, False),
                                (width, False), (g.outputs, True)], rows)
    return Stage(NAME, text, contract, [*(f'y{j}' for j in range(8)), 'bias', 'gamma', 'beta', 'out',
                                        ('scalar', 'ln_rows')], [(PASS, [], [lanes, warps], [])])


def trace_tail(y, bias, gamma, beta, lanes, eps=EPS, scale=1.0):
    """The stage's source words in NumPy FP32, given the logical NCDHW conv words `y` [batch, oc, D, H, W]."""
    from bench.kernelbench.l2.gemm.oracle import gelu
    f = np.float32
    oc, width = y.shape[1], y.shape[-1]
    steps = width // lanes
    x = y + bias.astype(f).reshape(1, oc, 1, 1, 1)
    x = x.reshape(-1, width)

    def lane_fold(values):
        carry = np.zeros((values.shape[0], lanes), dtype=f)
        for k in range(steps):
            carry = carry + values[:, k * lanes:(k + 1) * lanes]
        level = carry
        while level.shape[1] > 1:
            half = level.shape[1] // 2
            level = level[:, :half] + level[:, half:]
        return level[:, 0]

    t1 = lane_fold(x)
    mean = (t1 / f(width))[:, None]
    d = x - mean
    q = d * d
    t2 = lane_fold(q)
    variance = t2 / f(width)
    shifted = variance + f(eps)
    root = np.sqrt(shifted)[:, None]
    normalized = d / root
    scaled = normalized * gamma.astype(f)
    affine = scaled + beta.astype(f)
    out = gelu(affine) * f(scale)
    return out.reshape(y.shape), dict(x=x, mean=mean[:, 0], root=root[:, 0], affine=affine, t1=t1, t2=t2, d=d, q=q,
                                      variance=variance, shifted=shifted, normalized=normalized, scaled=scaled)
