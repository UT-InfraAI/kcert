"""The FP32 Winograd F(2x2, 3x3) source of stride-1 2D transposed convolutions (#466).

The algorithm is explicit in the source. With P = 2 - p the low padding of the equivalent direct
convolution and g[k][l] = w[ic, oc, 2-k, 2-l] the flipped kernel, output (b, oc, oh, ow) lies in tile
(ti, tj) = (oh/2, ow/2) at position (p, q) = (oh mod 2, ow mod 2). Its 4x4 input patch is
d[i][j] = x[b, ic, 2ti+i-P, 2tj+j-P] (+0 outside the input). Per (ic, oc) and xi = (a, b):

    V[a][b] = (d[ia1][jb1] (+)a d[ia2][jb1]) (+)b (d[ia1][jb2] (+)a d[ia2][jb2])      (input transform B^T d B)
    T[a][l] = g[0][l] | ((g[0][l] + g[2][l]) + g[1][l]) * 0.5 | ((g[0][l] + g[2][l]) - g[1][l]) * 0.5 | g[2][l]
    U[a][b] = T[a][0] | ((T[a][0] + T[a][2]) + T[a][1]) * 0.5 | ((T[a][0] + T[a][2]) - T[a][1]) * 0.5 | T[a][2]
                                                                                       (weight transform G g G^T)
    M[a][b] = fma chain over ic ascending from +0 of fma(V[a][b], U[a][b], acc)

where (ia1, ia2, (+)a) is (0, 2, -), (1, 2, +), (2, 1, -), (1, 3, -) for a = 0..3 (the rows of B^T),
the same for (jb1, jb2, (+)b). The output transform A^T M A is

    r[0][j] = (M[0][j] + M[1][j]) + M[2][j],   r[1][j] = (M[1][j] - M[2][j]) - M[3][j]
    y[p][0] = (r[p][0] + r[p][1]) + r[p][2],   y[p][1] = (r[p][1] - r[p][2]) - r[p][3]

and the output stores y[p][q] (selected by p and q). Every operation is one nearest-even FP32
operation (or one FMA) in the order written; nothing is reassociated. The source computes all 16
chains for every output; a fused kernel computes them once per tile, with the same operations.

The 16 chains are the 16 FP32 carries of one readonly `scf.for` fold over ic inside the output loop:
each iteration loads the 16 patch words and the 9 weight words of its channel, computes the 16 V and
16 U words (sharing the row sums s[a][n], e = g[0][l] + g[2][l] and T[a][0] + T[a][2] across
entries, which leaves every word unchanged) and advances every carry by one FMA. The source is in the
independent output-fold form (#405); the column prefix computes the patch offsets and inside flags.
The padded rows and columns use the #423 skip form: an index wrapped with remui into the input plane
and `select(inside, x, +0)`.
"""
from __future__ import annotations

import numpy as np

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose, contract, witness  # noqa: F401

# Rows of B^T: (first, second, subtract).
BT_ROWS = ((0, 2, True), (1, 2, False), (2, 1, True), (1, 3, True))
PASS = 'contraction.ordered_fp32_conv'


def check(g: ConvTranspose):
    if not (g.dims == 2 and g.kernel == (3, 3) and g.stride == (1, 1) and g.dilation == (1, 1) and g.groups == 1
            and not any(g.output_padding)):
        raise ValueError('the Winograd source covers 2D, 3x3, stride-1, undilated, one-group transposed convolutions')
    if any(P > s for P, s in zip(g.equivalent_padding, g.spatial)):
        raise ValueError('padding above the input extent')


def weight_rows(a):
    """Filter rows read by transform row a of G."""
    return (0,) if a == 0 else (2,) if a == 3 else (0, 1, 2)


def blocks():
    """The column prefix, fold body and tail of the source as data: (inputs, instructions), where an
    instruction is (result, op, operand names) and an operand is an input or an earlier result.
    Rendered as MLIR by `source` and as Rocq positional programs by `rocq_programs`."""
    steps = {0: 'zero', 1: 'one', 2: 'two', 3: 'three'}
    tap = lambda t: steps[t] if t < 4 else f'tap{t}'
    prefix_inputs = ['position', 'out_w', 'zero', 'one', 'two', 'three', 'pad_h', 'limit_h', 'shift_h', 'extent_h',
                     'width', 'pad_w', 'limit_w', 'shift_w', 'extent_w']
    p = []
    p += [('ow', 'remui', ('position', 'out_w')), ('oh', 'divui', ('position', 'out_w')),
          ('th', 'divui', ('oh', 'two')), ('h0', 'muli', ('th', 'two')),
          ('tw', 'divui', ('ow', 'two')), ('w0', 'muli', ('tw', 'two'))]
    for axis, start, scaled in (('h', 'h0', True), ('w', 'w0', False)):
        for n in range(4):
            p += [(f'p{axis}{n}', 'addi', (start, steps[n])),
                  (f'lo{axis}{n}', 'uge', (f'p{axis}{n}', f'pad_{axis}')),
                  (f'hi{axis}{n}', 'ule', (f'p{axis}{n}', f'limit_{axis}')),
                  (f'in{axis}{n}', 'andi1', (f'lo{axis}{n}', f'hi{axis}{n}')),
                  (f's{axis}{n}', 'addi', (f'p{axis}{n}', f'shift_{axis}')),
                  (f'c{axis}{n}', 'remui', (f's{axis}{n}', f'extent_{axis}'))]
            if scaled:
                p.append((f'o{axis}{n}', 'muli', (f'c{axis}{n}', 'width')))
    for m in range(4):
        for n in range(4):
            p += [(f'in{m}{n}', 'andi1', (f'inh{m}', f'inw{n}')), (f'off{m}{n}', 'addi', (f'oh{m}', f'cw{n}'))]
    xis = [f'{a}{b}' for a in range(4) for b in range(4)]
    body_inputs = (['ic', 'plane', 'base', 'weight_stride', 'weight_base', 'zero_float', 'half', 'input', 'weight',
                    'zero', 'one', 'two', 'three'] + [f'tap{t}' for t in range(4, 9)] +
                   [f'acc{x}' for x in xis] + [f'in{m}{n}' for m in range(4) for n in range(4)] +
                   [f'off{m}{n}' for m in range(4) for n in range(4)])
    b = [('xr', 'muli', ('ic', 'plane')), ('xb', 'addi', ('base', 'xr')),
         ('wr', 'muli', ('ic', 'weight_stride')), ('wb', 'addi', ('weight_base', 'wr'))]
    for m in range(4):
        for n in range(4):
            b += [(f'a{m}{n}', 'addi', ('xb', f'off{m}{n}')), (f'l{m}{n}', 'load_input', (f'a{m}{n}',)),
                  (f'd{m}{n}', 'selectf', (f'in{m}{n}', f'l{m}{n}', 'zero_float'))]
    for a in range(4):
        ia1, ia2, sa = BT_ROWS[a]
        for n in range(4):
            b.append((f's{a}{n}', 'subf' if sa else 'addf', (f'd{ia1}{n}', f'd{ia2}{n}')))
    for a in range(4):
        for bb in range(4):
            jb1, jb2, sb = BT_ROWS[bb]
            b.append((f'v{a}{bb}', 'subf' if sb else 'addf', (f's{a}{jb1}', f's{a}{jb2}')))
    # Weight words g[k][l] = w[ic, oc, 2-k, 2-l]: original-layout offset 8 - 3k - l.
    for k in range(3):
        for l in range(3):
            b += [(f'ga{k}{l}', 'addi', ('wb', tap(8 - 3 * k - l))), (f'g{k}{l}', 'load_weight', (f'ga{k}{l}',))]
    t = {}
    for l in range(3):
        t[0, l], t[3, l] = f'g0{l}', f'g2{l}'
        b.append((f'te{l}', 'addf', (f'g0{l}', f'g2{l}')))
        for a in (1, 2):
            b += [(f'tf{a}{l}', 'addf' if a == 1 else 'subf', (f'te{l}', f'g1{l}')),
                  (f't{a}{l}', 'mulf', (f'tf{a}{l}', 'half'))]
            t[a, l] = f't{a}{l}'
    u = {}
    for a in range(4):
        u[a, 0], u[a, 3] = t[a, 0], t[a, 2]
        b.append((f'ue{a}', 'addf', (t[a, 0], t[a, 2])))
        for bb in (1, 2):
            b += [(f'uf{a}{bb}', 'addf' if bb == 1 else 'subf', (f'ue{a}', t[a, 1])),
                  (f'u{a}{bb}', 'mulf', (f'uf{a}{bb}', 'half'))]
            u[a, bb] = f'u{a}{bb}'
    for a in range(4):
        for bb in range(4):
            b.append((f'n{a}{bb}', 'fma', (f'v{a}{bb}', u[a, bb], f'acc{a}{bb}')))
    tail_inputs = [f'm{x}' for x in xis] + ['oh', 'ow', 'two', 'zero', 'out_base', 'position']
    tl = []
    for j in range(4):
        tl += [(f'r0e{j}', 'addf', (f'm0{j}', f'm1{j}')), (f'r0{j}', 'addf', (f'r0e{j}', f'm2{j}')),
               (f'r1e{j}', 'subf', (f'm1{j}', f'm2{j}')), (f'r1{j}', 'subf', (f'r1e{j}', f'm3{j}'))]
    for q in range(2):
        tl += [(f'y{q}0e', 'addf', (f'r{q}0', f'r{q}1')), (f'y{q}0', 'addf', (f'y{q}0e', f'r{q}2')),
               (f'y{q}1e', 'subf', (f'r{q}1', f'r{q}2')), (f'y{q}1', 'subf', (f'y{q}1e', f'r{q}3'))]
    tl += [('pr', 'remui', ('oh', 'two')), ('qr', 'remui', ('ow', 'two')),
           ('p0', 'eq', ('pr', 'zero')), ('q0', 'eq', ('qr', 'zero')),
           ('yr0', 'selectf', ('q0', 'y00', 'y01')), ('yr1', 'selectf', ('q0', 'y10', 'y11')),
           ('y', 'selectf', ('p0', 'yr0', 'yr1')), ('out_index', 'addi', ('out_base', 'position'))]
    return (prefix_inputs, p), (body_inputs, b), (tail_inputs, tl), xis


MLIR_OPS = {'remui': 'arith.remui %{0}, %{1} : index', 'divui': 'arith.divui %{0}, %{1} : index',
            'muli': 'arith.muli %{0}, %{1} : index', 'addi': 'arith.addi %{0}, %{1} : index',
            'uge': 'arith.cmpi uge, %{0}, %{1} : index', 'ule': 'arith.cmpi ule, %{0}, %{1} : index',
            'eq': 'arith.cmpi eq, %{0}, %{1} : index', 'andi1': 'arith.andi %{0}, %{1} : i1',
            'addf': 'arith.addf %{0}, %{1} : f32', 'subf': 'arith.subf %{0}, %{1} : f32',
            'mulf': 'arith.mulf %{0}, %{1} : f32', 'fma': 'math.fma %{0}, %{1}, %{2} : f32',
            'selectf': 'arith.select %{0}, %{1}, %{2} : f32',
            'load_input': 'memref.load %input[%{0}] : memref<{inputs}xf32>',
            'load_weight': 'memref.load %weight[%{0}] : memref<{weights}xf32>'}
ROCQ_OPS = {'remui': 'WbScalar (tc_index_op RemU)', 'divui': 'WbScalar (tc_index_op DivU)',
            'muli': 'WbScalar (tc_index_op Mul)', 'addi': 'WbScalar (tc_index_op Add)',
            'uge': 'WbScalar tg_uge', 'ule': 'WbScalar tg_ule', 'eq': 'WbScalar tq_eq', 'andi1': 'WbScalar tg_flag_and',
            'addf': 'WbFloat (FloatBinary Binary32 NearestEven ComputeAdd)',
            'subf': 'WbFloat (FloatBinary Binary32 NearestEven ComputeSubtract)',
            'mulf': 'WbFloat (FloatBinary Binary32 NearestEven ComputeMultiply)',
            'fma': 'WbFloat (FloatFMA Binary32 NearestEven)', 'selectf': 'WbFloat (FloatSelect Binary32)'}


def render_mlir(g, ops, depth):
    return ''.join(' ' * depth + f'%{r} = ' + MLIR_OPS[op].format(*args, inputs=g.inputs, weights=g.weights) + '\n'
                   for r, op, args in ops)


def rocq_program(inputs, ops):
    where = {name: f'WbIn {k}' for k, name in enumerate(inputs)}
    lines = []
    for k, (r, op, args) in enumerate(ops):
        operand = lambda name: f'({where[name]})'
        if op in ('load_input', 'load_weight'):
            view = inputs.index('input' if op == 'load_input' else 'weight')
            lines.append(f'WbLoad {view} {operand(args[0])}')
        else:
            lines.append(f'{ROCQ_OPS[op]} [' + ';'.join(operand(a) for a in args) + ']')
        where[r] = f'WbRes {k}'
    return lines


def source(g: ConvTranspose) -> bytes:
    check(g)
    H, W = g.spatial
    OH, OW = g.out
    P = g.equivalent_padding
    i = lambda value: f'arith.constant {value} : index'
    shift = [(-(-p // e) * e - p) if p else 0 for p, e in zip(P, g.spatial)]
    constants = [('zero', i(0)), ('one', i(1)), ('two', i(2)), ('three', i(3)), ('out_channels', i(g.oc)),
                 ('in_channels', i(g.ic)), ('plane', i(g.plane)), ('width', i(W)), ('batch_stride', i(g.ic * g.plane)),
                 ('out_length', i(g.out_plane)), ('out_w', i(OW)), ('taps', i(9)), ('weight_stride', i(g.oc * 9)),
                 ('pad_h', i(P[0])), ('limit_h', i(H + P[0] - 1)), ('extent_h', i(H)), ('shift_h', i(shift[0])),
                 ('pad_w', i(P[1])), ('limit_w', i(W + P[1] - 1)), ('extent_w', i(W)), ('shift_w', i(shift[1]))]
    constants += [(f'tap{t}', i(t)) for t in range(4, 9)]
    constants += [('zero_float', 'arith.constant 0.0 : f32'), ('half', 'arith.constant 0.5 : f32')]
    (_, prefix), (_, body_ops), (_, tail), xis = blocks()
    d, e = 10, 12
    args = ', '.join(f'%acc{x} = %zero_float' for x in xis)
    fold = (' ' * d + ', '.join(f'%m{x}' for x in xis) + ' = scf.for %ic = %zero to %in_channels step %one '
            f'iter_args({args}) -> (' + ', '.join('f32' for _ in xis) + ') {\n' + render_mlir(g, body_ops, e) +
            ' ' * e + 'scf.yield ' + ', '.join(f'%n{x}' for x in xis) + ' : ' + ', '.join('f32' for _ in xis) + '\n' +
            ' ' * d + '}\n')
    body = (render_mlir(g, prefix, d) + fold + render_mlir(g, tail, d) +
            ' ' * d + f'memref.store %y, %output[%out_index] : memref<{g.outputs}xf32>\n')
    root = ''.join(f'      %{name} = {value}\n' for name, value in constants)
    row = ('        %batch = arith.divui %r, %out_channels : index\n'
           '        %channel = arith.remui %r, %out_channels : index\n'
           '        %base = arith.muli %batch, %batch_stride : index\n'
           '        %weight_base = arith.muli %channel, %taps : index\n'
           '        %out_base = arith.muli %r, %out_length : index\n')
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @conv_transpose2d_winograd(%input: memref<{g.inputs}xf32>, %weight: memref<{g.weights}xf32>, %output: memref<{g.outputs}xf32>, %rows: index) kernel {{
{root}      scf.for %r = %zero to %rows step %one {{
{row}        scf.for %position = %zero to %out_length step %one {{
{body}        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()





def fixture(g: ConvTranspose):
    return source(g), contract(g), witness(g)


ROCQ_PROGRAMS = 'src/analyses/winograd/WinogradPrograms.v'


def rocq_programs() -> str:
    """src/analyses/winograd/WinogradPrograms.v: the three blocks of `blocks` as positional programs."""
    (pin, pops), (bin_, bops), (tin, tops), xis = blocks()
    pos = lambda ops, name: [r for r, _, _ in ops].index(name)
    out = ['(** * The Winograd source blocks as positional programs (#466).',
           '',
           '    Generated by [rocq_programs] in',
           '    bench/kernelbench/l1/conv/conv_transpose_common/winograd.py from the same block data',
           '    that prints the source; test/local/test_winograd_source.py checks that this file is current.',
           '    Input positions:',
           '    - column prefix: ' + ', '.join(f'{k} {n}' for k, n in enumerate(pin)) + ';',
           '    - fold body: ' + ', '.join(f'{k} {n}' for k, n in enumerate(bin_)) + ';',
           '    - tail: ' + ', '.join(f'{k} {n}' for k, n in enumerate(tin)) + '. *)',
           'From Stdlib Require Import Lists.List.',
           'From Kcert.Spec.ir Require Import ScalarOps FloatingCompute FloatingOps FloatingBits.',
           'From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.',
           'From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.',
           'From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.',
           'From Kcert.Analyses.winograd Require Import WinogradBlock.',
           'Import ListNotations.', '']
    for name, inputs, ops in (('wg_prefix_program', pin, pops), ('wg_body_program', bin_, bops),
                              ('wg_tail_program', tin, tops)):
        lines = rocq_program(inputs, ops)
        out.append(f'Definition {name} : list wb_instr := [')
        out += ['  ' + line + (';' if k + 1 < len(lines) else '') for k, line in enumerate(lines)]
        out += ['].', f'Definition {name}_inputs := {len(inputs)}.', '']
    lst = lambda xs: '[' + ';'.join(str(x) for x in xs) + ']'
    out += ['(** Result positions the next block reads. *)',
            f'Definition wg_prefix_oh_position := {pos(pops, "oh")}.',
            f'Definition wg_prefix_ow_position := {pos(pops, "ow")}.',
            f'Definition wg_prefix_inside_positions := {lst([pos(pops, f"in{m}{n}") for m in range(4) for n in range(4)])}.',
            f'Definition wg_prefix_offset_positions := {lst([pos(pops, f"off{m}{n}") for m in range(4) for n in range(4)])}.',
            f'Definition wg_body_yield_positions := {lst([pos(bops, f"n{x}") for x in xis])}.',
            f'Definition wg_tail_value_position := {pos(tops, "y")}.',
            f'Definition wg_tail_index_position := {pos(tops, "out_index")}.', '']
    return '\n'.join(out)


# ---------------------------------------------------------------- the CPU oracle (NumPy FP32, exact FMA)

def fma(a, b, c):
    from bench.kernelbench.l1.norm.softmax.online.workload import fma as exact_fma
    return exact_fma(a, b, c)


def _f32(op, a, b):
    with np.errstate(all='ignore'):
        a = np.asarray(a, dtype=np.float32)
        b = np.asarray(b, dtype=np.float32)
        return (a + b if op == '+' else a - b if op == '-' else a * b).astype(np.float32)


def transform_weight(gk):
    """U[a][b] of a [..., 3, 3] array of flipped-kernel words gk[k][l], in source operation order."""
    half = np.float32(0.5)
    u = {}
    for a in range(4):
        t = {}
        for l in range(3):
            if a == 0:
                t[l] = gk[..., 0, l]
            elif a == 3:
                t[l] = gk[..., 2, l]
            else:
                e = _f32('+', gk[..., 0, l], gk[..., 2, l])
                f = _f32('+' if a == 1 else '-', e, gk[..., 1, l])
                t[l] = _f32('*', f, half)
        for b in range(4):
            if b == 0:
                u[a, b] = t[0]
            elif b == 3:
                u[a, b] = t[2]
            else:
                e = _f32('+', t[0], t[2])
                f = _f32('+' if b == 1 else '-', e, t[1])
                u[a, b] = _f32('*', f, half)
    return u


def transform_input(dk):
    """V[a][b] of a [..., 4, 4] array of patch words, in source operation order."""
    v = {}
    for a in range(4):
        ia1, ia2, sa = BT_ROWS[a]
        for b in range(4):
            jb1, jb2, sb = BT_ROWS[b]
            s1 = _f32('-' if sa else '+', dk[..., ia1, jb1], dk[..., ia2, jb1])
            s2 = _f32('-' if sa else '+', dk[..., ia1, jb2], dk[..., ia2, jb2])
            v[a, b] = _f32('-' if sb else '+', s1, s2)
    return v


def output_transform(m):
    r = {}
    for j in range(4):
        r[0, j] = _f32('+', _f32('+', m[0, j], m[1, j]), m[2, j])
        r[1, j] = _f32('-', _f32('-', m[1, j], m[2, j]), m[3, j])
    y = {}
    for p in range(2):
        y[p, 0] = _f32('+', _f32('+', r[p, 0], r[p, 1]), r[p, 2])
        y[p, 1] = _f32('-', _f32('-', r[p, 1], r[p, 2]), r[p, 3])
    return y


def oracle(g: ConvTranspose, x, w, rows=None):
    """Every output word of the source on flat float32 buffers x (input) and w (weight), [rows, OH*OW]."""
    check(g)
    rows = g.rows if rows is None else rows
    H, W = g.spatial
    OH, OW = g.out
    P = g.equivalent_padding
    batches = -(-rows // g.oc)
    xs = np.asarray(x, dtype=np.float32)[:batches * g.ic * g.plane].reshape(batches, g.ic, H, W)
    ws = np.asarray(w, dtype=np.float32)[:g.weights].reshape(g.ic, g.oc, 3, 3)
    gk = ws[:, :, ::-1, ::-1]                          # [IC, OC, 3, 3] flipped
    u = transform_weight(gk)                           # (a,b) -> [IC, OC]
    TH, TW = -(-OH // 2), -(-OW // 2)
    pad = np.zeros((batches, g.ic, 2 * TH + 2, 2 * TW + 2), dtype=np.float32)
    # pad[2ti + i] = x[2ti + i - P]; rows beyond the input stay +0
    hs, ws_ = min(H, 2 * TH + 2 - P[0]), min(W, 2 * TW + 2 - P[1])
    pad[:, :, P[0]:P[0] + hs, P[1]:P[1] + ws_] = xs[:, :, :hs, :ws_]
    patches = np.lib.stride_tricks.sliding_window_view(pad, (4, 4), axis=(2, 3))[:, :, ::2, ::2]  # [B, IC, TH, TW, 4, 4]
    v = transform_input(patches)                       # (a,b) -> [B, IC, TH, TW]
    m = {}
    for key in v:
        acc = np.zeros((batches, g.oc, TH, TW), dtype=np.float32)
        for ic in range(g.ic):
            acc = fma(v[key][:, ic][:, None], u[key][ic][None, :, None, None], acc)
        m[key] = acc
    y = output_transform(m)                            # (p,q) -> [B, OC, TH, TW]
    out = np.empty((batches, g.oc, 2 * TH, 2 * TW), dtype=np.float32)
    for (p, q), value in y.items():
        out[:, :, p::2, q::2] = value
    return out[:, :, :OH, :OW].reshape(batches * g.oc, OH * OW)[:rows]
