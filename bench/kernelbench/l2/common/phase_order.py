"""Phase-order tails of the 3D phase routes (#989): folds that read the eight phase planes of a stride-2 volumetric
transposed convolution (wgmma_volume.py) in their own order, in the fold order of #994
(analyses/numerics/PhaseTailFold.v).

The certified order (`pt_partials`, `pt_sum`, `pt_check_sound`), for `planes` planes, `lanes` and `steps` with
lanes * steps = the live words of one plane in the reduced row:
- partial slot p * lanes + j starts at FP32 +0 and adds term(p, k * lanes + j) for k = 0, 1, ..., steps - 1, each
  addition rounded (one `scf.for` fold);
- the total starts at +0 and adds the partials in slot order: phase outermost, then lane.
Local rank u of a plane is row-major over its live (d, h, w) box (`pt_unpack live u`); its word is read at the
cropped physical address of the plane (`pt_address`: row * computed volume + ((d + off_d) * computed_h +
(h + off_h)) * computed_w + w + off_w, wgmma_volume.phase_index), including #38's extended phase 0 (one more
computed width word).

Printed by existing verified passes only (no new pass, rule or trusted text):
- `partial_source`: one `loop.map_output_folds` stage. The outer loop is the reduced row, the inner loop the lane j,
  and the column body holds one readonly fold per plane (the planes are distinct caller views, so they are unrolled
  in the source), each stored at the row-major output address o * lanes + j of its own partial view `<name><p>`;
- `final_source`: one `loop.map_output_folds` stage folding the partial views in slot order: the fold of view p
  starts at the total of view p - 1 (view 0 at +0), which is the same sequence of additions as one fold over the
  slots from +0.
The independent word oracle is kernelbench_l2_common/phase_order_trace.py (#994): it slices the logical output by
parity, so it does not share this module's address arithmetic.
"""
from __future__ import annotations

from math import prod

from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.gemm import stages as G


def planes(g):
    """[(view, computed (D, H, W), offset (d, h, w), live (d, h, w))] of the eight phase planes y0..y7 of g, phase
    p = 4 ad + 2 ah + aw. Every plane must have the same live box (an even logical output)."""
    result = []
    for p, axes in enumerate(WV.axes(g)):
        result.append((f'y{p}', tuple(a.computed for a in axes), tuple(a.offset for a in axes),
                       tuple(a.live for a in axes)))
    lives = {r[3] for r in result}
    if len(lives) != 1 or any(2 * n != o for n, o in zip(next(iter(lives)), g.out)):
        raise ValueError('the phase-order tail needs equal live boxes: an even logical output')
    for view, computed, offset, live in result:
        if any(lv + of > c for lv, of, c in zip(live, offset, computed)):
            raise ValueError(f'{view}: the live box leaves the computed plane')
    return result


def live_box(g):
    return planes(g)[0][3]


def schedule(g, lanes):
    """(lanes, steps) of a plane: lanes * steps = the live words of one plane; refuses a non-dividing lane count."""
    live = prod(live_box(g))
    if lanes <= 0 or live % lanes:
        raise ValueError(f'{lanes} lanes do not divide the {live} live words of a plane')
    return lanes, live // lanes


def emit_rank_address(e, lines, plane, row_base, u, prefix):
    """Lines computing the physical word address of local live rank `u` (an SSA index) of `plane` (an entry of
    `planes`) in the row whose plane base is `row_base`: row_base + ((d + od) * CH + h + oh) * CW + w + ow with
    (d, h, w) = pt_unpack live u. Returns the address name."""
    _, (cd, ch, cw), (od, oh, ow), (ld, lh, lw) = plane
    k = e.index
    p = prefix
    lines += [f'%{p}_w = arith.remui {u}, {k(lw)} : index',
              f'%{p}_dh = arith.divui {u}, {k(lw)} : index',
              f'%{p}_h = arith.remui %{p}_dh, {k(lh)} : index',
              f'%{p}_d = arith.divui %{p}_dh, {k(lh)} : index',
              f'%{p}_dp = arith.muli %{p}_d, {k(ch * cw)} : index',
              f'%{p}_hp = arith.muli %{p}_h, {k(cw)} : index',
              f'%{p}_dhp = arith.addi %{p}_dp, %{p}_hp : index',
              f'%{p}_local = arith.addi %{p}_dhp, %{p}_w : index',
              f'%{p}_at = arith.addi {row_base}, %{p}_local : index']
    start = (od * ch + oh) * cw + ow
    if start:
        lines.append(f'%{p}_address = arith.addi %{p}_at, {k(start)} : index')
        return f'%{p}_address'
    return f'%{p}_at'


def partial_source(name, g, lanes, term, extra_views, output, *, rows=None):
    """The partial stage: for every row o < outer (caller scalar) and lane j < lanes, for every plane p in order,
    output<p>[o*lanes + j] = the FP32 fold from +0 over k < steps of term(word of plane p at local rank
    k*lanes + j). `term(e, views, word, row_element, lines)` emits the elementwise chain of one word (row_element:
    the flat index o * out_plane of the row's first logical word, for channel parameters) and returns its value.
    Returns (source, site, views)."""
    ps = planes(g)
    lanes, steps = schedule(g, lanes)
    rows = g.rows if rows is None else rows
    buffers = [(view, rows * prod(computed)) for view, computed, _, _ in ps] + list(extra_views)
    buffers += [(f'{output}{p}', rows * lanes) for p in range(len(ps))]
    views = G.Views(buffers, ['outer'])
    e = G.Emitter()
    k = e.index
    row = [f'%row_element = arith.muli %o, {k(g.out_plane)} : index']
    for p, (_, computed, _, _) in enumerate(ps):
        row.append(f'%base{p} = arith.muli %o, {k(prod(computed))} : index')
    row.append(f'%out_base = arith.muli %o, {k(lanes)} : index')
    inner = []
    for p, plane in enumerate(ps):
        body = [f'%kl{p} = arith.muli %k{p}, {k(lanes)} : index', f'%u{p} = arith.addi %kl{p}, %j : index']
        address = emit_rank_address(e, body, plane, f'%base{p}', f'%u{p}', f'r{p}')
        body.append(views.load(plane[0], address, f'%word{p}'))
        value = term(e, views, f'%word{p}', '%row_element', body)
        body.append(f'%next{p} = arith.addf %acc{p}, {value} : f32')
        inner += (f'%total{p} = scf.for %k{p} = %zero to {k(steps)} step %one iter_args(%acc{p} = {e.f32(0.0)})'
                  f' -> (f32) {{\n' + G.indent(body, 2) + f'  scf.yield %next{p} : f32\n}}').split('\n')
    inner.append('%out_index = arith.addi %out_base, %j : index')
    inner += [views.store(f'{output}{p}', '%out_index', f'%total{p}') for p in range(len(ps))]
    text = ('      scf.for %o = %zero to %outer step %one {\n' + G.indent(row, 8)
            + f'        scf.for %j = %zero to {k(lanes)} step %one {{\n' + G.indent(inner, 10)
            + '        }\n      }\n')
    root = e.root()
    return G.function(name, views, root, text), len(root), views


def line_source(name, g, value, extra_views, output):
    """A pointwise tail over the logical output in line order, for `loop.map_output_folds`: the outer loop is the
    logical line o = (row * OD + d) * OH + h (caller scalar `outer`), the inner loop the logical width w < OW, and
    the one store is output[o * OW + w], the logical NCDHW index (the checked row-major output address). The row
    setup computes, once per line, the line's base address in each of the eight planes (the same per-plane
    addresses as wgmma_volume.gather: y_p[row * V_p + (d/2 + off_d) CH CW + (h/2 + off_h) CW + off_w]); the column
    loads the eight words at base_p + w/2 and the parities select the one of phase (d mod 2, h mod 2, w mod 2),
    exactly wgmma_volume.gather's word. `value(e, views, word, index, lines)` emits the chain of the logical word at
    flat logical index `index` and returns the stored value. No fold, so the numerical order is the elementwise
    chain's. Returns (source, site, views)."""
    ps = planes(g)
    od_, oh_, ow_ = g.out
    buffers = [(view, g.rows * prod(computed)) for view, computed, _, _ in ps] + list(extra_views)
    buffers.append((output, g.outputs))
    views = G.Views(buffers, ['outer'])
    e = G.Emitter()
    k = e.index
    row = [f'%row = arith.divui %o, {k(od_ * oh_)} : index',
           f'%dh = arith.remui %o, {k(od_ * oh_)} : index',
           f'%d = arith.divui %dh, {k(oh_)} : index',
           f'%h = arith.remui %dh, {k(oh_)} : index',
           f'%dr = arith.remui %d, {k(2)} : index', f'%dq = arith.divui %d, {k(2)} : index',
           f'%hr = arith.remui %h, {k(2)} : index', f'%hq = arith.divui %h, {k(2)} : index',
           '%even_d = arith.cmpi eq, %dr, %zero : index', '%even_h = arith.cmpi eq, %hr, %zero : index',
           f'%out_base = arith.muli %o, {k(ow_)} : index']
    reach = {}
    for p, (_, (cd, ch, cw), (od, oh, ow), _) in enumerate(ps):
        row += [f'%rb{p} = arith.muli %row, {k(cd * ch * cw)} : index',
                f'%dd{p} = arith.muli %dq, {k(ch * cw)} : index',
                f'%hh{p} = arith.muli %hq, {k(cw)} : index',
                f'%dhh{p} = arith.addi %dd{p}, %hh{p} : index',
                f'%lb{p} = arith.addi %rb{p}, %dhh{p} : index']
        # a parity this plane never serves can reach past the plane (as in wgmma_volume.gather): modulo the view
        reach[p] = any((n - 1) // 2 + o >= c for n, o, c in zip(g.out, (od, oh, ow), (cd, ch, cw)))
    body = [f'%wq = arith.divui %j, {k(2)} : index', f'%wr = arith.remui %j, {k(2)} : index',
            '%even_w = arith.cmpi eq, %wr, %zero : index', '%out_index = arith.addi %out_base, %j : index']
    words = []
    for p, (view, computed, (od, oh, ow), _) in enumerate(ps):
        body.append(f'%at{p} = arith.addi %lb{p}, %wq : index')
        start = (od * computed[1] + oh) * computed[2] + ow
        if reach[p]:
            body += [f'%sh{p} = arith.addi %at{p}, {k(start)} : index',
                     f'%a{p} = arith.remui %sh{p}, {k(g.rows * prod(computed))} : index']
        else:
            body.append(f'%a{p} = arith.addi %at{p}, {k(start)} : index')
        body.append(views.load(view, f'%a{p}', f'%x{p}'))
        words.append(f'%x{p}')
    level = []
    for pair in range(4):
        body.append(f'%sw{pair} = arith.select %even_w, {words[2 * pair]}, {words[2 * pair + 1]} : f32')
        level.append(f'%sw{pair}')
    for pair in range(2):
        body.append(f'%shh{pair} = arith.select %even_h, {level[2 * pair]}, {level[2 * pair + 1]} : f32')
    body.append('%word = arith.select %even_d, %shh0, %shh1 : f32')
    result = value(e, views, '%word', '%out_index', body)
    body.append(views.store(output, '%out_index', result))
    text = ('      scf.for %o = %zero to %outer step %one {\n' + G.indent(row, 8)
            + f'        scf.for %j = %zero to {k(ow_)} step %one {{\n' + G.indent(body, 10)
            + '        }\n      }\n')
    root = e.root()
    return G.function(name, views, root, text), len(root), views


def final_source(name, nplanes, lanes, tile, rows, partial, output, epilogue=('plain',), extra_views=()):
    """The final stage: for every row r = o*tile + j (o < outer, a caller scalar; j < tile), output[r] = the FP32
    fold from +0 over the slots p*lanes + l in increasing order of partial<p>[r*lanes + l], spelled as one fold per
    partial view, each starting at the previous one's total. `epilogue` (a stages.emit_epilogue spec) is applied to
    the total before the store. Returns (source, site, views)."""
    buffers = [(f'{partial}{p}', rows * lanes) for p in range(nplanes)] + list(extra_views) + [(output, rows)]
    views = G.Views(buffers, ['outer'])
    e = G.Emitter()
    k = e.index
    row = [f'%base = arith.muli %o, {k(tile * lanes)} : index', f'%out_base = arith.muli %o, {k(tile)} : index']
    inner = [f'%jq = arith.muli %j, {k(lanes)} : index', '%first = arith.addi %base, %jq : index']
    carry = e.f32(0.0)
    for p in range(nplanes):
        body = [f'%e{p} = arith.addi %first, %k{p} : index', views.load(f'{partial}{p}', f'%e{p}', f'%x{p}'),
                f'%next{p} = arith.addf %acc{p}, %x{p} : f32']
        inner += (f'%total{p} = scf.for %k{p} = %zero to {k(lanes)} step %one iter_args(%acc{p} = {carry})'
                  f' -> (f32) {{\n' + G.indent(body, 2) + f'  scf.yield %next{p} : f32\n}}').split('\n')
        carry = f'%total{p}'
    inner.append('%out_index = arith.addi %out_base, %j : index')
    values = G.emit_epilogue(epilogue, e, views, carry, inner)
    inner += [views.store(output, '%out_index', values[0])]
    text = ('      scf.for %o = %zero to %outer step %one {\n' + G.indent(row, 8)
            + f'        scf.for %j = %zero to {k(tile)} step %one {{\n' + G.indent(inner, 10)
            + '        }\n      }\n')
    root = e.root()
    return G.function(name, views, root, text), len(root), views


# ---------------------------------------------------------------------------------------------------------------
# Runner helpers (torch)

def order_note(nplanes, lanes, steps):
    return (f'pt_partials/pt_sum: {nplanes} planes x {lanes} lanes, each slot a fold of {steps} steps from +0 over '
            f'local ranks k*{lanes} + j; the total a fold from +0 of the {nplanes * lanes} slots, phase outermost')


def plane_partials(slots, name, lanes):
    """{name<p>: words} of a trace's slot tensor [..., planes * lanes] in the partial views' row-major layout."""
    rows = slots.reshape(-1, slots.shape[-1])
    planes = rows.shape[1] // lanes
    return {f'{name}{p}': rows[:, p * lanes:(p + 1) * lanes].reshape(-1) for p in range(planes)}


def pt_check_total(torch, partials, total):
    """The second conjunct of PhaseTailFold.pt_check on device words: `total` (one word per row) equals the FP32 fold
    from +0 of the reported partials (a list of [rows, lanes] per plane) in slot order. Raises otherwise."""
    acc = torch.zeros_like(total)
    for plane in partials:
        for j in range(plane.shape[1]):
            acc = acc + plane[:, j]
    if not torch.equal(acc.view(torch.int32), total.view(torch.int32)):
        raise AssertionError('pt_check: the total is not the slot-order fold of the reported partials')
    return {'holds': True, 'rows': int(total.numel()), 'slots': sum(int(p.shape[1]) for p in partials)}


def pt_tree_check_total(torch, partials, total):
    """Replay the tree from reported [rows, lanes] partials in phase order."""
    from bench.kernelbench.l2.common.phase_order_trace import halving_tree_total

    if total.ndim != 1 or total.dtype != torch.float32 or not partials:
        raise ValueError("expected FP32 row totals and at least one plane")
    for plane in partials:
        if (plane.ndim != 2 or plane.shape != partials[0].shape or plane.shape[0] != total.numel()
                or plane.dtype != torch.float32 or plane.device != total.device):
            raise ValueError("expected same-shaped FP32 partial planes on the totals' device")
    slots = torch.cat(partials, dim=1)
    root = halving_tree_total(torch, slots)
    if not torch.equal(root.view(torch.int32), total.view(torch.int32)):
        raise AssertionError("pt_tree_check: total differs from the tree of reported partials")
    return {'holds': True, 'rows': total.numel(), 'slots': slots.shape[1]}
