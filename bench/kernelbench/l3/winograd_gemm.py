"""Unfused Winograd F(2x2, 3x3) convolution (family_conv 'conv_winograd_gemm'): the operations of the #466 source
(bench/kernelbench/l1/conv/conv_transpose_common/winograd.py) split into four kernels, each admitted by an
existing pass, so the channel sums run as one batched tiled GEMM instead of 32-channel slices with the
transforms recomputed per output:

  U   (weights)  U_xi[oc][ic] = (G g G^T)[a][b] of g[k][l] = w[oc, ic, k, l]           loop.parallelize, 16 stores
  V   (input)    V_xi[ic][t]  = (B^T d B)[a][b] of the 4x4 patch d of tile t              loop.parallelize, 16 stores
  M   (GEMM)     M_xi[oc][t]  = fma chain over ic ascending from +0 of U_xi[oc][ic] * V_xi[ic][t]
                 one contraction.ordered_fp32_tiles launch over the 16 xi = (a, b) as batches (LayoutShape:
                 A = U rows (xi, oc) flattened, B = V batched per xi, C = M rows (xi, oc); batch rows OC)
  out (output)   y[b, oc, oh, ow] = tail((A^T M A)[oh mod 2][ow mod 2] (+ bias[oc]))       loop.parallelize

Tiles t = (b, th, tw) cover OH x OW in 2x2 output tiles (TH = ceil(OH/2), TW = ceil(OW/2)); the patch of tile
(th, tw) is d[m][n] = x[b, ic, 2th + m - p, 2tw + n - p], +0 outside the input (`select(inside, load, +0)`, the
address wrapped into the plane with remui as in the source). Each U, V word, each chain of M and each output
is computed by exactly the FP32 operations of the #466 source in its order (subf/addf/mulf by 0.5 for the
transforms, one fma per channel from +0, the A^T M A sums, then + bias and the tail as conv_winograd's gather),
and the product u*v is the source's v*u (an FMA's product is exact and commutes). So the outputs are the
conv_winograd plan's words; against the construction order they are 'reordered' (allclose 1e-4).

Workspaces: U (16*OC*IC), V (16*IC*T), M (16*OC*T) words; every index stays below 2^31.
"""
from __future__ import annotations

import math

import lower
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

BT_ROWS = ((0, 2, True), (1, 2, False), (2, 1, True), (1, 3, True))   # rows of B^T: (first, second, subtract)
XIS = [(a, b) for a in range(4) for b in range(4)]
INDEX_LIMIT = 1 << 31
# GEMM tiles (ordered_fp32_tiles, batched: BM divides OC): the family_conv GEMM tiles, widest first
TILES = [(128, 128, 16, 32, 64, 4, 2), (64, 128, 16, 32, 64, 4, 1), (128, 64, 16, 32, 32, 4, 2),
         (64, 64, 16, 32, 32, 4, 1), (128, 128, 8, 32, 64, 4, 1), (64, 64, 8, 32, 32, 4, 1),
         (64, 32, 16, 32, 32, 4, 1), (32, 64, 8, 16, 32, 4, 1), (32, 32, 16, 32, 32, 4, 1),
         (16, 64, 8, 16, 64, 2, 1)]
BLOCKS = (128, 256, 512)


def tiling(g):
    oh, ow = g.out
    return -(-oh // 2), -(-ow // 2)


def tiles_of(g):
    th, tw = tiling(g)
    return g.batch * th * tw


def words(g):
    t = tiles_of(g)
    return {'u': 16 * g.oc * g.ic, 'v': 16 * g.ic * t, 'm': 16 * g.oc * t}


def ok(g):
    if not (g.unit and g.kernel == (3, 3) and all(p <= 1 for p in g.padding)):
        return False
    h, w = g.spatial
    if min(h, w) < 2:
        return False
    return max(words(g).values()) < INDEX_LIMIT and g.inputs < INDEX_LIMIT and g.outputs < INDEX_LIMIT


def gemm_tiles(g):
    t = tiles_of(g)
    return [list(x) for x in TILES if g.oc % x[0] == 0 and x[1] <= t]


def plans(g):
    if not ok(g):
        return []
    tiles = gemm_tiles(g)
    return [{'kind': 'conv_winograd_gemm', 'tile': tiles[0], 'block': 256}] if tiles else []


def moves(g, plan):
    result = [dict(plan, tile=t) for t in gemm_tiles(g) if t != plan['tile']]
    result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    return result


def weight_kernel(g, w, u_ws, block, fc, *, single_buf=False):
    """U_xi[oc][ic] at %i = oc*IC + ic, one store per xi into its own slice of the U workspace."""
    n = g.oc * g.ic
    n_w = g.weights

    def lines(body):
        if single_buf:
            c0, c1, c2, c3 = body.index(0), body.index(1), body.index(2), body.index(3)
            out = [f'%xi = arith.divui %i, {body.index(n)} : index',
                   f'%elem = arith.remui %i, {body.index(n)} : index',
                   f'%a = arith.divui %xi, {body.index(4)} : index',
                   f'%b_xi = arith.remui %xi, {body.index(4)} : index',
                   f'%wb = arith.muli %elem, {body.index(9)} : index',
                   f'%eq0_a = arith.cmpi eq, %a, {c0} : index',
                   f'%eq2_a = arith.cmpi eq, %a, {c2} : index',
                   f'%eq3_a = arith.cmpi eq, %a, {c3} : index',
                   f'%eq0_b = arith.cmpi eq, %b_xi, {c0} : index',
                   f'%eq2_b = arith.cmpi eq, %b_xi, {c2} : index',
                   f'%eq3_b = arith.cmpi eq, %b_xi, {c3} : index']
            for k in range(3):
                for l in range(3):
                    off = 3 * k + l
                    if off:
                        out.append(f'%ga{k}{l} = arith.addi %wb, {body.index(off)} : index')
                    address = f'%ga{k}{l}' if off else '%wb'
                    out.append(f'%g{k}{l} = memref.load %w[{address}] : memref<{n_w}xf32>')
            half = body.f32(0x3F000000)
            ta = []
            for l in range(3):
                out += [f'%te{l} = arith.addf %g0{l}, %g2{l} : f32',
                        f'%t1f{l} = arith.addf %te{l}, %g1{l} : f32',
                        f'%t2f{l} = arith.subf %te{l}, %g1{l} : f32',
                        f'%tmidf{l} = arith.select %eq2_a, %t2f{l}, %t1f{l} : f32',
                        f'%tmid{l} = arith.mulf %tmidf{l}, {half} : f32',
                        f'%ta0{l} = arith.select %eq0_a, %g0{l}, %tmid{l} : f32',
                        f'%ta{l} = arith.select %eq3_a, %g2{l}, %ta0{l} : f32']
                ta.append(f'%ta{l}')
            out += [f'%ue = arith.addf {ta[0]}, {ta[2]} : f32',
                    f'%u1f = arith.addf %ue, {ta[1]} : f32',
                    f'%u2f = arith.subf %ue, {ta[1]} : f32',
                    '%umidf = arith.select %eq2_b, %u2f, %u1f : f32',
                    f'%umid = arith.mulf %umidf, {half} : f32',
                    f'%u0 = arith.select %eq0_b, {ta[0]}, %umid : f32',
                    f'%u_res = arith.select %eq3_b, {ta[2]}, %u0 : f32',
                    f'memref.store %u_res, %u[%i] : memref<{16 * n}xf32>']
            return out
        else:
            out = [f'%wb = arith.muli %i, {body.index(9)} : index']
        for k in range(3):
            for l in range(3):
                off = 3 * k + l
                if off:
                    out.append(f'%ga{k}{l} = arith.addi %wb, {body.index(off)} : index')
                address = f'%ga{k}{l}' if off else '%wb'
                out.append(f'%g{k}{l} = memref.load %w[{address}] : memref<{n_w}xf32>')
        half = body.f32(0x3F000000)
        t = {}
        for l in range(3):
            t[0, l], t[3, l] = f'%g0{l}', f'%g2{l}'
            out.append(f'%te{l} = arith.addf %g0{l}, %g2{l} : f32')
            for a in (1, 2):
                out += [f'%tf{a}{l} = arith.{"addf" if a == 1 else "subf"} %te{l}, %g1{l} : f32',
                        f'%t{a}{l} = arith.mulf %tf{a}{l}, {half} : f32']
                t[a, l] = f'%t{a}{l}'
        u = {}
        for a in range(4):
            u[a, 0], u[a, 3] = t[a, 0], t[a, 2]
            out.append(f'%ue{a} = arith.addf {t[a, 0]}, {t[a, 2]} : f32')
            for b in (1, 2):
                out += [f'%uf{a}{b} = arith.{"addf" if b == 1 else "subf"} %ue{a}, {t[a, 1]} : f32',
                        f'%u{a}{b} = arith.mulf %uf{a}{b}, {half} : f32']
                u[a, b] = f'%u{a}{b}'
        for a, b in XIS:
            out.append(f'memref.store {u[a, b]}, %u_{a}{b}[%i] : memref<{n}xf32>')
        return out
    if single_buf:
        buffers = [('w', n_w, 'in'), ('u', 16 * n, 'out')]
        arguments = [('buffer', *w), ('buffer', *u_ws)]
        return flat_kernel(fc, 'conv_wgg_weight', buffers, lines, 16 * n, block, arguments, {**g.notes(), 'stage': 'weight'})
    else:
        buffers = [('w', n_w, 'in')] + [(f'u_{a}{b}', n, 'out') for a, b in XIS]
        if isinstance(u_ws, list):
            arguments = [('buffer', *w)] + [('buffer', u, 0) for u in u_ws]
        else:
            arguments = [('buffer', *w)] + [('buffer', u_ws[0], u_ws[1] + x * n) for x in range(16)]
    return flat_kernel(fc, 'conv_wgg_weight', buffers, lines, n, block, arguments, {**g.notes(), 'stage': 'weight'})


def input_kernel(g, x, v_ws, block, fc, *, single_buf=False):
    """V_xi[ic][t] at %i = ic*T + t, t = (b*TH + th)*TW + tw; one store per xi into its own slice of V."""
    th_n, tw_n = tiling(g)
    t_n = tiles_of(g)
    n = g.ic * t_n
    h, w = g.spatial
    ph, pw = g.padding
    n_x = g.inputs

    def lines(body):
        if single_buf:
            # 4-load direct-coordinate Winograd input transform: for each plane xi = 4*a + b,
            # V[a,b] = (d[ia1,jb1] +/- d[ia2,jb1]) +/- (d[ia1,jb2] +/- d[ia2,jb2]) depends on only
            # 4 input pixels instead of all 16 (4x less HBM traffic, bit-identical FP32 result).
            out = [f'%xi = arith.divui %i, {body.index(n)} : index',
                   f'%elem = arith.remui %i, {body.index(n)} : index',
                   f'%a = arith.divui %xi, {body.index(4)} : index',
                   f'%b_xi = arith.remui %xi, {body.index(4)} : index',
                   f'%t = arith.remui %elem, {body.index(t_n)} : index',
                   f'%ic = arith.divui %elem, {body.index(t_n)} : index',
                   f'%tw = arith.remui %t, {body.index(tw_n)} : index', f'%r1 = arith.divui %t, {body.index(tw_n)} : index',
                   f'%th = arith.remui %r1, {body.index(th_n)} : index', f'%b = arith.divui %r1, {body.index(th_n)} : index',
                   f'%bc0 = arith.muli %b, {body.index(g.ic)} : index', '%bc = arith.addi %bc0, %ic : index',
                   f'%base = arith.muli %bc, {body.index(h * w)} : index',
                   f'%h0 = arith.muli %th, {body.index(2)} : index', f'%w0 = arith.muli %tw, {body.index(2)} : index']
            # Map a, b_xi in {0,1,2,3} -> (i1, i2, is_sub):
            # 0:(0,2,T), 1:(1,2,F), 2:(2,1,T), 3:(1,3,T)
            c0, c1, c2, c3 = body.index(0), body.index(1), body.index(2), body.index(3)
            for tag, idx_v, start, pad, extent in (('h', '%a', '%h0', ph, h), ('w', '%b_xi', '%w0', pw, w)):
                out += [f'%eq0_{tag} = arith.cmpi eq, {idx_v}, {c0} : index',
                        f'%eq1_{tag} = arith.cmpi eq, {idx_v}, {c1} : index',
                        f'%eq2_{tag} = arith.cmpi eq, {idx_v}, {c2} : index',
                        f'%eq3_{tag} = arith.cmpi eq, {idx_v}, {c3} : index',
                        f'%i1a_{tag} = arith.select %eq0_{tag}, {c0}, {c1} : index',
                        f'%i1_{tag} = arith.select %eq2_{tag}, {c2}, %i1a_{tag} : index',
                        f'%i2a_{tag} = arith.select %eq2_{tag}, {c1}, {c2} : index',
                        f'%i2_{tag} = arith.select %eq3_{tag}, {c3}, %i2a_{tag} : index']
                for k_i, iv in (('1', f'%i1_{tag}'), ('2', f'%i2_{tag}')):
                    p = f'%p{tag}{k_i}'
                    out += [f'{p} = arith.addi {start}, {iv} : index',
                            f'%lo{tag}{k_i} = arith.cmpi uge, {p}, {body.index(pad)} : index',
                            f'%hi{tag}{k_i} = arith.cmpi ult, {p}, {body.index(extent + pad)} : index',
                            f'%in{tag}{k_i} = arith.andi %lo{tag}{k_i}, %hi{tag}{k_i} : i1',
                            f'%s{tag}{k_i} = arith.addi {p}, {body.index(extent - pad)} : index',
                            f'%c{tag}{k_i} = arith.remui %s{tag}{k_i}, {body.index(extent)} : index']
                    if tag == 'h':
                        out.append(f'%o{tag}{k_i} = arith.muli %c{tag}{k_i}, {body.index(w)} : index')
            zero = body.f32(0)
            for r_i in ('1', '2'):
                for c_i in ('1', '2'):
                    out += [f'%in_{r_i}{c_i} = arith.andi %inh{r_i}, %inw{c_i} : i1',
                            f'%off_{r_i}{c_i} = arith.addi %oh{r_i}, %cw{c_i} : index',
                            f'%addr_{r_i}{c_i} = arith.addi %base, %off_{r_i}{c_i} : index',
                            f'%ld_{r_i}{c_i} = memref.load %x[%addr_{r_i}{c_i}] : memref<{n_x}xf32>',
                            f'%d_{r_i}{c_i} = arith.select %in_{r_i}{c_i}, %ld_{r_i}{c_i}, {zero} : f32']
            out += ['%s1_add = arith.addf %d_11, %d_21 : f32',
                    '%s1_sub = arith.subf %d_11, %d_21 : f32',
                    '%s1 = arith.select %eq1_h, %s1_add, %s1_sub : f32',
                    '%s2_add = arith.addf %d_12, %d_22 : f32',
                    '%s2_sub = arith.subf %d_12, %d_22 : f32',
                    '%s2 = arith.select %eq1_h, %s2_add, %s2_sub : f32',
                    '%v_add = arith.addf %s1, %s2 : f32',
                    '%v_sub = arith.subf %s1, %s2 : f32',
                    '%v_res = arith.select %eq1_w, %v_add, %v_sub : f32',
                    f'memref.store %v_res, %v[%i] : memref<{16 * n}xf32>']
            return out
        out = [f'%t = arith.remui %i, {body.index(t_n)} : index', f'%ic = arith.divui %i, {body.index(t_n)} : index',
               f'%tw = arith.remui %t, {body.index(tw_n)} : index', f'%r1 = arith.divui %t, {body.index(tw_n)} : index',
               f'%th = arith.remui %r1, {body.index(th_n)} : index', f'%b = arith.divui %r1, {body.index(th_n)} : index',
               f'%bc0 = arith.muli %b, {body.index(g.ic)} : index', '%bc = arith.addi %bc0, %ic : index',
               f'%base = arith.muli %bc, {body.index(h * w)} : index',
               f'%h0 = arith.muli %th, {body.index(2)} : index', f'%w0 = arith.muli %tw, {body.index(2)} : index']
        for axis, start, pad, extent in (('h', '%h0', ph, h), ('w', '%w0', pw, w)):
            for m in range(4):
                p = f'%p{axis}{m}'
                out.append(f'{p} = arith.addi {start}, {body.index(m)} : index' if m else f'{p} = arith.addi {start}, %zero : index')
                # inside: pad <= p < extent + pad; the coordinate (p + extent - pad) mod extent (no subtraction)
                out += [f'%lo{axis}{m} = arith.cmpi uge, {p}, {body.index(pad)} : index',
                        f'%hi{axis}{m} = arith.cmpi ult, {p}, {body.index(extent + pad)} : index',
                        f'%in{axis}{m} = arith.andi %lo{axis}{m}, %hi{axis}{m} : i1',
                        f'%s{axis}{m} = arith.addi {p}, {body.index(extent - pad)} : index',
                        f'%c{axis}{m} = arith.remui %s{axis}{m}, {body.index(extent)} : index']
                if axis == 'h':
                    out.append(f'%o{axis}{m} = arith.muli %ch{m}, {body.index(w)} : index')
        zero = body.f32(0)
        for m in range(4):
            for n_ in range(4):
                out += [f'%in{m}{n_} = arith.andi %inh{m}, %inw{n_} : i1',
                        f'%off{m}{n_} = arith.addi %oh{m}, %cw{n_} : index',
                        f'%a{m}{n_} = arith.addi %base, %off{m}{n_} : index',
                        f'%l{m}{n_} = memref.load %x[%a{m}{n_}] : memref<{n_x}xf32>',
                        f'%d{m}{n_} = arith.select %in{m}{n_}, %l{m}{n_}, {zero} : f32']
        for a in range(4):
            ia1, ia2, sa = BT_ROWS[a]
            for n_ in range(4):
                out.append(f'%s{a}{n_} = arith.{"subf" if sa else "addf"} %d{ia1}{n_}, %d{ia2}{n_} : f32')
        for a in range(4):
            for b in range(4):
                jb1, jb2, sb = BT_ROWS[b]
                out.append(f'%v{a}{b} = arith.{"subf" if sb else "addf"} %s{a}{jb1}, %s{a}{jb2} : f32')
        for a, b in XIS:
            out.append(f'memref.store %v{a}{b}, %v_{a}{b}[%i] : memref<{n}xf32>')
        return out
    if single_buf:
        buffers = [('x', n_x, 'in'), ('v', 16 * n, 'out')]
        arguments = [('buffer', *x), ('buffer', *v_ws)]
        return flat_kernel(fc, 'conv_wgg_input', buffers, lines, 16 * n, block, arguments, {**g.notes(), 'stage': 'input'})
    else:
        buffers = [('x', n_x, 'in')] + [(f'v_{a}{b}', n, 'out') for a, b in XIS]
        if isinstance(v_ws, list):
            arguments = [('buffer', *x)] + [('buffer', v, 0) for v in v_ws]
        else:
            arguments = [('buffer', *x)] + [('buffer', v_ws[0], v_ws[1] + k * n) for k in range(16)]
    return flat_kernel(fc, 'conv_wgg_input', buffers, lines, n, block, arguments, {**g.notes(), 'stage': 'input'})


def output_kernel(g, m_ws, out, bias, tail, block, fc):
    """y[b, oc, oh, ow]: the 16 M words of its tile, A^T M A as the source's tail, + bias, the tail."""
    oh_n, ow_n = g.out
    th_n, tw_n = tiling(g)
    t_n = tiles_of(g)
    n_m = 16 * g.oc * t_n
    n_out = g.outputs

    plane_m = g.oc * t_n
    separate = isinstance(m_ws, list)

    def lines(body):
        out_lines = [f'%ow = arith.remui %i, {body.index(ow_n)} : index', f'%r1 = arith.divui %i, {body.index(ow_n)} : index',
                     f'%oh = arith.remui %r1, {body.index(oh_n)} : index', f'%r2 = arith.divui %r1, {body.index(oh_n)} : index',
                     f'%ch = arith.remui %r2, {body.index(g.oc)} : index', f'%b = arith.divui %r2, {body.index(g.oc)} : index',
                     f'%th = arith.divui %oh, {body.index(2)} : index', f'%tw = arith.divui %ow, {body.index(2)} : index',
                     f'%t0 = arith.muli %b, {body.index(th_n)} : index', '%t1 = arith.addi %t0, %th : index',
                     f'%t2 = arith.muli %t1, {body.index(tw_n)} : index', '%t = arith.addi %t2, %tw : index',
                     f'%mo = arith.muli %ch, {body.index(t_n)} : index', '%mb = arith.addi %mo, %t : index']
        if separate:
            for a, b in XIS:
                out_lines.append(f'%m{a}{b} = memref.load %m_{a}{b}[%mb] : memref<{plane_m}xf32>')
        else:
            for k, (a, b) in enumerate(XIS):
                if k:
                    out_lines.append(f'%ma{a}{b} = arith.addi %mb, {body.index(k * g.oc * t_n)} : index')
                address = f'%ma{a}{b}' if k else '%mb'
                out_lines.append(f'%m{a}{b} = memref.load %mws[{address}] : memref<{n_m}xf32>')
        for j in range(4):
            out_lines += [f'%r0e{j} = arith.addf %m0{j}, %m1{j} : f32', f'%r0{j} = arith.addf %r0e{j}, %m2{j} : f32',
                          f'%r1e{j} = arith.subf %m1{j}, %m2{j} : f32', f'%r1{j} = arith.subf %r1e{j}, %m3{j} : f32']
        for q in range(2):
            out_lines += [f'%y{q}0e = arith.addf %r{q}0, %r{q}1 : f32', f'%y{q}0 = arith.addf %y{q}0e, %r{q}2 : f32',
                          f'%y{q}1e = arith.subf %r{q}1, %r{q}2 : f32', f'%y{q}1 = arith.subf %y{q}1e, %r{q}3 : f32']
        out_lines += [f'%pr = arith.remui %oh, {body.index(2)} : index', f'%qr = arith.remui %ow, {body.index(2)} : index',
                      '%p0 = arith.cmpi eq, %pr, %zero : index', '%q0 = arith.cmpi eq, %qr, %zero : index',
                      '%yr0 = arith.select %q0, %y00, %y01 : f32', '%yr1 = arith.select %q0, %y10, %y11 : f32',
                      '%y = arith.select %p0, %yr0, %yr1 : f32']
        value = '%y'
        if bias is not None:
            out_lines += [f'%bv = memref.load %bias[%ch] : memref<{g.oc}xf32>', '%biased = arith.addf %y, %bv : f32']
            value = '%biased'
        more, value = fc.tail_lines(body, value, tail)
        return out_lines + more + [f'memref.store {value}, %out[%i] : memref<{n_out}xf32>']
    if separate:
        buffers = [(f'm_{a}{b}', plane_m, 'in') for a, b in XIS] + [('out', n_out, 'out')] + ([('bias', g.oc, 'in')] if bias is not None else [])
        arguments = [('buffer', m, 0) for m in m_ws] + [('buffer', *out)] + ([('buffer', *bias)] if bias is not None else [])
    else:
        buffers = [('mws', n_m, 'in'), ('out', n_out, 'out')] + ([('bias', g.oc, 'in')] if bias is not None else [])
        arguments = [('buffer', *m_ws), ('buffer', *out)] + ([('buffer', *bias)] if bias is not None else [])
    return flat_kernel(fc, 'conv_wgg_output', buffers, lines, n_out, block, arguments,
                       {**g.notes(), 'stage': 'output', 'tail': list(tail)})


def gemm_kernel(g, u_ws, v_ws, m_ws, tile, fc, *, tf32_bmm=None):
    t_n = tiles_of(g)
    m, n, k = 16 * g.oc, t_n, g.ic
    if tf32_bmm and g.oc >= 16 and t_n >= 16 and g.ic >= 16 and g.ic <= 16384:
        import family_bmm
        binfo = {
            'family': 'bmm', 'batches': 16, 'm': m, 'batch_rows': g.oc, 'n': n, 'k': k,
            'b_transposed': False, 'a': u_ws, 'b': v_ws, 'out': m_ws,
        }
        kern = family_bmm.tf32_mma_bmm_kernel(binfo, {'variant': tf32_bmm, 'schedule': 'auto'}, m_ws)
        kern.notes.update({**g.notes(), 'stage': 'gemm'})
        return kern
    shape = LayoutShape(m, n, k, 'conv_wgg_gemm', batch_rows=g.oc)
    sizes = shape.sizes
    witness = lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, n, k])
    return fc.kernel('conv_wgg_gemm', shape.source(arith='fma'), shape.contract(), witness,
                     [('contraction.ordered_fp32_tiles', [], list(tile), [])],
                     [('buffer', *u_ws), ('buffer', *v_ws), ('buffer', *m_ws), ('integer', m), ('integer', n),
                      ('integer', k)], {**g.notes(), 'stage': 'gemm', 'tile': list(tile)})


def flat_kernel(fc, name, buffers, lines, count, block, arguments, notes):
    body = fc.Body()
    text_lines = lines(body)
    root = body.root()
    params = ', '.join(f'%{b}: memref<{w}xf32>' for b, w, _ in buffers)
    source = (fc.HEADER + f'    gpu.func @{name}({params}, %count: index) kernel {{\n' + fc.indent(root, 6) +
              '      scf.for %i = %zero to %count step %one {\n' + fc.indent(text_lines, 8) + '      }\n' + fc.FOOTER)
    sizes = [(w, role) for _, w, role in buffers]
    return fc.kernel(name, source.encode(), fc.flat_contract(sizes, count), fc.flat_witness(sizes),
                     [('loop.parallelize', [len(root)], [min(65535, math.ceil(count / block)), block], [])],
                     arguments + [('integer', count)], notes)


def gemm_plane_kernel(g, u_name, v_name, m_name, tile, fc, plane_idx):
    t_n = tiles_of(g)
    m, n, k = g.oc, t_n, g.ic
    shape = LayoutShape(m, n, k, 'conv_wgg_gemm_plane', batch_rows=0)
    sizes = shape.sizes
    witness = lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, n, k])
    return fc.kernel(f'conv_wgg_gemm_p{plane_idx}', shape.source(arith='fma'), shape.contract(), witness,
                     [('contraction.ordered_fp32_tiles', [], list(tile), [])],
                     [('buffer', u_name, 0), ('buffer', v_name, 0), ('buffer', m_name, 0),
                      ('integer', m), ('integer', n), ('integer', k)],
                     {**g.notes(), 'stage': 'gemm', 'plane': plane_idx, 'tile': list(tile)})


def kernels(g, info, plan, tail, out, *, separate_planes=False):
    import family_conv as fc
    if not ok(g) or list(plan['tile']) not in gemm_tiles(g):
        raise lower.Unsupported('conv_winograd_gemm', 'not a 3x3 stride-1 one-group convolution with padding <= 1 '
                                'and an admissible tile')
    w = words(g)
    block = plan['block']
    t_n = tiles_of(g)
    bm, bn = int(plan['tile'][0]), int(plan['tile'][1])
    ctas_per_plane = math.ceil(g.oc / bm) * math.ceil(t_n / bn)
    tf32_bmm = plan.get('tf32_bmm')
    if separate_planes and ctas_per_plane >= 256 and not tf32_bmm:
        # 16 separate plane workspaces: preserves the 16-store N-thread weight/input transforms
        # (4x fewer input loads, 16x fewer weight loads, 45x fewer int divisions than single_buf)
        # while giving PipelineProgram.v distinct memref.allocs for every plane.
        pu, pv, pm = w['u'] // 16, w['v'] // 16, w['m'] // 16
        u_names = [f'ws:conv-wgg-u-{k}:{pu}' for k in range(16)]
        v_names = [f'ws:conv-wgg-v-{k}:{pv}' for k in range(16)]
        m_names = [f'ws:conv-wgg-m-{k}:{pm}' for k in range(16)]
        ks = [weight_kernel(g, info['b'], u_names, block, fc, single_buf=False),
              input_kernel(g, info['a'], v_names, block, fc, single_buf=False),
              *[gemm_plane_kernel(g, u_names[k], v_names[k], m_names[k], plan['tile'], fc, k) for k in range(16)],
              output_kernel(g, m_names, out, info['bias'] if g.bias else None, tail, block, fc)]
        ws = {**{nm: pu for nm in u_names}, **{nm: pv for nm in v_names}, **{nm: pm for nm in m_names}}
    elif separate_planes:
        # Single-buffer weight/input transforms (one 16*N output memref each) so
        # PipelineProgram.v derives pairwise separations while keeping 1 batched GEMM launch.
        names = {r: f'ws:conv-wgg-{r}:{n}' for r, n in w.items()}
        u_ws, v_ws, m_ws = ((names[r], 0) for r in ('u', 'v', 'm'))
        ks = [weight_kernel(g, info['b'], u_ws, block, fc, single_buf=True),
              input_kernel(g, info['a'], v_ws, block, fc, single_buf=True),
              gemm_kernel(g, u_ws, v_ws, m_ws, plan['tile'], fc, tf32_bmm=tf32_bmm),
              output_kernel(g, m_ws, out, info['bias'] if g.bias else None, tail, block, fc)]
        ws = {names[r]: n for r, n in w.items()}
    else:
        names = {r: f'ws:conv-wgg-{r}:{n}' for r, n in w.items()}
        u_ws, v_ws, m_ws = ((names[r], 0) for r in ('u', 'v', 'm'))
        ks = [weight_kernel(g, info['b'], u_ws, block, fc), input_kernel(g, info['a'], v_ws, block, fc),
              gemm_kernel(g, u_ws, v_ws, m_ws, plan['tile'], fc, tf32_bmm=tf32_bmm),
              output_kernel(g, m_ws, out, info['bias'] if g.bias else None, tail, block, fc)]
        ws = {names[r]: n for r, n in w.items()}
    for k in ks:
        k.notes = {**k.notes, 'tail': list(tail)}
    return ks, ws
