"""FFT convolution (family_conv 'conv_fft'): a pipeline of exact FP32 kernels that the existing passes admit.

The convolution y[b, oc, oh, ow] = bias[oc] + sum_{ic, kh, kw} xp[b, ic, oh + kh, ow + kw] w[oc, ic, kh, kw] (xp the
zero-padded input; stride 1, dilation 1, one group) is a circular correlation on N x N planes whenever the padded
extent fits (H + 2p <= N): no output reads a wrapped word. Per frequency f = (fh, fw), fw <= N/2 (real input:
Hermitian along w), Y_f = X_f conj(W_f), and y is the real inverse transform cropped to OH x OW. Every transform is
a product with constant twiddle matrices, so the pipeline is GEMMs of contraction.ordered_fp32_tiles (the template
forms of analyses/ordered_gemm/GemmSourceTemplate.v: row-major or transposed A, batched A and B, a shared operand
as a zero batch stride) and flat copies of loop.parallelize:

  tab      c[m] = cos(2 pi m / N), m < N: an FP32 select chain (exact octant symmetries)
  dw g h d g2   the twiddle matrices, gathered from c by index arithmetic (sin = cos shifted by N/4)
  F1       T1[(p, h)][(part, q)] = sum_w x[p, h, w] Dw[(part, q)][w]      the w-transform of each row, packed:
           q < N/2 complex columns, q = 0 carrying fw = 0 (real) and fw = N/2 (imaginary slot); p = (b, ic)
  F2       X'[(p, q)][(fh, part)] = sum_{(h, part')} T1 G                  the h-transform (A transposed, batched
           by plane; G shared: SB = 0)
  copy     Xt[(s, fh)][b][(ic, part)] = X'[(b, ic, q = s + 1)][(fh, part)]   re-laid out per frequency slot s
  edge     the last two slots, fw = N/2 and fw = 0, unpacked from q = 0 as (z(fh) -+ conj z(-fh)) / 2 (and / i)
  weight   A = the filter's w-transform (a fold over KW), then Wt[(f, (pn, oc))][(ic, pk)], its h-transform with
           the complex product's signs folded in (a fold over (KH, part) with G2): rows (re, oc) are [Re W, Im W],
           rows (im, oc) [-Im W, Re W] (loop.map_output_folds)
  CG       Z'[(f, n)][b] = sum_k Wt[f][n][k] Xt[f][b][k]                   the complex channel product as one real
           GEMM per frequency (batched A and transposed batched B)
  I1       U[(s, (part, oh))][(oc, b)] = sum_{(fh, part')} H Z'            the inverse h-transform (H replicated per
           slot, Z' a batched row-major B; oh over all N rows, so that the tile rows divide the batch rows)
  I2       y'[(oh, oc, b)][ow] = sum_{(s, part)} U D                       the inverse real w-transform with the
           Hermitian weights and 1/N^2 folded into D (A transposed, batched by oh; D shared: SB = 0; OW padded
           to a multiple of 16 columns)
  out      y[b, oc, oh, ow] = tail(y'[oh][oc][b][ow] + bias[oc])

Frequency slots: s < N/2 - 1 holds fw = s + 1, then fw = N/2, then fw = 0 (fw = (s + 1) mod (N/2 + 1)), so the
two unpacked edges are adjacent. Workspaces: T1, X' and A live in U's buffer and Xt, Wt in y''s (each dead before
the later one is written); the twiddle matrices share one small buffer.

Every word is a strict FP32 chain (FMA folds from +0, exact halvings, one bias add), in another order than the
direct convolution: numerics class 'reordered', checked by allclose(1e-4, 1e-4) against the strict baseline.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import struct

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


def f32_word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


# ---------------------------------------------------------------- the batched GEMM forms

@dataclass(frozen=True)
class Gemm:
    """C[r*N + c] = sum_k A(r, k) * B(r, c, k), k ascending from +0 by FMA, over the template forms:

      A row-major  (a_t False): A[(r/RB)*SA + (r mod RB)*PA + k]   (unbatched: A[r*PA + k])
      A transposed (a_t True):  A[k*PA + (r/RB)*SA + r mod RB]     (unbatched: A[k*PA + r])
      B transposed (b_t True):  B[(r/RB)*SB + c*PB + k]            (unbatched: B[c*PB + k])
      B row-major  (b_t False): B[(r/RB)*SB + k*N + c]             (unbatched: B[k*N + c])

    `rb` > 0 is batched (B always carries the batch; `sa` None: an unbatched A). SB = 0 or SA = 0 shares an
    operand across batches. Word counts of the views are explicit; C has rows*N words."""
    rows: int
    n: int
    k: int
    pa: int
    a_words: int
    b_words: int
    a_t: bool = False
    b_t: bool = True
    pb: int = 0
    rb: int = 0
    sa: int | None = None
    sb: int = 0
    name: str = 'fft_gemm'

    @property
    def c_words(self):
        return self.rows * self.n

    def source(self):
        a, b, c = self.a_words, self.b_words, self.c_words
        batched, ab = self.rb > 0, self.rb > 0 and self.sa is not None
        constants = [f'%pa = arith.constant {self.pa} : index', f'%n = arith.constant {self.n} : index']
        if self.b_t:
            constants.append(f'%pb = arith.constant {self.pb} : index')
        if batched:
            constants += [f'%rb = arith.constant {self.rb} : index', f'%sb = arith.constant {self.sb} : index']
        if ab:
            constants.append(f'%sa = arith.constant {self.sa} : index')
        row = []
        if batched:
            row += ['%bq = arith.divui %row, %rb : index', '%bbat = arith.muli %bq, %sb : index']
        if ab:
            row += ['%ar = arith.remui %row, %rb : index', '%abat = arith.muli %bq, %sa : index']
            if not self.a_t:
                row += ['%arp = arith.muli %ar, %pa : index', '%a_base = arith.addi %abat, %arp : index']
            else:
                row += ['%a_base = arith.addi %abat, %ar : index']
        elif not self.a_t:
            row.append('%a_base = arith.muli %row, %pa : index')
        row.append('%c_base = arith.muli %row, %n : index')
        if self.a_t:
            body = ['%a_kp = arith.muli %inner, %pa : index',
                    f'%a_index = arith.addi %a_kp, {"%a_base" if ab else "%row"} : index']
        else:
            body = ['%a_index = arith.addi %a_base, %inner : index']
        b_in = '%b_in' if batched else '%b_index'
        if self.b_t:
            body += ['%b_base = arith.muli %column, %pb : index', f'{b_in} = arith.addi %b_base, %inner : index']
        else:
            body += ['%b_base = arith.muli %inner, %n : index', f'{b_in} = arith.addi %b_base, %column : index']
        if batched:
            body.append('%b_index = arith.addi %bbat, %b_in : index')
        body += [f'%av = memref.load %a[%a_index] : memref<{a}xf32>', f'%bv = memref.load %b[%b_index] : memref<{b}xf32>',
                 '%next = math.fma %av, %bv, %carry : f32']
        return (HEADER + f'''    gpu.func @{self.name}(%a: memref<{a}xf32>,
        %b: memref<{b}xf32>, %c: memref<{c}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
''' + indent(constants, 6) + '''      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {
''' + indent(row, 8) + '''        scf.for %column = %zero to %n step %one {
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
''' + indent(body, 12) + f'''            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{c}xf32>
        }}
      }}
''' + FOOTER).encode()

    def contract(self):
        sizes = (4 * self.a_words, 4 * self.b_words, 4 * self.c_words)
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.rows}, {'argument': 4, 'lower': self.n, 'upper': self.n},
                            {'argument': 5, 'lower': 0, 'upper': self.k}],
                'buffers': [{'argument': i, 'alignment': 4, 'readable': i < 2, 'writable': i == 2,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i < 2 else []}
                            for i, size in enumerate(sizes)],
                'separations': [[0, 2], [1, 2]]}

    def witness(self):
        import lower
        return lower.witness([(4 * self.a_words, False), (4 * self.b_words, False), (4 * self.c_words, True)],
                             [self.rows, self.n, self.k])

    def kernel(self, tile, a, b, c, notes=None, family='conv_fft_gemm'):
        import lower
        return lower.Kernel(family=family, source=self.source(), contract=self.contract(), witness=self.witness(),
                            steps=[('contraction.ordered_fp32_tiles', [], list(tile), [])],
                            arguments=[('buffer', *a), ('buffer', *b), ('buffer', *c), ('integer', self.rows),
                                       ('integer', self.n), ('integer', self.k)],
                            notes=dict(notes or {}, gemm=[self.rows, self.n, self.k]))


# ---------------------------------------------------------------- the transform geometry

@dataclass(frozen=True)
class Fft:
    """One stride-1, dilation-1, one-group convolution on N x N transform planes."""
    batch: int
    ic: int
    oc: int
    h: int
    w: int
    kh: int
    kw: int
    ph: int
    pw: int
    n: int                                 # transform size (a power of two, a multiple of 8)

    @classmethod
    def of(cls, g, n):
        return cls(g.batch, g.ic, g.oc, *g.spatial, *g.kernel, *g.padding, n)

    @property
    def oh(self):
        return self.h + 2 * self.ph - self.kh + 1

    @property
    def ow(self):
        return self.w + 2 * self.pw - self.kw + 1

    @property
    def q(self):                 # packed complex columns of the w-transform
        return self.n // 2

    @property
    def fw(self):                # frequencies along w (Hermitian half)
        return self.n // 2 + 1

    @property
    def freqs(self):
        return self.n * self.fw

    @property
    def planes(self):
        return self.batch * self.ic

    @property
    def ocb(self):
        return self.oc * self.batch

    @property
    def owp(self):               # columns of the inverse w-transform GEMM: OW padded to a multiple of 16
        return -(-self.ow // 16) * 16

    def fits(self):
        return self.h + 2 * self.ph <= self.n and self.w + 2 * self.pw <= self.n and self.n % 8 == 0

    # workspace words
    @property
    def words(self):
        n, q = self.n, self.q
        return {'tab': n, 'dw': 2 * q * self.w, 'g': 2 * n * 2 * self.h, 'hr': self.fw * 2 * n * 2 * n,
                'd': self.owp * 2 * self.fw, 'g2': n * 4 * 2 * self.kh,
                'w1': self.oc * self.ic * self.fw * self.kh * 2,
                't1': self.planes * self.h * n, 'x1': self.planes * q * 2 * n,
                'xt': self.freqs * self.batch * 2 * self.ic, 'wt': self.freqs * 2 * self.oc * 2 * self.ic,
                'z': self.freqs * 2 * self.oc * self.batch, 'u': self.fw * 2 * n * self.ocb,
                'y1': self.oh * self.ocb * self.owp}


def table_words(n):
    """FP32 words of cos(2 pi m / n), m < n, with the octant symmetries exact (cos(-t) = cos t, cos(pi - t) =
    -cos t, cos(pi/2 - t) = sin t), so the transforms of conjugate frequencies are exact negations."""
    def c(m):
        m %= n
        if m > n // 2:
            m = n - m                                  # cos(2 pi - t) = cos t
        if m > n // 4:
            return -c(n // 2 - m)                      # cos(pi - t) = -cos t
        if m > n // 8:
            return math.sin(2 * math.pi * (n // 4 - m) / n)    # cos(pi/2 - t) = sin t
        return math.cos(2 * math.pi * m / n)
    return [f32_word(c(m)) for m in range(n)]


# ---------------------------------------------------------------- flat kernels

class Body:
    def __init__(self):
        self.constants, self.names = [], {}

    def index(self, value):
        key = ('index', value)
        if key not in self.names:
            self.names[key] = f'%c{value}'
            self.constants.append(f'%c{value} = arith.constant {value} : index')
        return self.names[key]

    def f32(self, word):
        key = ('f32', word)
        if key not in self.names:
            self.names[key] = f'%f{word:08x}'
            self.constants.append(f'%f{word:08x} = arith.constant 0x{word:08X} : f32')
        return self.names[key]

    def root(self):
        return ['%zero = arith.constant 0 : index', '%one = arith.constant 1 : index'] + self.constants


def flat_kernel(name, buffers, lines, count, block, arguments, notes):
    """for i < count: <lines> (ending in a store): loop.parallelize. `buffers` [(name, words, role)] in argument
    order, role 'in' or 'out'; `lines(body)` returns the loop body."""
    import family_conv as fc
    body = Body()
    text_lines = lines(body)
    root = body.root()
    params = ', '.join(f'%{b}: memref<{w}xf32>' for b, w, _ in buffers)
    source = (HEADER + f'    gpu.func @{name}({params}, %count: index) kernel {{\n' + indent(root, 6) +
              '      scf.for %i = %zero to %count step %one {\n' + indent(text_lines, 8) + '      }\n' + FOOTER)
    sizes = [(w, role) for _, w, role in buffers]
    return fc.kernel(name, source.encode(), fc.flat_contract(sizes, count), fc.flat_witness(sizes),
                     [('loop.parallelize', [len(root)], [min(65535, math.ceil(count / block)), block], [])],
                     arguments + [('integer', count)], notes)


def table_kernel(fft, ws, block=64):
    n = fft.n
    words = table_words(n)

    def lines(body):
        out, value = [], body.f32(words[0])
        for m in range(1, n):
            out += [f'%p{m} = arith.cmpi eq, %i, {body.index(m)} : index',
                    f'%v{m} = arith.select %p{m}, {body.f32(words[m])}, {value} : f32']
            value = f'%v{m}'
        return out + [f'memref.store {value}, %tab[%i] : memref<{n}xf32>']
    return flat_kernel('conv_fft_table', [('tab', n, 'out')], lines, n, block, [('buffer', *ws)], {'n': n})


def twiddle_kernel(fft, name, rows, cols, angle, out_ws, tab_ws, *, scale=None, special=None, block=256):
    """M[r][c] = s(r, c) * tab[angle(r, c) mod N]. `angle(body, r, c)` returns (lines, index name); `special`
    (cond lines, angle lines) selects a second table word where the condition holds; `scale(body, r, c)` gives
    (lines, f32 name) multiplying the word."""
    n, count = fft.n, rows * cols

    def lines(body):
        out = [f'%c = arith.remui %i, {body.index(cols)} : index', f'%r = arith.divui %i, {body.index(cols)} : index']
        more, m = angle(body, '%r', '%c')
        out += more + [f'%m = arith.remui {m}, {body.index(n)} : index',
                       f'%t = memref.load %tab[%m] : memref<{n}xf32>']
        value = '%t'
        if special is not None:
            cond_lines, cond, angle2 = special(body, '%r', '%c')
            more2, m2 = angle2
            out += cond_lines + more2 + [f'%m2 = arith.remui {m2}, {body.index(n)} : index',
                                         f'%t2 = memref.load %tab[%m2] : memref<{n}xf32>',
                                         f'%ts = arith.select {cond}, %t2, %t : f32']
            value = '%ts'
        if scale is not None:
            more3, s = scale(body, '%r', '%c')
            out += more3 + [f'%sv = arith.mulf {value}, {s} : f32']
            value = '%sv'
        return out + [f'memref.store {value}, %out[%i] : memref<{count}xf32>']
    return flat_kernel(f'conv_fft_{name}', [('tab', n, 'in'), ('out', count, 'out')], lines, count, block,
                       [('buffer', *tab_ws), ('buffer', *out_ws)], {'n': n, 'matrix': name, 'rows': rows, 'cols': cols})


def dw_kernel(fft, out_ws, tab_ws):
    """Dw[(part, q)][w]: part 0 cos(2 pi q (w + pw)/N), part 1 -sin(...) (cos at +N/4); q = 0, part 1 carries
    fw = N/2: cos(pi (w + pw))."""
    n, q = fft.n, fft.q

    def angle(body, r, c):
        return ([f'%part = arith.divui {r}, {body.index(q)} : index', f'%q = arith.remui {r}, {body.index(q)} : index',
                 f'%ws = arith.addi {c}, {body.index(fft.pw)} : index', '%qw = arith.muli %q, %ws : index',
                 f'%off = arith.muli %part, {body.index(n // 4)} : index', '%a = arith.addi %qw, %off : index'], '%a')

    def special(body, r, c):
        return (['%q0 = arith.cmpi eq, %q, %zero : index', '%im = arith.cmpi eq, %part, %one : index',
                 '%edge = arith.andi %q0, %im : i1'], '%edge',
                ([f'%a2 = arith.muli %ws, {body.index(n // 2)} : index'], '%a2'))
    return twiddle_kernel(fft, 'dw', 2 * q, fft.w, angle, out_ws, tab_ws, special=special)


def g_kernel(fft, out_ws, tab_ws):
    """G[(fh, po)][(h, pi)]: the forward h-transform of a complex column, theta = 2 pi fh (h + ph)/N:
    re <- cos re + sin im, im <- -sin re + cos im; offset (3N/4) pi + (N/4) po."""
    n = fft.n

    def angle(body, r, c):
        return ([f'%fh = arith.divui {r}, {body.index(2)} : index', f'%po = arith.remui {r}, {body.index(2)} : index',
                 f'%h = arith.divui {c}, {body.index(2)} : index', f'%pi = arith.remui {c}, {body.index(2)} : index',
                 f'%hs = arith.addi %h, {body.index(fft.ph)} : index', '%fhh = arith.muli %fh, %hs : index',
                 f'%o1 = arith.muli %pi, {body.index(3 * n // 4)} : index',
                 f'%o2 = arith.muli %po, {body.index(n // 4)} : index',
                 '%a0 = arith.addi %fhh, %o1 : index', '%a = arith.addi %a0, %o2 : index'], '%a')
    return twiddle_kernel(fft, 'g', 2 * n, 2 * fft.h, angle, out_ws, tab_ws)


def h_kernel(fft, out_ws, tab_ws):
    """H[(fw, po, oh)][(fh, pi)] (replicated over fw): the inverse h-transform, theta = 2 pi fh oh / N:
    re <- cos re - sin im, im <- sin re + cos im; offset (N/4) pi + (3N/4) po. oh runs over all N rows."""
    n = fft.n

    def angle(body, r, c):
        return ([f'%ri = arith.remui {r}, {body.index(2 * n)} : index',
                 f'%po = arith.divui %ri, {body.index(n)} : index', f'%oh = arith.remui %ri, {body.index(n)} : index',
                 f'%fh = arith.divui {c}, {body.index(2)} : index', f'%pi = arith.remui {c}, {body.index(2)} : index',
                 '%fo = arith.muli %fh, %oh : index',
                 f'%o1 = arith.muli %pi, {body.index(n // 4)} : index',
                 f'%o2 = arith.muli %po, {body.index(3 * n // 4)} : index',
                 '%a0 = arith.addi %fo, %o1 : index', '%a = arith.addi %a0, %o2 : index'], '%a')
    return twiddle_kernel(fft, 'h', fft.fw * 2 * n, 2 * n, angle, out_ws, tab_ws)


def slot_fw(body, s, fft, name='%fw'):
    """The frequency of transform slot s: slots 0 .. N/2-2 hold fw = 1 .. N/2-1, slot N/2-1 fw = N/2 and slot
    N/2 fw = 0 (the two unpacked edges last and adjacent): fw = (s + 1) mod (N/2 + 1)."""
    return [f'{name}_s1 = arith.addi {s}, %one : index', f'{name} = arith.remui {name}_s1, {body.index(fft.fw)} : index']


def d_kernel(fft, out_ws, tab_ws):
    """D[ow][(s, part)] = c_fw (part 0: cos phi, part 1: -sin phi), phi = 2 pi fw(s) ow / N, c = 1/N^2 at fw = 0
    and N/2, 2/N^2 between (exact powers of two). Rows ow < OWP (the rows past OW are never read)."""
    n = fft.n
    lo, hi = f32_word(1.0 / (n * n)), f32_word(2.0 / (n * n))

    def angle(body, r, c):
        return ([f'%sl = arith.divui {c}, {body.index(2)} : index', f'%part = arith.remui {c}, {body.index(2)} : index',
                 *slot_fw(body, '%sl', fft),
                 f'%fo = arith.muli %fw, {r} : index', f'%o1 = arith.muli %part, {body.index(n // 4)} : index',
                 '%a = arith.addi %fo, %o1 : index'], '%a')

    def scale(body, r, c):
        return ([f'%edge = arith.cmpi uge, %sl, {body.index(fft.q - 1)} : index',
                 f'%s = arith.select %edge, {body.f32(lo)}, {body.f32(hi)} : f32'], '%s')
    return twiddle_kernel(fft, 'd', fft.owp, 2 * fft.fw, angle, out_ws, tab_ws, scale=scale)


def g2_kernel(fft, out_ws, tab_ws):
    """G2[(fh, pn, pk)][(kh, part)] = c[(fh kh + (N/4) pk + (3N/4) pn + (3N/4) part) mod N]: the filter's
    h-transform with the complex product's signs folded in. With A = sum_kw w e^{-i 2 pi fw kw/N} and
    W = sum_kh A e^{-i 2 pi fh kh/N}, the rows (re, oc) of Wt are [Re W, Im W] and (im, oc) are [-Im W, Re W]:
    Re W takes (cos, sin) of (Re A, Im A), Im W (-sin, cos) and -Im W (sin, -cos)."""
    n = fft.n

    def angle(body, r, c):
        return ([f'%fh = arith.divui {r}, {body.index(4)} : index', f'%cls = arith.remui {r}, {body.index(4)} : index',
                 f'%pn = arith.divui %cls, {body.index(2)} : index', f'%pk = arith.remui %cls, {body.index(2)} : index',
                 f'%kh = arith.divui {c}, {body.index(2)} : index', f'%part = arith.remui {c}, {body.index(2)} : index',
                 '%a0 = arith.muli %fh, %kh : index',
                 f'%o1 = arith.muli %pk, {body.index(n // 4)} : index', f'%o2 = arith.muli %pn, {body.index(3 * n // 4)} : index',
                 f'%o3 = arith.muli %part, {body.index(3 * n // 4)} : index',
                 '%a1 = arith.addi %a0, %o1 : index', '%a2 = arith.addi %a1, %o2 : index', '%a = arith.addi %a2, %o3 : index'],
                '%a')
    return twiddle_kernel(fft, 'g2', n * 4, 2 * fft.kh, angle, out_ws, tab_ws)


def fold_kernel(name, buffers, rows, cols, terms, row, position, term, store, arguments, notes, launch):
    """for r < rows, p < cols: out[r*cols + p] = fold over t < terms from +0 (loop.map_output_folds)."""
    import family_conv as fc
    body = Body()
    lines = [f(body) for f in (row, position, term)]
    zero = body.f32(0)
    bounds = (body.index(cols), body.index(terms))
    out_words = rows * cols
    root = body.root()
    params = ', '.join(f'%{b}: memref<{w}xf32>' for b, w, _ in buffers)
    source = (HEADER + f'    gpu.func @{name}({params}, %rows: index) kernel {{\n' + indent(root, 6) +
              '      scf.for %r = %zero to %rows step %one {\n' + indent(lines[0] + [f'%obase = arith.muli %r, {bounds[0]} : index'], 8) +
              f'        scf.for %p = %zero to {bounds[0]} step %one {{\n' + indent(lines[1], 10) +
              f'          %sum = scf.for %t = %zero to {bounds[1]} step %one iter_args(%acc = {zero}) -> (f32) {{\n' +
              indent(lines[2], 12) + '            scf.yield %next : f32\n          }\n' +
              indent(['%oidx = arith.addi %obase, %p : index', f'memref.store %sum, %{store}[%oidx] : memref<{out_words}xf32>'], 10) +
              '        }\n      }\n' + FOOTER)
    sizes = [(w, role) for _, w, role in buffers]
    grid, block = launch
    grid = min(grid, 65535, math.ceil(rows * cols / block))
    return fc.kernel(name, source.encode(), fc.flat_contract(sizes, rows), fc.flat_witness(sizes),
                     [('loop.map_output_folds', [len(root)], [grid, block], [])], arguments + [('integer', rows)], notes)


def weight_w_kernel(fft, w_arg, tab_ws, w1_ws, launch=(16384, 128)):
    """A[(oc, ic)][(s, kh, part)] = sum_kw w[oc, ic, kh, kw] c[(fw(s) kw + (N/4) part) mod N] (Re A, Im A of
    A = sum_kw w e^{-i 2 pi fw kw / N})."""
    n, oc, ic, kh, kw = fft.n, fft.oc, fft.ic, fft.kh, fft.kw
    n_w, n_1 = oc * ic * kh * kw, fft.words['w1']
    cols = fft.fw * kh * 2

    def row(body):
        return [f'%wo = arith.muli %r, {body.index(kh * kw)} : index']

    def position(body):
        return [f'%sk = arith.divui %p, {body.index(2)} : index', f'%part = arith.remui %p, {body.index(2)} : index',
                f'%sl = arith.divui %sk, {body.index(kh)} : index', f'%khh = arith.remui %sk, {body.index(kh)} : index',
                *slot_fw(body, '%sl', fft),
                f'%off = arith.muli %part, {body.index(n // 4)} : index',
                f'%k0 = arith.muli %khh, {body.index(kw)} : index', '%wb = arith.addi %wo, %k0 : index']

    def term(body):
        return ['%fk = arith.muli %fw, %t : index', '%a = arith.addi %fk, %off : index',
                f'%m = arith.remui %a, {body.index(n)} : index', f'%cv = memref.load %tab[%m] : memref<{n}xf32>',
                '%widx = arith.addi %wb, %t : index', f'%wv = memref.load %w[%widx] : memref<{n_w}xf32>',
                '%next = math.fma %wv, %cv, %acc : f32']
    return fold_kernel('conv_fft_weight_w', [('w', n_w, 'in'), ('tab', n, 'in'), ('out', n_1, 'out')], oc * ic, cols, kw,
                       row, position, term, 'out', [('buffer', *w_arg), ('buffer', *tab_ws), ('buffer', *w1_ws)],
                       {'n': n, 'oc': oc, 'ic': ic, 'stage': 'weight_w'}, launch)


def weight_h_kernel(fft, w1_ws, g2_ws, wt_ws, launch=(16384, 128)):
    """Wt[(f, (pn, oc))][(ic, pk)] = sum_{(kh, part)} A[(oc, ic)][(s, kh, part)] G2[(fh, pn, pk)][(kh, part)],
    f = s*N + fh: one fold of 2 KH terms from +0 per word."""
    n, oc, ic, kh = fft.n, fft.oc, fft.ic, fft.kh
    n_1, n_g, n_wt = fft.words['w1'], fft.words['g2'], fft.words['wt']
    terms = 2 * kh

    def row(body):
        return [f'%f = arith.divui %r, {body.index(2 * oc)} : index', f'%nn = arith.remui %r, {body.index(2 * oc)} : index',
                f'%pn = arith.divui %nn, {body.index(oc)} : index', f'%oc = arith.remui %nn, {body.index(oc)} : index',
                f'%sl = arith.divui %f, {body.index(n)} : index', f'%fh = arith.remui %f, {body.index(n)} : index',
                f'%fh4 = arith.muli %fh, {body.index(4)} : index', f'%pn2 = arith.muli %pn, {body.index(2)} : index',
                '%cl = arith.addi %fh4, %pn2 : index', f'%oo = arith.muli %oc, {body.index(ic)} : index']

    def position(body):
        return [f'%icl = arith.divui %p, {body.index(2)} : index', f'%pk = arith.remui %p, {body.index(2)} : index',
                '%cl2 = arith.addi %cl, %pk : index', f'%gb = arith.muli %cl2, {body.index(terms)} : index',
                '%pl = arith.addi %oo, %icl : index', f'%pl2 = arith.muli %pl, {body.index(fft.fw)} : index',
                '%pl3 = arith.addi %pl2, %sl : index', f'%ab = arith.muli %pl3, {body.index(terms)} : index']

    def term(body):
        return ['%gidx = arith.addi %gb, %t : index', f'%gv = memref.load %g[%gidx] : memref<{n_g}xf32>',
                '%aidx = arith.addi %ab, %t : index', f'%av = memref.load %a[%aidx] : memref<{n_1}xf32>',
                '%next = math.fma %av, %gv, %acc : f32']
    return fold_kernel('conv_fft_weight_h', [('a', n_1, 'in'), ('g', n_g, 'in'), ('out', n_wt, 'out')],
                       fft.freqs * 2 * oc, 2 * ic, terms, row, position, term, 'out',
                       [('buffer', *w1_ws), ('buffer', *g2_ws), ('buffer', *wt_ws)],
                       {'n': n, 'oc': oc, 'ic': ic, 'stage': 'weight_h'}, launch)


def x1_index(body, fft, b, ic, q, fh, part, name):
    """The X' word of (b, ic, q, fh, part): X'[((b*IC + ic)*Q + q)*2N + 2 fh + part]."""
    n = fft.n
    return [f'{name}0 = arith.muli {b}, {body.index(fft.ic)} : index', f'{name}1 = arith.addi {name}0, {ic} : index',
            f'{name}2 = arith.muli {name}1, {body.index(fft.q)} : index', f'{name}3 = arith.addi {name}2, {q} : index',
            f'{name}4 = arith.muli {name}3, {body.index(2 * n)} : index', f'{name}5 = arith.muli {fh}, {body.index(2)} : index',
            f'{name}6 = arith.addi {name}4, {name}5 : index', f'{name} = arith.addi {name}6, {part} : index']


def xt_digits(body, fft):
    """Xt[(s*N + fh)][b][(ic, part)]: the digits of the flat output index %i."""
    ic2, B = 2 * fft.ic, fft.batch
    return [f'%k = arith.remui %i, {body.index(ic2)} : index', f'%r1 = arith.divui %i, {body.index(ic2)} : index',
            f'%b = arith.remui %r1, {body.index(B)} : index', f'%f = arith.divui %r1, {body.index(B)} : index',
            f'%ic = arith.divui %k, {body.index(2)} : index', f'%part = arith.remui %k, {body.index(2)} : index',
            f'%sl = arith.divui %f, {body.index(fft.n)} : index', f'%fh = arith.remui %f, {body.index(fft.n)} : index']


def copy_kernel(fft, x1_ws, xt_ws, block=256):
    """Xt slots 0 .. N/2-2 (fw = s + 1 = q): Xt[(s*N + fh)][b][(ic, part)] = X'[(b, ic, s + 1)][(fh, part)]."""
    w = fft.words
    count = (fft.q - 1) * fft.n * fft.batch * 2 * fft.ic

    def lines(body):
        return xt_digits(body, fft) + ['%q = arith.addi %sl, %one : index',
                                       *x1_index(body, fft, '%b', '%ic', '%q', '%fh', '%part', '%src'),
                                       f'%u = memref.load %x[%src] : memref<{w["x1"]}xf32>',
                                       f'memref.store %u, %out[%i] : memref<{count}xf32>']
    return flat_kernel('conv_fft_copy', [('x', w['x1'], 'in'), ('out', count, 'out')], lines, count, block,
                       [('buffer', *x1_ws), ('buffer', *xt_ws)], {'n': fft.n, 'batch': fft.batch, 'ic': fft.ic})


def edge_kernel(fft, x1_ws, xt_ws, block=256):
    """Xt slots N/2-1 (fw = N/2) and N/2 (fw = 0) from z = X'(q = 0): fw = 0 is (z(fh) + conj z(-fh))/2 and
    fw = N/2 is (z(fh) - conj z(-fh))/(2i). With e = 1 for fw = N/2 (local slot 0): u at
    (fh (1 + (N-2) e part) mod N, (part + e) mod 2), v at (fh (N-1 + 2 e part) mod N, same part), the word
    (u + v)/2 (part 0) or (u - v)/2 (part 1)."""
    n, w = fft.n, fft.words
    count = 2 * n * fft.batch * 2 * fft.ic
    half = f32_word(0.5)

    def lines(body):
        return xt_digits(body, fft) + [
            '%e0 = arith.addi %sl, %one : index', f'%e = arith.remui %e0, {body.index(2)} : index',
            '%ep = arith.muli %e, %part : index',
            f'%fu0 = arith.muli %ep, {body.index(n - 2)} : index', '%fu1 = arith.addi %fu0, %one : index',
            '%fu2 = arith.muli %fh, %fu1 : index', f'%fu = arith.remui %fu2, {body.index(n)} : index',
            f'%fv0 = arith.muli %ep, {body.index(2)} : index', f'%fv1 = arith.addi %fv0, {body.index(n - 1)} : index',
            '%fv2 = arith.muli %fh, %fv1 : index', f'%fv = arith.remui %fv2, {body.index(n)} : index',
            '%pu0 = arith.addi %part, %e : index', f'%pu = arith.remui %pu0, {body.index(2)} : index',
            *x1_index(body, fft, '%b', '%ic', '%zero', '%fu', '%pu', '%ua'),
            *x1_index(body, fft, '%b', '%ic', '%zero', '%fv', '%pu', '%va'),
            f'%u = memref.load %x[%ua] : memref<{w["x1"]}xf32>', f'%v = memref.load %x[%va] : memref<{w["x1"]}xf32>',
            '%sum = arith.addf %u, %v : f32', '%dif = arith.subf %u, %v : f32',
            '%im = arith.cmpi eq, %part, %one : index', '%pick = arith.select %im, %dif, %sum : f32',
            f'%hv = arith.mulf %pick, {body.f32(half)} : f32',
            f'memref.store %hv, %out[%i] : memref<{count}xf32>']
    region = (fft.q - 1) * fft.n * fft.batch * 2 * fft.ic
    return flat_kernel('conv_fft_edge', [('x', w['x1'], 'in'), ('out', count, 'out')], lines, count, block,
                       [('buffer', *x1_ws), ('buffer', xt_ws[0], xt_ws[1] + region)], {'n': n, 'batch': fft.batch, 'ic': fft.ic})


def output_kernel(fft, y1_ws, out, bias, tail, block=256):
    """y[b, oc, oh, ow] = tail(y'[((oh*OC + oc)*B + b)*OW + ow] (+ bias[oc]))."""
    import family_conv as fc
    B, oc, oh, ow = fft.batch, fft.oc, fft.oh, fft.ow
    n_out = B * oc * oh * ow
    w = fft.words

    def lines(body):
        out_lines = [f'%ow = arith.remui %i, {body.index(ow)} : index', f'%r1 = arith.divui %i, {body.index(ow)} : index',
                     f'%oh = arith.remui %r1, {body.index(oh)} : index', f'%r2 = arith.divui %r1, {body.index(oh)} : index',
                     f'%ch = arith.remui %r2, {body.index(oc)} : index', f'%b = arith.divui %r2, {body.index(oc)} : index',
                     f'%s0 = arith.muli %oh, {body.index(oc)} : index', '%s1 = arith.addi %s0, %ch : index',
                     f'%s2 = arith.muli %s1, {body.index(B)} : index', '%s3 = arith.addi %s2, %b : index',
                     f'%s4 = arith.muli %s3, {body.index(fft.owp)} : index', '%src = arith.addi %s4, %ow : index',
                     f'%v = memref.load %y[%src] : memref<{w["y1"]}xf32>']
        value = '%v'
        if bias is not None:
            out_lines += [f'%bv = memref.load %bias[%ch] : memref<{oc}xf32>', '%biased = arith.addf %v, %bv : f32']
            value = '%biased'
        more, value = fc.tail_lines(body, value, tail)
        return out_lines + more + [f'memref.store {value}, %out[%i] : memref<{n_out}xf32>']
    buffers = [('y', w['y1'], 'in'), ('out', n_out, 'out')] + ([('bias', oc, 'in')] if bias is not None else [])
    arguments = [('buffer', *y1_ws), ('buffer', *out)] + ([('buffer', *bias)] if bias is not None else [])
    return flat_kernel('conv_fft_output', buffers, lines, n_out, block, arguments,
                       {'n': fft.n, 'bias': bias is not None, 'tail': list(tail)})


# ---------------------------------------------------------------- the GEMM stages

def gemms(fft):
    """The five GEMMs of the pipeline as Gemm forms (A, B, C named by workspace role)."""
    n, q, B, IC, OC, H = fft.n, fft.q, fft.batch, fft.ic, fft.oc, fft.h
    w = fft.words
    ocb = fft.ocb
    return {
        # x [(p, h)][w] . Dw[(part, q)][w]
        'f1': (Gemm(rows=fft.planes * H, n=n, k=fft.w, pa=fft.w, a_words=fft.planes * H * fft.w, b_words=w['dw'],
                    pb=fft.w, name='conv_fft_f1'), ('x', 'dw', 't1')),
        # T1 (transposed, batched by plane: k = 2h + part, rows (p, q)) . G[(fh, part)][k]
        'f2': (Gemm(rows=fft.planes * q, n=2 * n, k=2 * H, pa=q, a_words=w['t1'], b_words=w['g'], a_t=True, pb=2 * H,
                    rb=q, sa=H * n, sb=0, name='conv_fft_f2'), ('t1', 'g', 'x1')),
        # Wt[f][n][k] . Xt[f][b][k]
        'cg': (Gemm(rows=fft.freqs * 2 * OC, n=B, k=2 * IC, pa=2 * IC, a_words=w['wt'], b_words=w['xt'], pb=2 * IC,
                    rb=2 * OC, sa=2 * OC * 2 * IC, sb=B * 2 * IC, name='conv_fft_cg'), ('wt', 'xt', 'z')),
        # H[(fw, i)][k] . Z'[fw][k = 2fh + part][(oc, b)]
        'i1': (Gemm(rows=fft.fw * 2 * n, n=ocb, k=2 * n, pa=2 * n, a_words=w['hr'], b_words=w['z'], b_t=False,
                    rb=2 * n, sb=n * 2 * ocb, name='conv_fft_i1'), ('hr', 'z', 'u')),
        # U (transposed, k = 2fw + part with pitch N*OCB, batched by oh) . D[ow][k]
        'i2': (Gemm(rows=fft.oh * ocb, n=fft.owp, k=2 * fft.fw, pa=n * ocb, a_words=w['u'], b_words=w['d'], a_t=True,
                    pb=2 * fft.fw, rb=ocb, sa=ocb, sb=0, name='conv_fft_i2'), ('u', 'd', 'y1')),
    }


# Tile candidates per GEMM stage, best measured first (AlexNet conv2, batch 1024). stage_tiles keeps the
# admissible ones (stage_tiles): BM dividing the rows of a batch (RB) and the row bound, BN at most N.
TILES = {
    'f1': [(64, 32, 16, 32, 32, 4, 1), (128, 32, 16, 64, 32, 8, 1), (64, 16, 8, 64, 16, 16, 1)],
    'f2': [(16, 64, 8, 16, 64, 2, 1), (16, 64, 16, 16, 64, 2, 1), (8, 64, 8, 8, 64, 2, 1), (16, 32, 8, 16, 32, 4, 1)],
    'cg': [(128, 128, 16, 32, 64, 4, 2), (64, 128, 16, 32, 64, 4, 1), (128, 128, 8, 32, 64, 4, 1),
           (128, 64, 16, 32, 32, 4, 2), (64, 64, 16, 32, 32, 4, 1), (64, 32, 16, 32, 32, 4, 1), (32, 32, 16, 32, 32, 4, 1),
           (128, 16, 8, 128, 16, 32, 1), (128, 8, 8, 128, 8, 32, 1)],
    'i1': [(64, 128, 16, 32, 64, 4, 1), (64, 128, 8, 32, 64, 4, 1), (64, 64, 16, 32, 32, 4, 1), (32, 128, 16, 16, 64, 2, 1),
           (32, 64, 8, 16, 32, 4, 1)],
    'i2': [(128, 32, 16, 32, 32, 4, 1), (64, 32, 16, 32, 32, 4, 1), (128, 32, 8, 64, 32, 8, 1), (128, 16, 8, 128, 16, 32, 1),
           (64, 16, 8, 64, 16, 16, 1)],
}
STAGES = tuple(TILES)
WEIGHT_LAUNCH = (16384, 128)


def stage_tiles(fft, stage):
    form = gemms(fft)[stage][0]
    rb = form.rb or form.rows
    return [list(t) for t in TILES[stage] if t[0] <= form.rows and rb % t[0] == 0 and t[1] <= form.n]


def regions(fft, prefix='ws:conv-fft', separate_buffers=False):
    """(workspace, offset) per role and the workspaces {name: words}. Roles that are dead before a later one is
    written share its buffer: T1, X' and the filter's A live in U's (I1 writes U after the unpack read X'), Xt and Wt in y''s
    (I2 writes y' after CG read them); the twiddle matrices share one small buffer. When `separate_buffers` is True,
    each role gets its own allocation (offset 0) so every stage's arguments are allocation-disjoint in kcert.Session."""
    w = fft.words
    if separate_buffers:
        out, spaces = {}, {}
        for r, size in w.items():
            name = f'{prefix}-{r}:{size}'
            spaces[name] = size
            out[r] = (name, 0)
        return out, spaces
    small = ['tab', 'dw', 'g', 'hr', 'd', 'g2']
    groups = {'tw': small, 'u': ['t1', 'x1', 'w1'], 'y1': ['xt', 'wt'], 'z': []}
    out, spaces = {}, {}
    for key, roles in groups.items():
        size = sum(w[r] for r in roles)
        if key != 'tw':
            size = max(size, w[key])
        name = f'{prefix}-{key}:{size}'
        spaces[name] = size
        offset = 0
        for r in roles:
            out[r] = (name, offset)
            offset += w[r]
        if key != 'tw':
            out[key] = (name, 0)
    return out, spaces


def pipeline(fft, x, w, bias, out, tail, tiles=None, block=256, weight=WEIGHT_LAUNCH, separate_buffers=False):
    """The kernels of one FFT convolution (x, w, bias, out: (storage, offset); bias None without one) and its
    workspaces {name: words}. `tiles` {stage: tile} overrides the first admissible candidate."""
    chosen = {s: (tiles or {}).get(s) or stage_tiles(fft, s)[0] for s in STAGES}
    ws, spaces = regions(fft, separate_buffers=separate_buffers)
    where = dict(ws, x=x, w=w)
    notes = {'n': fft.n}
    kernels = [table_kernel(fft, ws['tab']), dw_kernel(fft, ws['dw'], ws['tab']), g_kernel(fft, ws['g'], ws['tab']),
               h_kernel(fft, ws['hr'], ws['tab']), d_kernel(fft, ws['d'], ws['tab']),
               g2_kernel(fft, ws['g2'], ws['tab'])]
    g = gemms(fft)

    def gemm(stage):
        form, (a, b, c) = g[stage]
        return form.kernel(chosen[stage], where[a], where[b], where[c], dict(notes, stage=stage, tile=list(chosen[stage])))
    kernels += [gemm('f1'), gemm('f2'), copy_kernel(fft, ws['x1'], ws['xt'], block),
                edge_kernel(fft, ws['x1'], ws['xt'], block), weight_w_kernel(fft, w, ws['tab'], ws['w1']),
                weight_h_kernel(fft, ws['w1'], ws['g2'], ws['wt'], weight),
                gemm('cg'), gemm('i1'), gemm('i2'), output_kernel(fft, ws['y1'], out, bias, tail, block)]
    return kernels, spaces
