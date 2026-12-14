"""Single-TF32 GEMM sources with a general scalar epilogue (contraction.tf32_mma_gemm_epilogue).

The source is the single-TF32 GEMM of kernelbench_tf32_wgmma (Tf32Shape: row-major A, row-major or transposed B,
ar = rna(a), br = rna(b), acc = fma(ar, br, acc) from +0, k ascending) with the straight-line epilogue of
kernelbench_gemm_epilogue (EpilogueShape) between the fold and the single store. Extra read-only views follow C
in the argument list.

LINEAR_S1 is the tail of the L3 split-K reduce at one slice (study/compiler_requests/l3-autotune/splitk.py,
LinearSplit.reduce_source with S = 1): total = +0 + dot, then total + bias[c], then per ReLU
p = (v <= +0), v = select(p, +0, v). A source with this epilogue is the composition of the partials kernel and
the reduce kernel at S = 1, operation for operation, so its words equal theirs bit for bit.
"""
from dataclasses import dataclass

from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

PASS = 'contraction.tf32_mma_gemm_epilogue'
POLICY = 'a100-tf32-mma/v1'


def linear_steps(relus=0, *, leading_zero=True):
    """The reduce tail at S = 1: (+0 + dot) + bias[c], then `relus` ReLUs (cmpf ole, select)."""
    steps, value = [], 'dot'
    if leading_zero:
        steps.append(('add', 'z', 0.0, 'dot'))
        value = 'z'
    steps += [('load', 'b', 'bias', 'column'), ('add', 'v', value, 'b')]
    value = 'v'
    for i in range(relus):
        steps += [('cmp', f'p{i}', 'ole', value, 0.0), ('select', f'r{i}', f'p{i}', 0.0, value)]
        value = f'r{i}'
    return tuple(steps)


@dataclass(frozen=True)
class Tf32EpilogueShape(EpilogueShape):
    """An EpilogueShape whose GEMM has the single-TF32 body."""

    @property
    def layout(self):
        return Tf32Shape(self.m, self.n, self.k, self.name, b_transposed=self.b_transposed)

    def source(self, *, arith='tf32'):
        return EpilogueShape.source(self, arith=arith)


def linear(m, n, k, relus=0, *, name='l3_linear', leading_zero=True):
    return Tf32EpilogueShape(m, n, k, name, views=(('bias', 'column'),), steps=linear_steps(relus, leading_zero=leading_zero),
                             b_transposed=True)


@dataclass(frozen=True)
class Tf32PartialsShape(Tf32EpilogueShape):
    """#1343: a Tf32EpilogueShape followed by the GroupNorm moment partials of its stored words (a second loop nest
    over C): for each active row r and group g of `width` columns, P[2*(r*G + g)] and P[2*(r*G + g) + 1] are the
    shifted moments (Σd, Σd²), d = C[r*N + g*W + c] - C[r*N + g*W], in the declared order of
    spec/machine/Tf32MmaGemmPartials.v (tgp_moments): lane t < 4 folds the columns 8*j + 2*t + e (j < W/8, e < 2) in
    increasing order from (+0, +0), then (f0 + f1) + (f2 + f3). The partials view `p` follows the epilogue views."""
    width: int = 16

    @property
    def groups(self):
        return self.n // self.width

    @property
    def sizes(self):
        return Tf32EpilogueShape.sizes.fget(self) + (4 * 2 * self.m * self.groups,)

    def partials_lines(self):
        W, G, words = self.width, self.groups, 2 * self.m * self.groups
        c_type, p_type = f'memref<{self.m * self.n}xf32>', f'memref<{words}xf32>'
        constants = [f'%p_pitch = arith.constant {2 * G} : index', f'%p_groups = arith.constant {G} : index',
                     f'%p_width = arith.constant {W} : index', f'%p_tiles = arith.constant {W // 8} : index',
                     '%p_eight = arith.constant 8 : index', '%p_two = arith.constant 2 : index'] + \
                    [f'%p_lane{t} = arith.constant {2 * t} : index' for t in range(4)] + \
                    [f'%p_n = arith.constant {self.n} : index', '%p_zf = arith.constant 0.0 : f32']
        lines = ['scf.for %prow = %zero to %active_m step %one {'] + [f'  {c}' for c in constants] + [
                 '  %p_cbase = arith.muli %prow, %p_n : index',
                 '  %p_pbase = arith.muli %prow, %p_pitch : index',
                 '  scf.for %pgrp = %zero to %p_groups step %one {',
                 '    %p_gcol = arith.muli %pgrp, %p_width : index',
                 '    %p_first = arith.addi %p_cbase, %p_gcol : index',
                 f'    %p_shift = memref.load %c[%p_first] : {c_type}']
        for t in range(4):
            lines += [f'    %p_a{t}, %p_b{t} = scf.for %p_j{t} = %zero to %p_tiles step %one '
                      f'iter_args(%p_ca{t} = %p_zf, %p_cb{t} = %p_zf) -> (f32, f32) {{',
                      f'      %p_j8_{t} = arith.muli %p_j{t}, %p_eight : index',
                      f'      %p_jc_{t} = arith.addi %p_first, %p_j8_{t} : index',
                      f'      %p_c0_{t} = arith.addi %p_jc_{t}, %p_lane{t} : index']
            acc_a, acc_b = f'%p_ca{t}', f'%p_cb{t}'
            for e in range(2):
                col = f'%p_c0_{t}' if e == 0 else f'%p_c1_{t}'
                if e == 1:
                    lines.append(f'      %p_c1_{t} = arith.addi %p_c0_{t}, %one : index')
                lines += [f'      %p_w{e}_{t} = memref.load %c[{col}] : {c_type}',
                          f'      %p_d{e}_{t} = arith.subf %p_w{e}_{t}, %p_shift : f32',
                          f'      %p_q{e}_{t} = arith.mulf %p_d{e}_{t}, %p_d{e}_{t} : f32',
                          f'      %p_na{e}_{t} = arith.addf {acc_a}, %p_d{e}_{t} : f32',
                          f'      %p_nb{e}_{t} = arith.addf {acc_b}, %p_q{e}_{t} : f32']
                acc_a, acc_b = f'%p_na{e}_{t}', f'%p_nb{e}_{t}'
            lines += [f'      scf.yield {acc_a}, {acc_b} : f32, f32', '    }']
        for x in 'ab':
            lines += [f'    %p_{x}01 = arith.addf %p_{x}0, %p_{x}1 : f32', f'    %p_{x}23 = arith.addf %p_{x}2, %p_{x}3 : f32',
                      f'    %p_{x} = arith.addf %p_{x}01, %p_{x}23 : f32']
        lines += ['    %p_slot = arith.muli %pgrp, %p_two : index',
                  '    %p_ia = arith.addi %p_pbase, %p_slot : index',
                  '    %p_ib = arith.addi %p_ia, %one : index',
                  f'    memref.store %p_a, %p[%p_ia] : {p_type}',
                  f'    memref.store %p_b, %p[%p_ib] : {p_type}', '  }', '}']
        return lines

    def source(self, *, arith='tf32'):
        if self.n % 128 or self.width not in (16, 32, 64):
            raise ValueError('the partials need N a multiple of 128 and a width of 16, 32 or 64')
        text = Tf32EpilogueShape.source(self, arith=arith).decode()
        lines = self.partials_lines()
        words = 2 * self.m * self.groups
        last = (f', %{self.views[-1][0]}: memref<{self.view_words(self.views[-1][1])}xf32>,' if self.views
                else f'%c: memref<{self.m * self.n}xf32>,')
        assert last in text
        text = text.replace(last, last[:-1] + f', %p: memref<{words}xf32>,', 1)
        tail = '      gpu.return\n'
        assert text.count(tail) == 1
        text = text.replace(tail, ''.join(f'      {line}\n' for line in lines) + tail)
        return text.encode()

    def contract(self):
        """Nest 2 reads C after nest 1 stores it, and source admission admits a load only from initialized caller
        memory: C is declared readable and initialized (its prior words are overwritten on every active row before
        nest 2 reads them)."""
        contract = Tf32EpilogueShape.contract(self)
        p = 3 + len(self.views)
        for buffer in contract['buffers']:
            if buffer['argument'] == p:
                buffer.update(readable=False, writable=True, initialized=[])
            if buffer['argument'] == 2:
                buffer.update(readable=True, initialized=[{'start': ['view_offset', 2], 'length': ['constant', 4 * self.m * self.n]}])
        for scalar in contract['scalars']:
            scalar['argument'] += 1
        contract['separations'] = [s for s in contract['separations'] if p not in s] + \
                                  [[i, p] for i in range(p) if i != 2] + [[2, p]]
        return contract

    def caller(self, m=None, k=None, *, words=None):
        if words is not None:
            raise ValueError('the partials caller takes no word payloads')
        result = Tf32EpilogueShape.caller(self, m, k)
        p = 3 + len(self.views)
        entry = result['allocations'][p]
        entry['writable'] = True
        entry['buffer']['segments'][0]['buffer'] = {'kind': 'holes'}
        c = result['allocations'][2]
        c['readable'] = True
        c['buffer']['segments'][0]['buffer'] = {'kind': 'pattern', 'bytes': [0, 0, 0, 0]}
        result['arguments'].insert(p, {'allocation': p})
        return result


def partials_reference(c, n, width):
    """The declared order of tgp_moments in numpy binary32 over the stored words c ([rows, N] float32)."""
    import numpy as np
    rows = c.shape[0]
    x = c.reshape(rows, n // width, width).astype(np.float32)
    shift = x[:, :, :1]
    a = [np.zeros(x.shape[:2], np.float32) for _ in range(4)]
    b = [np.zeros(x.shape[:2], np.float32) for _ in range(4)]
    with np.errstate(all='ignore'):
        for t in range(4):
            for j in range(width // 8):
                for e in range(2):
                    d = np.subtract(x[:, :, 8 * j + 2 * t + e], shift[:, :, 0], dtype=np.float32)
                    a[t] = np.add(a[t], d, dtype=np.float32)
                    b[t] = np.add(b[t], np.multiply(d, d, dtype=np.float32), dtype=np.float32)
        sa = np.add(np.add(a[0], a[1], dtype=np.float32), np.add(a[2], a[3], dtype=np.float32), dtype=np.float32)
        sb = np.add(np.add(b[0], b[1], dtype=np.float32), np.add(b[2], b[3], dtype=np.float32), dtype=np.float32)
    return np.stack([sa, sb], -1).reshape(-1)
