"""Independent traces of the chain stages (#480): no KDSL, MLIR or GPU code is used.

- `gemm`: the C++ ordered-FMA oracle of #240/#411 (`LayoutOracle`): every output from +0, one IEEE FP32
  `std::fma` per increasing K.
- `flat` and `fold`: NumPy FP32 arithmetic, one rounding per operation, in the stage's order; the
  declared `fp32-erf-approx/v1` GELU through the C trace of L1 #26 (`kernelbench_gelu/oracle.c`) and the
  declared `fp32-exp-approx/v1` through `exp_oracle.c`.

`trace(chain, arrays, values)` runs every stage of a chain in order on host arrays (a dict of flat
`<f4` arrays, one per allocation) for the caller scalars ``values`` and updates the arrays in place.
"""
from __future__ import annotations

import ctypes
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np

PACKAGE = Path(__file__).resolve().parent
F32 = np.float32
_libraries = {}


def _scratch():
    # one directory per process: the C++ and C oracles are built in place
    directory = Path(tempfile.gettempdir()) / f'kdv-l2-gemm-oracle-{os.getpid()}'
    directory.mkdir(parents=True, exist_ok=True)
    return directory


def gelu_library():
    if 'gelu' not in _libraries:
        from bench.kernelbench.l1.activation.gelu.oracle import Oracle
        oracle = Oracle(_scratch() / 'gelu')
        oracle.lib.gelu_reference.restype = None
        _libraries['gelu'] = oracle
    return _libraries['gelu']


def exp_library():
    if 'exp' not in _libraries:
        source = PACKAGE / 'exp_oracle.c'
        flags = ['-O2', '-fopenmp', '-ffp-contract=off', '-fno-fast-math', '-shared', '-fPIC']
        digest = hashlib.sha256(source.read_bytes() + ' '.join(flags).encode()).hexdigest()[:16]
        library = _scratch() / f'exp-{digest}.so'
        if not library.exists():
            subprocess.run(['cc', *flags, '-o', str(library), str(source), '-lm'], check=True)
        lib = ctypes.CDLL(str(library))
        lib.exp_array.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64]
        lib.exp_array.restype = None
        _libraries['exp'] = lib
    return _libraries['exp']


def gemm_oracle():
    if 'gemm' not in _libraries:
        from bench.kernelbench.l1.gemm.gemm_layouts.oracle import LayoutOracle
        _libraries['gemm'] = LayoutOracle(_scratch() / 'gemm')
    return _libraries['gemm']


def gelu(v):
    v = np.ascontiguousarray(v, dtype='<f4')
    out = np.empty_like(v)
    gelu_library().lib.gelu_reference(v.ctypes.data, out.ctypes.data, v.size)
    return out


def gelu_tanh_bounds(values):
    """FP32 endpoints through the strict GELU graph and declared Hopper tanh interval."""
    if 'gelu_tanh' not in _libraries:
        source = PACKAGE / 'gelu_tanh_oracle.c'
        binary = _scratch() / 'gelu-tanh-oracle.so'
        subprocess.run(['cc', '-O2', '-fopenmp', '-ffp-contract=off', '-fno-fast-math', '-shared', '-fPIC',
                        str(source), '-o', str(binary), '-lm'], check=True)
        library = ctypes.CDLL(str(binary))
        library.gelu_tanh_bounds.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64]
        library.gelu_tanh_bounds.restype = None
        _libraries['gelu_tanh'] = library
    words = np.ascontiguousarray(values, dtype=F32)
    lower, upper = np.empty_like(words), np.empty_like(words)
    _libraries['gelu_tanh'].gelu_tanh_bounds(words.ctypes.data, lower.ctypes.data, upper.ctypes.data, words.size)
    return lower, upper


def exp(v):
    v = np.ascontiguousarray(v, dtype='<f4')
    out = np.empty_like(v)
    exp_library().exp_array(v.ctypes.data, out.ctypes.data, v.size)
    return out


def sigmoid(v):
    """The stable sigmoid source (#485) in FP32: one rounding per operation, the declared exp by exp_oracle.c."""
    v = np.asarray(v, dtype=F32)
    negative = F32(0) > v
    s = exp(np.where(negative, v, np.asarray(v * F32(-1), dtype=F32)).astype(F32))
    d = np.asarray(F32(1) + s, dtype=F32)
    return np.asarray(np.where(negative, s, F32(1)).astype(F32) / d, dtype=F32)


def log1p(v):
    """The declared `fp32-log1p-approx/v1` through the independent scalar trace of L1 #360 (kernelbench_softplus);
    used only on per-row values (#498)."""
    from bench.kernelbench.l1.activation.softplus.workload import software_log1p
    words = np.ascontiguousarray(v, dtype='<f4').reshape(-1).view('<u4')
    out = np.array([software_log1p(int(w)) for w in words], dtype='<u4').view('<f4')
    return out.reshape(np.shape(v))


def tanh(v):
    """The stable tanh source (#485) in FP32: ``t = -2|v|``, ``x = exp(t)`` (exp_oracle.c), ``(1 - x) / (1 + x)``,
    negated for ``v < 0``."""
    v = np.asarray(v, dtype=F32)
    negative = F32(0) > v
    t = np.where(negative, np.asarray(v * F32(2), dtype=F32), np.asarray(v * F32(-2), dtype=F32)).astype(F32)
    x = exp(t)
    q = np.asarray(np.asarray(F32(1) - x, dtype=F32) / np.asarray(F32(1) + x, dtype=F32), dtype=F32)
    return np.where(negative, np.asarray(q * F32(-1), dtype=F32), q).astype(F32)


def mish(v):
    """PyTorch's CUDA mish ``v * tanh(log1p(exp(v)))`` with the declared exp and log1p and the stable tanh (#498)."""
    v = np.asarray(v, dtype=F32)
    return np.asarray(v * tanh(log1p(exp(v))), dtype=F32)


def chain_values(chain, index, n, arrays):
    """The value chain at the flat indices ``index`` (int64) of a [rows, n] tensor."""
    column = index % n
    v = None
    for op in chain:
        kind = op[0]
        if kind == 'load':
            v = arrays[op[1]][index]
        elif kind == 'add_col':
            v = v + arrays[op[1]][column]
        elif kind == 'mul_col':
            v = v * arrays[op[1]][column]
        elif kind == 'mul_first':
            v = arrays[op[1]][0] * v
        elif kind == 'minimum_first':
            f = arrays[op[1]][0]
            v = np.where(f <= v, f, v)
        elif kind == 'sub_first':
            v = v - arrays[op[1]][0]
        elif kind == 'add_first':
            v = v + arrays[op[1]][0]
        elif kind == 'add':
            v = v + F32(op[1])
        elif kind == 'sub':
            v = v - F32(op[1])
        elif kind == 'mul':
            v = v * F32(op[1])
        elif kind == 'div':
            v = v / F32(op[1])
        elif kind == 'relu':
            v = np.where(v <= 0, F32(0), v)
        elif kind == 'leaky':
            v = np.where(v <= 0, v * F32(op[1]), v)
        elif kind == 'hardtanh':
            lo, hi = F32(op[1]), F32(op[2])
            v = np.where(v <= lo, lo, v)
            v = np.where(hi <= v, hi, v)
        elif kind == 'gelu':
            v = gelu(v)
        elif kind == 'sub_col':
            v = v - arrays[op[1]][column]
        elif kind == 'add_row':
            v = v + arrays[op[1]][index // op[2]]
        elif kind == 'sigmoid':
            v = sigmoid(v)
        elif kind == 'swish':
            v = v * sigmoid(v)
        elif kind == 'flush_unit':      # stages.emit_flush_unit: ordered compares, so a NaN gives +0
            v = np.where(np.float32(2.0 ** -126) <= v, v, F32(0)).astype(F32)
            v = np.where(v <= F32(1), v, F32(1)).astype(F32)
        elif kind == 'tanh':
            v = tanh(v)
        elif kind == 'mish':
            v = mish(v)
        elif kind == 'sigmoid_residual':
            v = (sigmoid(v) * F32(op[1])) + v
        elif kind == 'scaled_residual':
            v = (v * F32(op[1])) + v
        elif kind == 'double':
            v = v + v
        elif kind == 'normalize':
            _, mean, denom, where, size = op
            g = column if where == 'column' else index // size
            v = (v - arrays[mean][g]) / arrays[denom][g]
        elif kind == 'sq_dev':
            _, mean, where, size = op
            g = column if where == 'column' else index // size
            d = np.asarray(v - arrays[mean][g], dtype=F32)
            v = d * d
        elif kind == 'affine':
            v = (v * arrays[op[1]][column]) + arrays[op[2]][column]
        elif kind == 'residual_product':
            y = arrays[op[1]][index]
            v = (v + y) * y
        elif kind == 'exp_shifted':
            v = exp(v - arrays[op[1]][index // op[2]])
        elif kind == 'exp_minus':
            v = exp(np.asarray(v - F32(op[1]), dtype=F32))
        elif kind == 'scale_row':
            v = v * arrays[op[1]][index // op[2]]
        elif kind == 'div_row':
            v = v / arrays[op[1]][index // op[2]]
        elif kind == 'mish_product':
            v = v * mish(v)
        elif kind == 'given':
            v = op[1]
        else:
            raise ValueError(kind)
        v = np.asarray(v, dtype=F32)
    return v


def fold_outputs(fold, arrays, outer):
    """Every output of a `stages.Fold` for ``outer`` active outer iterations."""
    o = np.arange(outer, dtype=np.int64)[:, None]
    j = np.arange(fold.J, dtype=np.int64)[None, :]
    first = (o * fold.P + j * fold.Q).reshape(-1)

    def read(element):
        if fold.reader[0] == 'chain':
            chain = fold.reader[1]
            if fold.pair:
                a = chain_values(chain, 2 * element, fold.n, arrays)
                b = chain_values(chain, 2 * element + 1, fold.n, arrays)
                return np.where(b <= a, a, b)
            return chain_values(chain, element, fold.n, arrays)
        return arrays[fold.reader[1][0][0]][element]

    initial = {'sum': 0.0, 'max': -np.inf, 'min': np.inf}[fold.combine]
    acc = np.full(first.shape, initial, dtype=F32)
    with np.errstate(all='ignore'):
        for k in range(fold.K):
            value = read(first + k * fold.S)
            if fold.combine == 'sum':
                acc = acc + value
            elif fold.combine == 'max':
                acc = np.where(value <= acc, acc, value)
            else:
                acc = np.where(acc <= value, acc, value)
            acc = np.asarray(acc, dtype=F32)
        return epilogue(fold.epilogue, acc, arrays, (o * fold.J + j).reshape(-1))


def epilogue(spec, total, arrays, out_index):
    kind = spec[0]
    if kind == 'plain':
        return [total]
    if kind == 'scale':
        return [total * F32(spec[1])]
    if kind == 'gelu_of_centered':
        return [gelu(total - total / F32(1.0))]
    if kind == 'mean':
        return [np.asarray(total / F32(float(spec[1])), dtype=F32)]
    if kind == 'log_plus':
        # logsumexp: log(t) with the declared fp32-log-approx/v1, then + the row maximum (#489)
        from bench.kernelbench.l1.norm.logsoftmax.workload import log_words
        logarithm = log_words(np.asarray(total, dtype=F32).view(np.uint32)).view(np.float32)
        lse = np.asarray(logarithm + arrays[spec[1]][out_index], dtype=F32)
        if len(spec) > 2 and spec[2]:
            lse = chain_values([('given', lse)] + list(spec[2]), out_index, 1, arrays)
        return [lse]
    if kind == 'mean_gelu':
        return [np.asarray(gelu(np.asarray(total / F32(float(spec[1])), dtype=F32)), dtype=F32)]
    if kind == 'mean_gelu_scale':
        mean = np.asarray(total / F32(float(spec[1])), dtype=F32)
        return [np.asarray(gelu(mean) * F32(spec[2]), dtype=F32)]
    if kind == 'denom':
        count, eps = spec[1], spec[2]
        D = F32(float(count))
        var = np.asarray(total / D, dtype=F32)
        out = [np.sqrt(np.asarray(var + F32(eps), dtype=F32))]
        if len(spec) > 3:
            mean, old_mean, old_var, momentum = spec[3]
            keep, take = F32(1.0 - momentum), F32(momentum)
            rm = arrays[old_mean][out_index] * keep + arrays[mean][out_index] * take
            uv = (var * D) / F32(float(count - 1))
            rv = arrays[old_var][out_index] * keep + uv * take
            out += [rm, rv]
        return [np.asarray(x, dtype=F32) for x in out]
    raise ValueError(kind)


def rna(words):
    """tf32-rna/v1 of FP32 words (round to nearest, ties away, at 10 fraction bits; NaN to the canonical quiet NaN)."""
    bits = np.ascontiguousarray(words, dtype=F32).view(np.uint32)
    nan = (bits & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    rounded = (bits + np.uint32(0x1000)) & np.uint32(0xFFFFE000)
    return np.where(nan, np.uint32(0x7FC00000), rounded).astype(np.uint32).view(F32)


def splitk_partials(x, w, sk):
    """The split-K partials P [S*M, N] of X [M, K] and W [N, K] (host model, bit exact; small shapes): the split
    chain acc = fma(ah, bh, fma(ah, bl, fma(al, bh, acc))) of each slice, from +0, k ascending."""
    from runtime.numerics import mma_tf32_contract as contract
    xw = np.ascontiguousarray(x[:sk.m * sk.k], dtype=F32).reshape(sk.m, sk.k)
    ww = np.ascontiguousarray(w[:sk.n * sk.k], dtype=F32).reshape(sk.n, sk.k)
    xh = rna(xw)
    with np.errstate(all='ignore'):
        xl = rna(np.asarray(xw - xh, dtype=F32))
    wh = rna(ww)
    with np.errstate(all='ignore'):
        wl = rna(np.asarray(ww - wh, dtype=F32))
    bits = lambda a: a.view(np.uint32)  # noqa: E731
    xh, xl, wh, wl = bits(xh), bits(xl), bits(wh), bits(wl)
    out = np.zeros((sk.slices, sk.m, sk.n), dtype=np.uint32)
    for q in range(sk.slices):
        for i in range(sk.m):
            for c in range(sk.n):
                acc = 0
                for t in range(q * sk.ks, (q + 1) * sk.ks):
                    ah, al, bh, bl = int(xh[i, t]), int(xl[i, t]), int(wh[c, t]), int(wl[c, t])
                    acc = contract.fp32_fma(ah, bh, contract.fp32_fma(ah, bl, contract.fp32_fma(al, bh, acc)))
                out[q, i, c] = acc
    return out.view(F32).reshape(-1)


def run_stage(chain, stage, arrays, values, gemm=None):
    """Apply one stage in place. ``gemm`` computes the GEMM stage (default: the C++ oracle)."""
    spec = stage.spec
    bound = {name: name if isinstance(name, int) else values[name] for name, _, _ in stage.scalars}
    if spec[0] == 'presplit':
        # The exact pre-split stage (kernelbench_tf32_wgmma/presplit.py, layouts 'a' and 'tn' without an edge): W
        # holds hi = rna(x) then lo = rna(x - hi), K-major, over every row of the operand.
        _, operand, workspace, split = spec
        words = arrays[operand].reshape(split.rows, split.depth)
        hi = rna(words)
        with np.errstate(all='ignore'):
            lo = rna(np.asarray(words - hi, dtype=F32))
        arrays[workspace][:split.plane] = hi.reshape(-1)
        arrays[workspace][split.plane:] = lo.reshape(-1)
        return
    if spec[0] == 'splitk':
        # The split-K in-kernel partial stage (inkernel.py): row q*M + i of P is the split chain of slice q of output
        # row i, from +0, k ascending (the A100 split-K partial source with the split body). ``gemm`` supplies the
        # observed words (original shapes); otherwise the host chain runs (small fixtures only).
        _, x, w, p, sk = spec
        if gemm is not None:
            gemm(stage, arrays, sk.rows, sk.ks)
            return
        arrays[p][:sk.rows * sk.n] = splitk_partials(arrays[x], arrays[w], sk)
        return
    if spec[0] == 'reduce':
        # The exact split-K reduce: C[i, c] = ((+0 + P[0, i, c]) + P[1, i, c]) + ..., FP32 round to nearest even.
        _, p, c, sk = spec
        rows = bound[stage.scalars[0][0]]
        parts = arrays[p][:sk.rows * sk.n].reshape(sk.slices, sk.m, sk.n)[:, :rows]
        acc = np.zeros((rows, sk.n), dtype=F32)
        with np.errstate(all='ignore'):
            for q in range(sk.slices):
                acc = np.asarray(acc + parts[q], dtype=F32)
        arrays[c][:rows * sk.n] = acc.reshape(-1)
        return
    if spec[0] == 'gemm':
        _, x, w, c = spec
        layout = stage.layout
        rows, k = bound[stage.scalars[0][0]], bound[stage.scalars[2][0]]
        if gemm is not None:
            gemm(stage, arrays, rows, k)
            return
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
        if rows == 0:
            return
        if k == 0:
            arrays[c][:rows * layout.n] = 0.0
            return
        active = LayoutShape(rows, layout.n, k, 'active', b_transposed=True)
        a = np.ascontiguousarray(arrays[x].reshape(layout.m, layout.k)[:rows, :k])
        b = np.ascontiguousarray(arrays[w].reshape(layout.n, layout.k)[:, :k])
        out = np.zeros((rows, layout.n), dtype='<f4')
        gemm_oracle()(active, a, b, out)
        arrays[c][:rows * layout.n] = out.reshape(-1)
    elif spec[0] == 'flat':
        _, ops, n, output = spec
        count = bound[stage.scalars[0][0]]
        with np.errstate(all='ignore'):
            arrays[output][:count] = chain_values(ops, np.arange(count, dtype=np.int64), n, arrays)
    elif spec[0] == 'fold':
        fold = spec[1]
        outer = bound[stage.scalars[0][0]]
        results = fold_outputs(fold, arrays, outer)
        count = outer * fold.J
        for name, result in zip(fold.outputs, results):
            arrays[name][:count] = result
    elif spec[0] == 'warp_tree':
        _, view, width, output, outputs, lanes, epilogue_spec = spec
        rows = bound[stage.scalars[0][0]]
        words = arrays[view][:rows * outputs * width].reshape(rows * outputs, width // (32 * lanes), 32, lanes)
        with np.errstate(all='ignore'):
            acc = np.zeros((rows * outputs, 32), dtype=F32)
            for t in range(words.shape[1]):
                for l in range(lanes):
                    acc = np.asarray(acc + words[:, t, :, l], dtype=F32)
            level = acc
            while level.shape[1] > 1:
                half = level.shape[1] // 2
                level = np.asarray(level[:, :half] + level[:, half:], dtype=F32)
            arrays[output][:rows * outputs] = epilogue(epilogue_spec, level[:, 0], arrays, np.arange(rows * outputs))[0]
    elif spec[0] == 'tree':
        _, view, count, output, epilogue_spec = spec
        rows = bound[stage.scalars[0][0]]
        with np.errstate(all='ignore'):
            level = arrays[view][:rows * count].reshape(rows, count)
            while level.shape[1] > 1:
                half = level.shape[1] // 2
                level = np.asarray(level[:, :half] + level[:, half:], dtype=F32)
            arrays[output][:rows] = epilogue(epilogue_spec, level[:, 0], arrays, np.arange(rows))[0]
    elif spec[0] == 'broadcast':
        _, rows, columns, row_view, column_view, output = spec
        count = bound[stage.scalars[0][0]]
        i = np.arange(count, dtype=np.int64)
        with np.errstate(all='ignore'):
            arrays[output][:count] = arrays[row_view][i % rows] + arrays[column_view][i // rows]
    else:
        raise ValueError(spec[0])


def trace(chain, arrays, values, gemm=None):
    for stage in chain.stages:
        run_stage(chain, stage, arrays, values, gemm)
    return arrays
