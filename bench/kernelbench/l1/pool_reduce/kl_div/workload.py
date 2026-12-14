"""Pinned FP32 KL-divergence loss as strict, separately admitted source stages.

The upstream operator is ``kl_div(log(predictions), targets, reduction='batchmean')`` over two
``[16384, 16384]`` FP32 softmax outputs. PyTorch evaluates
``sum(xlogy(t, t) - t * log(p)) / 16384`` with ``xlogy(x, y) = isnan(y) ? NaN : (x == 0 ? 0 : x * log(y))``.
KDSL sources have one kernel and one launch, so the scalar uses the fixed FP32 tree of the
hinge-loss (#268), MSE (#289) and Huber (#290) studies with a KL leaf:

1. ``kl_partials``: for every row group ``g`` and packet ``j`` of ``lanes`` adjacent columns,
   a zero-initialized FP32 fold of the KL term over increasing rows and, within a row,
   increasing columns. The term spells PyTorch's formula operation by operation:

       lp = log(p); lt = log(t); a = t * lt
       x = (t <= 0) ? ((0 <= t) ? +0 : a) : a          xlogy(t, t): +0 exactly when t == +-0
       term = x - t * lp

   ``log`` is the declared ``fp32-log-approx/v1`` (#358). A NaN ``t`` gives ``a = NaN`` and
   fails both comparisons, so ``x = NaN`` as in ``xlogy``.
2. ``sum1 .. sumM``: the unchanged #237 middle-dimension sum source with one batch.
3. ``mean_stage``: the unchanged hinge-loss mean source with divisor ``batch = 16384``:
   one increasing-index fold of the last sums and one correctly rounded FP32 division.

Every addition, subtraction, multiplication and the division is one nearest-even FP32
operation fixed by the sources.
"""
from __future__ import annotations
import copy
import hashlib
import json
import math
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.pool_reduce.sum_reduction.workload import fixture as sum_fixture
from bench.kernelbench.l1.pool_reduce.hinge_loss.workload import mean_fixture as _hinge_mean, stage_names

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '98_KLDivLoss.py'
BATCH, COLUMNS = 16384, 16384
LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'
# The hardware source (#373): the same formula with ``lg2.approx.f32`` then ``mul.rn`` by ln 2.
LOG_HW = '{kcert.arithmetic = "fp32-log-hw/v1"}'
FORMS = ('xlogy', 'xlogy-hw')
# A tree is (groups, rows per group, columns, lanes, widths): stage 1 folds ``rows * lanes``
# KL terms per (group, packet of ``lanes`` adjacent columns), row by row and then lane by
# lane; each width adds one increasing-row sum stage; the mean stage folds the final values
# in increasing order and divides by the batch size.
ORIGINAL = (256, 64, COLUMNS, 4, (4096, 64))
# The hardware-log source (#373) re-screened its tree: 128 row groups of 128 rows.
HW_ORIGINAL = (128, 128, COLUMNS, 4, (4096, 64))
SMALL = (2, 4, 8, 4, (2,))
ALIGNMENT = 16
GUARD = 4096
POISON = 165
UNIT = 2.0 ** -24
LOG_RELATIVE = 2.0 ** -21

__all__ = ['stages', 'stage_names', 'reference', 'small_caller', 'GUARD', 'POISON', 'ORIGINAL', 'SMALL']


def _allocations(witness, sizes, readable):
    for identity, (size, read) in enumerate(zip(sizes, readable)):
        witness["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + GUARD, "live": True,
            "readable": read, "writable": not read,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [0 if read else POISON]}},
                {"size": GUARD, "buffer": {"kind": "pattern", "bytes": [POISON]}}]}})
        witness["windows"].extend({"identity": identity, "start": start, "count": 16} for start in (0, size))


def _rewitness(fixture):
    """A shared-stage fixture with this package's guard size."""
    source, contract, witness = fixture
    sizes = [a['size'] - sum(s['size'] for s in a['buffer']['segments'][1:]) for a in witness['allocations']]
    readable = [a['readable'] for a in witness['allocations']]
    witness = {**witness, 'allocations': [], 'windows': []}
    _allocations(witness, sizes, readable)
    return source, contract, witness


def term_lines(suffix, form):
    """Source lines from loaded ``%p{suffix}`` and ``%t{suffix}`` to ``%term{suffix}``."""
    s = suffix
    if form in FORMS:
        log = LOG_HW if form == 'xlogy-hw' else LOG
        return [
            f'            %lp{s} = math.log %p{s} {log} : f32',
            f'            %lt{s} = math.log %t{s} {log} : f32',
            f'            %a{s} = arith.mulf %t{s}, %lt{s} : f32',
            f'            %nonpositive{s} = arith.cmpf ole, %t{s}, %initial : f32',
            f'            %nonnegative{s} = arith.cmpf ole, %initial, %t{s} : f32',
            f'            %inner{s} = arith.select %nonnegative{s}, %initial, %a{s} : f32',
            f'            %x{s} = arith.select %nonpositive{s}, %inner{s}, %a{s} : f32',
            f'            %m{s} = arith.mulf %t{s}, %lp{s} : f32',
            f'            %term{s} = arith.subf %x{s}, %m{s} : f32']
    if form == 'ratio':
        # Diagnostic one-log form t * log(t / p); not PyTorch's formula (see README).
        return [
            f'            %q{s} = arith.divf %t{s}, %p{s} : f32',
            f'            %lq{s} = math.log %q{s} {LOG} : f32',
            f'            %term{s} = arith.mulf %t{s}, %lq{s} : f32']
    if form == 'loads':
        # Diagnostic: the fold of t - p, no logarithm.
        return [f'            %term{s} = arith.subf %t{s}, %p{s} : f32']
    raise ValueError(form)


def partials_fixture(groups, rows, columns, lanes=1, alignment=4, form='xlogy', resident=False):
    """Stage 1. Arguments: predictions, targets, partials, active row groups.

    Output ``partials[g * (columns / lanes) + j]`` is one zero-initialized increasing fold
    over rows ``r`` and then lanes ``k`` of the KL term of ``(p, t)`` at ``[g, r, lanes * j + k]``."""
    if min(groups, rows, columns, lanes) < 1 or columns % lanes:
        raise ValueError("positive static capacities and whole lane packets required")
    packets = columns // lanes
    inputs, outputs = groups * rows * columns, groups * packets
    if resident:
        # Diagnostic: row r of every group reads the packets shifted by r of one input row
        # (cache resident), so the fold times the arithmetic and load issue without DRAM traffic.
        inputs = columns + rows * lanes
    vector = lanes > 1
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @kl_partials(%predictions: memref<{inputs}xf32>, %targets: memref<{inputs}xf32>, '
        f'%partials: memref<{outputs}xf32>, %groups: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %rows = arith.constant {rows} : index',
        f'      %columns = arith.constant {columns} : index']
    if vector:
        lines.append(f'      %packets = arith.constant {packets} : index')
        lines.append(f'      %lanes = arith.constant {lanes} : index')
        lines.extend(f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes))
    count = '%packets' if vector else '%columns'
    lines += [
        f'      %group_pitch = arith.constant {rows * columns} : index',
        '      %initial = arith.constant 0.0 : f32',
        '      scf.for %group = %zero to %groups step %one {',
        '        %base = arith.muli %group, %group_pitch : index',
        f'        %out_base = arith.muli %group, {count} : index',
        f'        scf.for %column = %zero to {count} step %one {{']
    first = '%column'
    if vector:
        lines.append('          %first = arith.muli %column, %lanes : index')
        first = '%first'
    lines += [
        '          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {',
        '            %offset = arith.muli %row, %columns : index',
        '            %row_base = arith.addi %base, %offset : index']
    if resident:
        lines.append(f'            %shift = arith.muli %row, {"%lanes" if vector else "%one"} : index')
        lines.append(f'            %index = arith.addi %shift, {first} : index')
    else:
        lines.append(f'            %index = arith.addi %row_base, {first} : index')
    lines.extend(f'            %index{k} = arith.addi %index, %lane{k} : index' for k in range(1, lanes))
    carry = '%acc'
    for k in range(lanes):
        suffix = str(k) if vector else ''
        index = '%index' if k == 0 else f'%index{k}'
        lines += [f'            %p{suffix} = memref.load %predictions[{index}] : memref<{inputs}xf32>',
                  f'            %t{suffix} = memref.load %targets[{index}] : memref<{inputs}xf32>']
        lines += term_lines(suffix, form)
        result = '%next' if k == lanes - 1 else f'%partial{k}'
        lines.append(f'            {result} = arith.addf {carry}, %term{suffix} : f32')
        carry = result
    lines += [
        '            scf.yield %next : f32',
        '          }',
        '          %out_index = arith.addi %out_base, %column : index',
        f'          memref.store %total, %partials[%out_index] : memref<{outputs}xf32>',
        '        }',
        '      }',
        '      gpu.return',
        '    }',
        '  }',
        '}']
    source = ('\n'.join(lines) + '\n').encode()
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 3, "lower": 0, "upper": groups}],
                "buffers": [{"argument": 0, "alignment": alignment, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", inputs * 4]}]},
                            {"argument": 1, "alignment": alignment, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 1], "length": ["constant", inputs * 4]}]},
                            {"argument": 2, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 2], [1, 2]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": inputs},
                             {"allocation": 2, "extent": outputs}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4, inputs * 4, outputs * 4), (True, True, False))
    return source, contract, witness


def stages(groups, rows, columns, lanes, widths, form='xlogy'):
    """Ordered stage fixtures of one fixed tree; each width must divide its stage input count."""
    count = groups * columns // lanes
    result = {'partials': partials_fixture(groups, rows, columns, lanes, ALIGNMENT if lanes > 1 else 4, form)}
    for k, width in enumerate(widths):
        if width < 1 or count % width:
            raise ValueError("each stage width must divide its input count")
        result['sum%d' % (k + 1)] = _rewitness(sum_fixture(1, count // width, width))
        count = width
    result['mean'] = _rewitness(_hinge_mean(count, batch_size(groups, rows)))
    return result


def batch_size(groups, rows):
    """The batchmean divisor: the number of input rows."""
    return groups * rows


def small_caller(witness, arrays, integer):
    """Dense caller: list of little-endian FP32 arrays per allocation (None leaves poison)."""
    caller = copy.deepcopy(witness)
    caller.pop("windows", None)
    caller["arguments"][-1]["integer"] = integer
    for allocation, values in zip(caller["allocations"], arrays):
        allocation.pop("buffer")
        data = b'' if values is None else struct.pack('<' + str(len(values)) + 'f', *values)
        allocation["bytes"] = list(data + bytes([POISON]) * (allocation["size"] - len(data)))
    return caller


# ---------------------------------------------------------------------------
# Independent NumPy trace: one rounding per source operation; the declared log graph
# evaluated with a correctly rounded FMA.

LOG_COEFFICIENTS = (0x3db60889, 0xbe13457e, 0x3e18882b, 0xbe298f6b, 0x3e4c6bfa, 0xbe800303, 0x3eaaab75, 0xbefffffb)
LN2 = 0x3f317218


def fma(a, b, c):
    """Correctly rounded FP32 FMA of float32 arrays: exact FP64 product, TwoSum, round-to-odd, one rounding."""
    import numpy as np
    with np.errstate(all='ignore'):
        p = np.asarray(a, dtype=np.float32).astype(np.float64) * np.asarray(b, dtype=np.float32).astype(np.float64)
        c = np.asarray(c, dtype=np.float32).astype(np.float64)
        s = p + c
        pv = s - c
        lo = (p - pv) + (c - (s - pv))
        need = (lo != 0) & ((s.view(np.int64) & 1) == 0) & np.isfinite(s)
        s = np.where(need, np.nextafter(s, np.where(lo > 0, np.inf, -np.inf)), s)
        return s.astype(np.float32)


def log_words(raw):
    """``fp32-log-approx/v1`` on uint32 words (vectorized #358 graph)."""
    import numpy as np
    raw = np.asarray(raw, dtype=np.uint32)
    f32 = lambda w: np.asarray(w, dtype=np.uint32).view(np.float32)
    with np.errstate(all='ignore'):
        subnormal = raw < 0x00800000
        scaled = (f32(raw) * np.float32(8388608.0)).view(np.uint32)
        word = np.where(subnormal, scaled, raw).astype(np.int64)
        signed = (word - 0x3f3504f3) & 0xFFFFFFFF
        signed = np.where(signed >= 2 ** 31, signed - 2 ** 32, signed)
        exponent = (signed >> 23) & 0xFFFFFFFF
        mantissa = (word - ((exponent << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF
        exponent_word = (exponent + 0x4B400000) & 0xFFFFFFFF
        bias = np.where(subnormal, np.float32(-12582935.0), np.float32(-12582912.0)).astype(np.float32)
        e = (f32(exponent_word.astype(np.uint32)) + bias).astype(np.float32)
        f = (f32(mantissa.astype(np.uint32)) + np.float32(-1.0)).astype(np.float32)
        s = (f * f).astype(np.float32)
        q = fma(f32(np.uint32(LOG_COEFFICIENTS[0])), f, f32(np.uint32(LOG_COEFFICIENTS[1])))
        for c in LOG_COEFFICIENTS[2:]:
            q = fma(q, f, f32(np.uint32(c)))
        poly = fma(q, s, f)
        result = fma(e, f32(np.uint32(LN2)), poly).view(np.uint32)
    result = np.where(raw == 0x7F800000, np.uint32(0x7F800000), result)
    result = np.where(raw > 0x7F800000, np.uint32(0x7FC00000), result)
    result = np.where((raw & 0x7FFFFFFF) == 0, np.uint32(0xFF800000), result)
    return result.astype(np.uint32)


def log(values):
    import numpy as np
    return log_words(np.asarray(values, dtype=np.float32).view(np.uint32)).view(np.float32)


LG2_EXCEPTIONS = ROOT / 'study/compiler_requests/fp32-hw-approx/evidence/lg2_exception_table.txt'
_lg2_table = {}


def witness_lg2_words(raw):
    """The CPU model's ``fp32_lg2_nearest`` witness (extract/Extraction.v): the correctly rounded
    FP32 log2 of positive finite words, as ``(float)log2((double)a)`` (C ``log2`` through
    ``math.log2``) except the 138 tabulated words. NaN and negative words give the canonical NaN,
    both zeros ``-inf``, and ``+inf`` gives ``+inf``."""
    import numpy as np
    if not _lg2_table:
        for line in LG2_EXCEPTIONS.read_text().splitlines():
            if line.strip():
                word, value = line.split()
                _lg2_table[int(word, 16)] = int(value, 16)
    raw = np.asarray(raw, dtype=np.uint32)
    unique, inverse = np.unique(raw.reshape(-1), return_inverse=True)
    out = np.empty(unique.shape, dtype=np.uint32)
    for i, w in enumerate(unique.tolist()):
        if (w >> 23) & 0xFF == 0xFF:
            out[i] = 0x7FC00000 if (w & 0x7FFFFF or w >> 31) else 0x7F800000
        elif w & 0x7FFFFFFF == 0:
            out[i] = 0xFF800000
        elif w >> 31:
            out[i] = 0x7FC00000
        elif w in _lg2_table:
            out[i] = _lg2_table[w]
        else:
            value = struct.unpack('<f', struct.pack('<I', w))[0]
            out[i] = struct.unpack('<I', struct.pack('<f', math.log2(value)))[0]
    return out[inverse].reshape(raw.shape)


def log_hw(values):
    """``fp32-log-hw/v1`` with the witness model: ``mul.rn(lg2(x), ln 2)``; NaN gives the canonical NaN."""
    import numpy as np
    x = np.asarray(values, dtype=np.float32)
    with np.errstate(all='ignore'):
        y = np.multiply(witness_lg2_words(x.view(np.uint32)).view(np.float32), np.uint32(LN2).view(np.float32),
                        dtype=np.float32)
    return np.where(np.isnan(x), np.uint32(0x7FC00000).view(np.float32), y).astype(np.float32)


def term(predictions, targets, form='xlogy'):
    """Independent NumPy FP32 KL term in source order (PyTorch's xlogy(t, t) - t * log(p)).

    ``form='xlogy-hw'`` evaluates the hardware log with the model's witness functions."""
    import numpy as np
    p = np.asarray(predictions, dtype=np.float32)
    t = np.asarray(targets, dtype=np.float32)
    f = log_hw if form == 'xlogy-hw' else log
    with np.errstate(all='ignore'):
        a = np.multiply(t, f(t), dtype=np.float32)
        x = np.where(t == 0, np.float32(0.0), a).astype(np.float32)
        return np.subtract(x, np.multiply(t, f(p), dtype=np.float32), dtype=np.float32)


def reference(predictions, targets, shape, active=None, form='xlogy'):
    """Independent NumPy FP32 evaluation of the fixed tree; one rounding per source operation."""
    import numpy as np
    groups, rows, columns, lanes, widths = shape
    active = groups if active is None else active
    x = np.asarray(predictions, dtype='<f4').reshape(groups, rows, columns // lanes, lanes)
    y = np.asarray(targets, dtype='<f4').reshape(groups, rows, columns // lanes, lanes)
    partials = np.zeros((groups, columns // lanes), dtype='<f4')
    outputs = []
    with np.errstate(all='ignore'):
        for row in range(rows):
            values = term(x[:active, row], y[:active, row], form)
            for lane in range(lanes):
                np.add(partials[:active], values[..., lane], out=partials[:active])
        outputs.append(partials[:active].reshape(-1).copy())
        outputs += later_stages(partials.reshape(-1), shape)
    return outputs


def later_stages(values, shape):
    """Sum stages and the mean from the stage-1 partials (NumPy FP32)."""
    import numpy as np
    groups, rows, _, _, widths = shape
    outputs = []
    with np.errstate(all='ignore'):
        for width in widths:
            view = values.reshape(-1, width)
            sums = np.zeros(width, dtype='<f4')
            for row in range(view.shape[0]):
                np.add(sums, view[row], out=sums)
            outputs.append(sums)
            values = sums
        total = np.float32(0.0)
        for value in values:
            total = np.add(total, value, dtype=np.float32)
        mean = np.divide(total, np.float32(batch_size(groups, rows)), dtype=np.float32)
    outputs.append(np.asarray([mean], dtype='<f4'))
    return outputs


# ---------------------------------------------------------------------------
# Source-bound numerical policy

def path_additions(shape):
    """Rounded additions on the longest leaf-to-root path of the fixed tree."""
    groups, rows, columns, lanes, widths = shape
    count = groups * columns // lanes
    total = rows * lanes - 1
    for width in widths:
        total += count // width - 1
        count = width
    return total + count - 1


def bound(shape, entropy_norm, cross_norm, term_norm):
    """Absolute bound on |Y_kdsl - Y| for finite inputs without overflow or underflow to subnormal.

    ``entropy_norm = sum |t ln t| / B``, ``cross_norm = sum |t ln p| / B`` and
    ``term_norm = sum |t ln t - t ln p| / B`` over all elements, ``B`` the batch size; ``Y`` is
    the exact ``sum (t ln t - t ln p) / B`` (with ``0 ln 0 = 0``)."""
    n = path_additions(shape)
    # Each product t * log(.) has relative error (1 + 2^-21)(1 + u) - 1; the subtraction adds
    # one rounding of the difference of the two rounded products.
    product = (1 + LOG_RELATIVE) * (1 + UNIT) - 1
    leaf = product * (1 + UNIT) * (entropy_norm + cross_norm) + UNIT * term_norm
    gamma = n * UNIT / (1 - n * UNIT)
    tree = gamma * (term_norm + leaf)
    return {'path_additions': n, 'product_relative': product, 'gamma': gamma,
            'leaf_absolute': leaf, 'tree_absolute': tree, 'absolute': (leaf + tree) * (1 + UNIT)}


def log_hw_error(x):
    """Proved absolute bound of ``fp32-log-hw/v1`` on positive finite ``x`` (float64 array):
    ``|y - ln x| <= 2^-23 + 3 * 2^-24 |E| + 2^-23 |ln x| + 2^-150`` with ``2^E <= x < 2^(E+1)``
    (``fp32_log_hw_permitted_declared``, FloatingHardwareBound.v)."""
    import numpy as np
    x = np.asarray(x, dtype=np.float64)
    _, k = np.frexp(x)
    return 2.0 ** -23 + 3 * 2.0 ** -24 * np.abs(k - 1) + 2.0 ** -23 * np.abs(np.log(x)) + 2.0 ** -150


def term_error_hw(t, p, t_log_t, t_log_p):
    """Per-term bound of the hardware source on finite positive normal inputs (``t`` may be 0):

        |term^ - (t ln t - t ln p)| <= (1 + u) ((1 + u) |t| (D(t) + D(p)) + u (|t ln t| + |t ln p|)) + u |t ln t - t ln p|

    with ``D = log_hw_error``. ``t = 0`` gives ``x = +0`` and ``t * lp = 0`` exactly."""
    import numpy as np
    with np.errstate(all='ignore'):
        logs = np.where(t == 0, 0.0, np.abs(t) * (log_hw_error(np.where(t == 0, 1.0, t)) + log_hw_error(p)))
    return (1 + UNIT) * ((1 + UNIT) * logs + UNIT * (np.abs(t_log_t) + np.abs(t_log_p))) + UNIT * np.abs(t_log_t - t_log_p)


def hw_partial_limits(predictions, targets, shape):
    """Binary64 exact stage-1 partials and their declared hardware-source bounds (NumPy).

    Per partial of ``n = rows * lanes - 1`` additions: ``sum tb + gamma_n sum (|term| + tb)``
    with ``tb = term_error_hw``, plus 2^-149 per operation (subnormal rounding) and 2^-40 relative
    for the binary64 evaluation. Non-finite exact values give NaN limits (class-compared)."""
    import numpy as np
    groups, rows, columns, lanes, _ = shape
    p = np.asarray(predictions, dtype=np.float32).astype(np.float64).reshape(groups, rows, columns // lanes, lanes)
    t = np.asarray(targets, dtype=np.float32).astype(np.float64).reshape(groups, rows, columns // lanes, lanes)
    with np.errstate(all='ignore'):
        a = np.where(t == 0, 0.0, t * np.log(t))
        c = t * np.log(p)
        ex = a - c
        tb = term_error_hw(t, p, a, c)
        n = rows * lanes - 1
        gamma = n * UNIT / (1 - n * UNIT)
        exact, errors, magnitude = ex.sum(axis=(1, 3)), tb.sum(axis=(1, 3)), np.abs(ex).sum(axis=(1, 3))
        limit = errors + gamma * (magnitude + errors) + 4 * (n + 1) * 2.0 ** -149 + 2.0 ** -40 * (magnitude + errors)
    return exact.reshape(-1), limit.reshape(-1)


def bound_hw(shape,entropy_norm, cross_norm, term_norm, log_norm):
    """Absolute bound on |Y_kdsl - Y| for the hardware source, same premise as ``bound`` with
    positive normal predictions and nonnegative normal-or-zero targets.

    ``log_norm = sum_{t != 0} |t| (D(t) + D(p)) / B`` with ``D = log_hw_error``: the hardware log
    bound is absolute (it grows with |ln x| and the binade |E|), so each ``t * log`` product
    carries ``|t| D`` instead of a relative error of ``|t ln|``."""
    n = path_additions(shape)
    leaf = (1 + UNIT) * ((1 + UNIT) * log_norm + UNIT * (entropy_norm + cross_norm)) + UNIT * term_norm
    gamma = n * UNIT / (1 - n * UNIT)
    tree = gamma * (term_norm + leaf)
    return {'path_additions': n, 'gamma': gamma, 'log_norm': log_norm,
            'leaf_absolute': leaf, 'tree_absolute': tree, 'absolute': (leaf + tree) * (1 + UNIT)}


def save_fixture(directory, shape=SMALL, form='xlogy'):
    directory.mkdir(parents=True, exist_ok=True)
    for name, (source, contract, witness) in stages(*shape, form=form).items():
        stage = directory / name
        stage.mkdir(exist_ok=True)
        (stage / 'source.mlir').write_bytes(source)
        for file, value in [('contract.json', contract), ('witness.json', witness)]:
            (stage / file).write_text(json.dumps(value, indent=2) + '\n')


def pinned_problem():
    source = PACKAGE / 'upstream' / UPSTREAM
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    groups, rows, columns, lanes, widths = ORIGINAL
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/98_KLDivLoss',
       'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(source),
         'license': 'MIT', 'license_sha256': digest(PACKAGE / 'upstream/LICENSE'),
         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(PACKAGE / 'upstream/eval.py')},
       'benchmark': {'dtype': 'float32', 'predictions_shape': [BATCH, COLUMNS], 'targets_shape': [BATCH, COLUMNS],
         'inputs': 'predictions = (rand(16384, 16384) * scale).softmax(-1) with one scalar scale = rand(()); '
                   'targets = rand(16384, 16384).softmax(-1)',
         'output_shape': [], 'operator': "torch.nn.functional.kl_div(torch.log(predictions), targets, reduction='batchmean')",
         'pytorch_formula': 'sum(xlogy(t, t) - t * log(p)) / 16384, xlogy(x, y) = isnan(y) ? NaN : (x == 0 ? 0 : x * log(y))',
         'input_bytes': 2 * BATCH * COLUMNS * 4},
       'numerical_contract': {
         'source': f'fixed FP32 tree: {groups} x {columns // lanes} zero-initialized folds of {rows * lanes} KL terms '
                   f'({rows} rows, then {lanes} adjacent columns), increasing-row sum stages of widths {list(widths)}, '
                   'one increasing fold of the last sums and one correctly rounded FP32 division by the batch size 16384',
         'term': 'PyTorch formula in source order: a = t * log(t); x = (t <= 0) ? ((0 <= t) ? +0 : a) : a; '
                 'term = x - t * log(p). x is xlogy(t, t): +0 exactly when t == +-0, NaN when t is NaN',
         'log': 'fp32-log-approx/v1 (#358), proved relative error 2^-21 for finite x > 0; log(+-0) = -inf, '
                'log(+inf) = +inf, NaN for NaN and negative inputs',
         'source_bound': 'for finite inputs without overflow or subnormal underflow of products and sums: '
                         '|Y_kdsl - Y| <= (1 + u) * (L + gamma_n * (T + L)), L = ((1 + 2^-21)(1 + u) - 1)(1 + u) (E + C) + u T, '
                         'E = sum|t ln t| / B, C = sum|t ln p| / B, T = sum|t ln t - t ln p| / B, '
                         f'gamma_n = n u / (1 - n u), n = {path_additions(ORIGINAL)} additions on every leaf-to-root path, '
                         'u = 2^-24 (workload.bound)',
         'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
         'boundary': 'The upstream operator does not specify a reduction tree or logarithm. KDSL proves each stage exact '
                     'against its own source; the source bound is a written derivation from the proved log bound; '
                     'finite comparison to the actual pinned Model is separate evidence (#243).'},
       'hardware_source': {
         'issue': 'https://github.com/ut-infraai/kcert/issues/373',
         'term': 'the same formula and order with math.log {kcert.arithmetic = "fp32-log-hw/v1"}: lg2.approx.f32, then mul.rn by '
                 '0x3F317218 (ln 2); stage 1 only, the later stages are unchanged',
         'log': 'proved for every permitted result (fp32_log_hw_permitted_declared): positive finite x in binade E gives finite y with '
                '|y - ln x| <= 2^-23 + 3 * 2^-24 |E| + 2^-23 |ln x| + 2^-150 = D(x); the device premise is '
                'a100_fp32_approx_instructions_conformance (hypothesis, docs/FP32_HW_APPROX_GUIDE.md)',
         'tree': f'{HW_ORIGINAL[0]} x {HW_ORIGINAL[2] // HW_ORIGINAL[3]} folds of {HW_ORIGINAL[1] * HW_ORIGINAL[3]} terms, '
                 f'sum widths {list(HW_ORIGINAL[4])}, n = {path_additions(HW_ORIGINAL)} additions on every path',
         'source_bound': 'for finite positive normal predictions and nonnegative normal-or-zero targets without overflow or '
                         'subnormal underflow of products and sums: |Y_kdsl - Y| <= (1 + u) (L + gamma_n (T + L)), '
                         'L = (1 + u) ((1 + u) H + u (E + C)) + u T, H = sum_{t != 0} |t| (D(t) + D(p)) / B (workload.bound_hw)',
         'native_observation': 'the compiler derives no observation for a hardware site inside an ordered fold '
                               '(unsupported-arithmetic-observation/v1); small native callers run with observe_only and are '
                               'compared by the caller: framing bitwise, active partials within the declared per-partial bound'},
       'formal_scope': {'small_tree': [*SMALL[:4], list(SMALL[4])], 'original_tree': [*ORIGINAL[:4], list(ORIGINAL[4])],
         'stage_generator': 'workload.stages', 'kernel_specific_production_proofs': False},
       'starting_revision': '7a27ea79'}


if __name__ == '__main__':
    save_fixture(PACKAGE / 'stages')
    # The hardware source (#373) differs from the parity source only in stage 1.
    source, contract, witness = stages(*SMALL, form='xlogy-hw')['partials']
    hw = PACKAGE / 'stages' / 'partials-hw'
    hw.mkdir(exist_ok=True)
    (hw / 'source.mlir').write_bytes(source)
    for file, value in [('contract.json', contract), ('witness.json', witness)]:
        (hw / file).write_text(json.dumps(value, indent=2) + '\n')
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
