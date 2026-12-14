"""KernelBench L1 #24 LogSoftmax as a six-stage KDSL source pipeline with an online partial pass.

The pinned operator is ``torch.log_softmax(x, dim=1)`` on FP32 ``[4096, 393216]``.
Each row is processed independently.

Source algorithm ``online-partials-logsumexp/v1``. Stages 1-4 are the row statistics of
the Softmax study (#238, ``kernelbench_softmax/online``), copied unchanged: a tree is
``(rows, width, steps, lanes, rows2)``; each row is a row-major ``[steps, columns]`` block
(``columns = width / steps``) split into ``packets = columns / lanes`` packets of ``lanes``
adjacent columns. ``exp`` is the declared ``fp32-exp-approx/v1`` graph and ``log`` the
declared ``fp32-log-approx/v1`` graph.

1. ``partial``: for every packet, a two-carry fold over increasing steps with
   ``m = -inf`` and ``s = 0``. Per step: ``m' = max(m, x_0, ..., x_{L-1})`` by the
   NaN-propagating ordered max, ``f = (m' <= m) ? 1 : exp(m - m')``, then
   ``s' = (((s * f) + t_0) + ...) + t_{L-1}`` with ``t_l = (x_l <= -inf) ? 0 : exp(x_l - m')``.
   Stores ``pm`` and ``ps``, one pair per packet.
2. ``rowmax_a``: the ``packets`` maxima of a row viewed as ``[rows2, width2]``
   (``width2 = packets / rows2``); one ordered max fold per column over increasing rows.
3. ``rowmax_b``: one ordered max fold of the ``width2`` values of each row: ``M``.
4. ``sum_a``: the same ``[rows2, width2]`` view: ``acc + ps_j * exp(pm_j - M)`` per
   column over increasing rows, from ``+0``.
5. ``sum_b``: one increasing fold of the ``width2`` values of each row from ``+0``,
   then one declared ``L = log(S)`` per row.
6. ``normalize``: ``y[i] = (x[i] - M[r]) - L[r]`` with ``r = i / width``; no exponential.

Every addition, subtraction and multiplication is one nearest-even FP32 operation fixed
by the source; there is no reassociation and no fast-math flag.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE / 'upstream'
UPSTREAM_FILE = '24_LogSoftmax.py'
ROWS, WIDTH = 4096, 393216
ORIGINAL = (4096, 393216, 16, 16, 24)
SMALL = (3, 256, 2, 16, 2)
ALGORITHM = 'online-partials-logsumexp/v1'
EXP = '{kcert.arithmetic = "fp32-exp-approx/v1"}'
LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'
STAGES = ('partial', 'rowmax_a', 'rowmax_b', 'sum_a', 'sum_b', 'normalize')
NAMES = ('x', 'pm', 'ps', 'q', 'maximum', 't', 'logsum', 'y')
WORKSPACE = NAMES[1:7]
OUTPUT = 7
ROWS_ARGUMENT, COUNT_ARGUMENT = 8, 9
# Shared caller arguments: the eight allocations, then active rows and active elements.
BINDINGS = ([0, 1, 2, 8], [1, 3, 8], [3, 4, 8], [1, 2, 4, 5, 8], [5, 6, 8], [0, 4, 6, 7, 9])
# Logsumexp takes seven allocations and the active row count. Its final fold reads
# t and maximum, then writes one logsumexp per row to allocation 6.
LOGSUMEXP_BINDINGS = tuple(b[:-1] + [7] for b in BINDINGS[:4]) + ([5, 4, 6, 7],)
STAGE_WRITES = ((1, 2), (3,), (4,), (5,), (6,), (7,))
ALIGNMENT = 16
GUARD = 16
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'
NEG_INF = '0xFF800000'


def dimensions(rows, width, steps, lanes, rows2):
    """columns, packets, width2."""
    if min(rows, width, steps, lanes, rows2) < 1:
        raise ValueError('positive static capacities required')
    if width % steps or (width // steps) % lanes or (width // steps // lanes) % rows2:
        raise ValueError('whole steps, lane packets and combine rows required')
    if rows * width >= 2 ** 31:
        raise ValueError('flat input capacity must stay below 2^31 elements')
    columns = width // steps
    packets = columns // lanes
    return columns, packets, packets // rows2


def max_step(out, acc, value, tag):
    """NaN-propagating ordered max: the later NaN, else the first strictly greater value."""
    return [f'            %gt{tag} = arith.cmpf ogt, {value}, {acc} : f32',
            f'            %un{tag} = arith.cmpf uno, {value}, {value} : f32',
            f'            %or{tag} = arith.select %gt{tag}, {value}, {acc} : f32',
            f'            {out} = arith.select %un{tag}, {value}, %or{tag} : f32']


def partial_source(*shape):
    rows, width, steps, lanes, _ = shape
    columns, packets, _ = dimensions(*shape)
    inputs, outputs = rows * width, rows * packets
    lines = [
        f'    gpu.func @logsoftmax_partial(%x: memref<{inputs}xf32>, %pm: memref<{outputs}xf32>, '
        f'%ps: memref<{outputs}xf32>, %rows: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %steps = arith.constant {steps} : index',
        f'      %columns = arith.constant {columns} : index',
        f'      %packets = arith.constant {packets} : index',
        f'      %lanes = arith.constant {lanes} : index']
    lines += [f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes)]
    lines += [
        f'      %row_pitch = arith.constant {width} : index',
        f'      %negative_infinity = arith.constant {NEG_INF} : f32',
        '      %positive_zero = arith.constant 0.0 : f32',
        '      %unit = arith.constant 1.0 : f32',
        '      scf.for %row = %zero to %rows step %one {',
        '        %base = arith.muli %row, %row_pitch : index',
        '        %out_base = arith.muli %row, %packets : index',
        '        scf.for %column = %zero to %packets step %one {',
        '          %first = arith.muli %column, %lanes : index',
        '          %m, %s = scf.for %step = %zero to %steps step %one '
        'iter_args(%a = %negative_infinity, %b = %positive_zero) -> (f32, f32) {',
        '            %offset = arith.muli %step, %columns : index',
        '            %step_base = arith.addi %base, %offset : index',
        '            %index0 = arith.addi %step_base, %first : index']
    lines += [f'            %index{k} = arith.addi %index0, %lane{k} : index' for k in range(1, lanes)]
    lines += [f'            %v{k} = memref.load %x[%index{k}] : memref<{inputs}xf32>' for k in range(lanes)]
    acc = '%a'
    for k in range(lanes):
        out = '%a_next' if k == lanes - 1 else f'%mx{k}'
        lines += max_step(out, acc, f'%v{k}', k)
        acc = out
    lines += [
        '            %same = arith.cmpf ole, %a_next, %a : f32',
        '            %rescale_argument = arith.subf %a, %a_next : f32',
        f'            %rescale_exp = math.exp %rescale_argument {EXP} : f32',
        '            %rescale = arith.select %same, %unit, %rescale_exp : f32',
        '            %r = arith.mulf %b, %rescale : f32']
    previous = '%r'
    for k in range(lanes):
        out = '%b_next' if k == lanes - 1 else f'%r{k}'
        lines += [
            f'            %lowest{k} = arith.cmpf ole, %v{k}, %negative_infinity : f32',
            f'            %d{k} = arith.subf %v{k}, %a_next : f32',
            f'            %e{k} = math.exp %d{k} {EXP} : f32',
            f'            %t{k} = arith.select %lowest{k}, %positive_zero, %e{k} : f32',
            f'            {out} = arith.addf {previous}, %t{k} : f32']
        previous = out
    lines += [
        '            scf.yield %a_next, %b_next : f32, f32',
        '          }',
        '          %out_index = arith.addi %out_base, %column : index',
        f'          memref.store %m, %pm[%out_index] : memref<{outputs}xf32>',
        f'          memref.store %s, %ps[%out_index] : memref<{outputs}xf32>',
        '        }',
        '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def column_fold(name, rows, pitch, fold_rows, arguments, initial, body, result, outputs_name, epilogue=''):
    """Generic column fold of each row's ``pitch`` values viewed as ``[fold_rows, pitch / fold_rows]``."""
    columns = pitch // fold_rows
    return (HEADER + f'''    gpu.func @logsoftmax_{name}({arguments}, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %fold_rows = arith.constant {fold_rows} : index
      %columns = arith.constant {columns} : index
      %row_pitch = arith.constant {pitch} : index
      %initial = arith.constant {initial} : f32
      %unit = arith.constant 1.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %row_pitch : index
        %out_base = arith.muli %row, %columns : index
{'' if 'maximum_row' not in body else ''}        scf.for %column = %zero to %columns step %one {{
{body}
          %out_index = arith.addi %out_base, %column : index
{epilogue}          memref.store {result}, %{outputs_name}[%out_index] : memref<{rows * columns}xf32>
        }}
      }}
''' + FOOTER).encode()


def max_fold(name, rows, pitch, fold_rows, source_name, output_name):
    columns = pitch // fold_rows
    inputs = rows * pitch
    steps = '\n'.join('  ' + line for line in max_step('%next', '%acc', '%value', ''))
    body = f'''          %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %fold, %columns : index
            %fold_base = arith.addi %base, %offset : index
            %index = arith.addi %fold_base, %column : index
            %value = memref.load %{source_name}[%index] : memref<{inputs}xf32>
{steps}
            scf.yield %next : f32
          }}'''
    arguments = f'%{source_name}: memref<{inputs}xf32>, %{output_name}: memref<{rows * columns}xf32>'
    return column_fold(name, rows, pitch, fold_rows, arguments, NEG_INF, body, '%folded', output_name)


def rowmax_a_source(*shape):
    _, packets, _ = dimensions(*shape)
    return max_fold('rowmax_a', shape[0], packets, shape[4], 'pm', 'q')


def rowmax_b_source(*shape):
    _, _, width2 = dimensions(*shape)
    return max_fold('rowmax_b', shape[0], width2, width2, 'q', 'maximum')


def sum_a_source(*shape):
    rows, rows2 = shape[0], shape[4]
    _, packets, width2 = dimensions(*shape)
    inputs = rows * packets
    body = f'''          %shift = memref.load %maximum[%row] : memref<{rows}xf32>
          %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %fold, %columns : index
            %fold_base = arith.addi %base, %offset : index
            %index = arith.addi %fold_base, %column : index
            %partial_max = memref.load %pm[%index] : memref<{inputs}xf32>
            %partial_sum = memref.load %ps[%index] : memref<{inputs}xf32>
            %difference = arith.subf %partial_max, %shift : f32
            %scale = math.exp %difference {EXP} : f32
            %term = arith.mulf %partial_sum, %scale : f32
            %next = arith.addf %acc, %term : f32
            scf.yield %next : f32
          }}'''
    arguments = (f'%pm: memref<{inputs}xf32>, %ps: memref<{inputs}xf32>, %maximum: memref<{rows}xf32>, '
                 f'%t: memref<{rows * width2}xf32>')
    return column_fold('sum_a', rows, packets, rows2, arguments, '0.0', body, '%folded', 't')


def sum_b_source(*shape, add_maximum=False):
    rows = shape[0]
    _, _, width2 = dimensions(*shape)
    inputs = rows * width2
    body = f'''          %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %fold, %columns : index
            %fold_base = arith.addi %base, %offset : index
            %index = arith.addi %fold_base, %column : index
            %value = memref.load %t[%index] : memref<{inputs}xf32>
            %next = arith.addf %acc, %value : f32
            scf.yield %next : f32
          }}'''
    epilogue = f'          %logarithm = math.log %folded {LOG} : f32\n'
    if add_maximum:
        arguments = f'%t: memref<{inputs}xf32>, %maximum: memref<{rows}xf32>, %y: memref<{rows}xf32>'
        epilogue += (f'          %shift = memref.load %maximum[%row] : memref<{rows}xf32>\n'
                     '          %result = arith.addf %logarithm, %shift : f32\n')
        return column_fold('sum_b', rows, width2, width2, arguments, '0.0', body, '%result', 'y', epilogue)
    arguments = f'%t: memref<{inputs}xf32>, %logsum: memref<{rows}xf32>'
    return column_fold('sum_b', rows, width2, width2, arguments, '0.0', body, '%logarithm', 'logsum', epilogue)


def normalize_source(*shape):
    """``%count`` is the active element count; the operator passes ``rows * width``."""
    rows, width = shape[:2]
    inputs = rows * width
    return (HEADER + f'''    gpu.func @logsoftmax_normalize(%x: memref<{inputs}xf32>, %maximum: memref<{rows}xf32>, %logsum: memref<{rows}xf32>, %y: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %row_pitch = arith.constant {width} : index
      scf.for %index = %zero to %count step %one {{
        %row = arith.divui %index, %row_pitch : index
        %shift = memref.load %maximum[%row] : memref<{rows}xf32>
        %logarithm = memref.load %logsum[%row] : memref<{rows}xf32>
        %v = memref.load %x[%index] : memref<{inputs}xf32>
        %difference = arith.subf %v, %shift : f32
        %value = arith.subf %difference, %logarithm : f32
        memref.store %value, %y[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def sources(*shape):
    return (partial_source(*shape), rowmax_a_source(*shape), rowmax_b_source(*shape), sum_a_source(*shape),
            sum_b_source(*shape), normalize_source(*shape))


def allocation_sizes(*shape):
    """x, pm, ps, q, maximum, t, logsum, y in bytes."""
    rows, width = shape[:2]
    _, packets, width2 = dimensions(*shape)
    return [rows * width * 4, rows * packets * 4, rows * packets * 4, rows * width2 * 4, rows * 4,
            rows * width2 * 4, rows * 4, rows * width * 4]


def workspace_words(*shape):
    """Words per row of pm, ps, q, maximum, t and logsum."""
    _, packets, width2 = dimensions(*shape)
    return (packets, packets, width2, 1, width2, 1)


def contracts(*shape, row_result=False):
    rows, width = shape[:2]
    sizes = allocation_sizes(*shape)
    result = []
    bindings = LOGSUMEXP_BINDINGS if row_result else BINDINGS
    for stage, (binding, writes) in enumerate(zip(bindings, STAGE_WRITES)):
        allocations = binding[:-1]
        buffers = []
        for position, allocation in enumerate(allocations):
            readable = allocation not in writes
            alignment = ALIGNMENT if stage == 0 and allocation == 0 else 4
            buffers.append({'argument': position, 'alignment': alignment, 'readable': readable,
                            'writable': not readable,
                            'initialized': [{'start': ['view_offset', position],
                                             'length': ['constant', sizes[allocation]]}] if readable else []})
        separations = [[i, j] for i in range(len(allocations)) for j in range(i + 1, len(allocations))
                       if allocations[i] in writes or allocations[j] in writes]
        upper = rows * width if binding[-1] == COUNT_ARGUMENT else rows
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


PATTERNS = ([0], [0x5a], [0x5b], [0x3c], [0x3d], [0x2c], [0x2d], [0xa5])


def shared_caller(*shape, active=0):
    """Compact caller: eight allocations, active rows and active elements.

    Workspace is initialized with fixed patterns because the pipeline checker
    requires every region read by any stage to be initialized at setup."""
    sizes = allocation_sizes(*shape)
    width = shape[1]
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 0,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': PATTERNS[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + [{'integer': active}, {'integer': active * width}],
            'allocations': allocations}


def stage_witness(caller, stage):
    """Project the shared caller onto one stage's arguments and allocations."""
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


def bytes_caller(caller, words, active, width, count=None):
    """Dense small caller with explicit FP32 input words (uint32)."""
    dense = copy.deepcopy(caller)
    dense['arguments'][ROWS_ARGUMENT]['integer'] = active
    dense['arguments'][COUNT_ARGUMENT]['integer'] = active * width if count is None else count
    payload = struct.pack('<%dI' % len(words), *[int(w) for w in words])
    for entry in dense['allocations']:
        segments = entry.pop('buffer')['segments']
        data = bytearray()
        for segment in segments:
            pattern = bytes(segment['buffer']['bytes'])
            data += (pattern * segment['size'])[:segment['size']]
        if entry['identity'] == 0:
            data[:len(payload)] = payload
        entry['bytes'] = list(data)
    return dense


# ---------------------------------------------------------------------------
# Independent NumPy trace (one rounding per operation, libm fmaf for the declared graph)

EXP_COEFFICIENTS = (0x3AB60B61, 0x3C088889, 0x3D2AAAAB, 0x3E2AAAAB, 0x3F000000, 0x3F800000, 0x3F800000)


def exp_words(raw):
    """Vectorized fp32-exp-approx/v1 on uint32 words, with numpy float32 and an exact FMA.

    The FMA is evaluated exactly as round(a*b + c): a*b is exact in float64 and
    the sum is formed with an error-free transformation before one rounding."""
    import numpy as np
    raw = np.asarray(raw, dtype=np.uint32)
    x = raw.view(np.float32)
    with np.errstate(all='ignore'):
        shifter = fma(x, np.uint32(0x3FB8AA3B).view(np.float32), np.uint32(0x4B400000).view(np.float32))
        integer = (shifter + np.uint32(0xCB400000).view(np.float32)).astype(np.float32)
        reduced = fma(integer, np.uint32(0xBF317218).view(np.float32), x)
        poly = np.full(x.shape, np.uint32(EXP_COEFFICIENTS[0]).view(np.float32), dtype=np.float32)
        for c in EXP_COEFFICIENTS[1:]:
            poly = fma(poly, reduced, np.uint32(c).view(np.float32))
    word = (poly.view(np.uint32).astype(np.uint64) + (shifter.view(np.uint32).astype(np.uint64) << np.uint64(23)))
    word = (word & np.uint64(0xFFFFFFFF)).astype(np.uint32)
    word = np.where((raw >= 0x42B17218) & (raw < 0x80000000), np.uint32(0x7F800000), word)
    word = np.where(raw > 0xC2AE0000, np.uint32(0), word)
    word = np.where((raw & 0x7FFFFFFF) > 0x7F800000, np.uint32(0x7FC00000), word)
    return word.astype(np.uint32)


def fma(a, b, c):
    """Correctly rounded FP32 fused multiply-add of float32 arrays.

    ``p = a*b`` is exact in float64 and TwoSum gives ``p + c = s + e`` exactly.
    Since every float32 midpoint is a float64 value, ``s`` lies on the same side
    of each midpoint as the exact sum, or on it; only in the latter case does
    ``e`` decide the float32 rounding."""
    import numpy as np
    with np.errstate(all='ignore'):
        a = np.asarray(a, dtype=np.float32).astype(np.float64)
        b = np.asarray(b, dtype=np.float32).astype(np.float64)
        c = np.asarray(c, dtype=np.float32).astype(np.float64)
        p = a * b
        s = p + c
        bb = s - p
        e = (p - (s - bb)) + (c - bb)
        r = s.astype(np.float32)
        back = r.astype(np.float64)
        other = np.where(s > back, np.nextafter(r, np.float32(np.inf)), np.nextafter(r, np.float32(-np.inf)))
        middle = (back + other.astype(np.float64)) / 2
        tie = np.isfinite(s) & np.isfinite(middle) & (s == middle) & (s != back) & (e != 0)
        toward = np.where(e > 0, np.nextafter(r, np.float32(np.inf)), np.nextafter(r, np.float32(-np.inf)))
        # On a tie r is one neighbour; move to the neighbour on the side of e if r is not already there.
        r = np.where(tie & ((e > 0) != (back > s)), toward, r)
    return r.astype(np.float32)


def _exp(values):
    import numpy as np
    return exp_words(np.asarray(values, dtype=np.float32).view(np.uint32)).view(np.float32)


def _max(acc, value):
    """The source's ordered max step on float32 arrays."""
    import numpy as np
    with np.errstate(all='ignore'):
        ordered = np.where(value > acc, value, acc)
        return np.where(np.isnan(value), value, ordered).astype(np.float32)


LOG_KERNEL = (0xBEFFFFFB, 0x3EAAAB75, 0xBE800303, 0x3E4C6BFA, 0xBE298F6B, 0x3E18882B, 0xBE13457E, 0x3DB60889)
LOG_LN2, LOG_SPLIT = 0x3F317218, 0x3F3504F3


def log_words(raw):
    """Vectorized fp32-log-approx/v1 (docs/FP32_LOG_GUIDE.md) on uint32 words, numpy float32 and an exact FMA."""
    import numpy as np
    raw = np.asarray(raw, dtype=np.uint32)

    def word(value):
        return np.full(raw.shape, np.uint32(value).view(np.float32), dtype=np.float32)
    with np.errstate(all='ignore'):
        x = raw.view(np.float32)
        subnormal = raw < 0x00800000
        scaled = np.where(subnormal, (x * np.float32(8388608.0)).astype(np.float32).view(np.uint32), raw)
        exponent = (scaled.astype(np.int64) - LOG_SPLIT).astype(np.uint32).view(np.int32) >> 23
        mantissa = (scaled.astype(np.int64) - (exponent.astype(np.int64) << 23)) & 0xFFFFFFFF
        exponent_word = ((exponent.astype(np.int64) + 0x4B400000) & 0xFFFFFFFF).astype(np.uint32)
        bias = np.where(subnormal, np.float32(-12582935.0), np.float32(-12582912.0)).astype(np.float32)
        e = (exponent_word.view(np.float32) + bias).astype(np.float32)
        f = (mantissa.astype(np.uint32).view(np.float32) + np.float32(-1.0)).astype(np.float32)
        square = (f * f).astype(np.float32)
        q = word(LOG_KERNEL[-1])
        for coefficient in reversed(LOG_KERNEL[:-1]):
            q = fma(q, f, word(coefficient))
        result = fma(e, word(LOG_LN2), fma(q, square, f)).view(np.uint32)
    result = np.where(raw == 0x7F800000, np.uint32(0x7F800000), result)
    result = np.where(raw > 0x7F800000, np.uint32(0x7FC00000), result)
    result = np.where((raw & 0x7FFFFFFF) == 0, np.uint32(0xFF800000), result)
    return result.astype(np.uint32)


def oracle(words, shape, active=None):
    """Independent NumPy evaluation of the source trace for the active rows.

    Returns pm, ps, q, maximum, t, logsum and y (flattened per row)."""
    import numpy as np
    rows, width, steps, lanes, rows2 = shape
    columns, packets, width2 = dimensions(*shape)
    active = rows if active is None else active
    f = np.float32
    x = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(rows, steps, packets, lanes)[:active]
    with np.errstate(all='ignore'):
        m = np.full((active, packets), -np.inf, dtype=np.float32)
        s = np.zeros((active, packets), dtype=np.float32)
        for step in range(steps):
            v = x[:, step]
            nm = m
            for lane in range(lanes):
                nm = _max(nm, v[:, :, lane])
            rescale = np.where(nm <= m, f(1), _exp((m - nm).astype(np.float32))).astype(np.float32)
            r = (s * rescale).astype(np.float32)
            for lane in range(lanes):
                t = np.where(v[:, :, lane] <= f(-np.inf), f(0), _exp((v[:, :, lane] - nm).astype(np.float32)))
                r = (r + t.astype(np.float32)).astype(np.float32)
            m, s = nm, r
        pm, ps = m, s

        def max_fold(values, fold_rows):
            blocks = values.reshape(active, fold_rows, values.shape[1] // fold_rows)
            acc = np.full((active, blocks.shape[2]), -np.inf, dtype=np.float32)
            for i in range(fold_rows):
                acc = _max(acc, blocks[:, i])
            return acc
        q = max_fold(pm, rows2)
        maximum = max_fold(q, width2)[:, 0]
        blocks_m = pm.reshape(active, rows2, width2)
        blocks_s = ps.reshape(active, rows2, width2)
        t = np.zeros((active, width2), dtype=np.float32)
        for i in range(rows2):
            scale = _exp((blocks_m[:, i] - maximum[:, None]).astype(np.float32))
            t = (t + (blocks_s[:, i] * scale).astype(np.float32)).astype(np.float32)
        total = np.zeros(active, dtype=np.float32)
        for i in range(width2):
            total = (total + t[:, i]).astype(np.float32)
        logsum = log_words(total.view(np.uint32)).view(np.float32)
        flat = x.reshape(active, width)
        y = ((flat - maximum[:, None]).astype(np.float32) - logsum[:, None]).astype(np.float32)
    return pm, ps, q, maximum, t, logsum, y


# ---------------------------------------------------------------------------
# Source-bound numerical policy (README, "Numerical policy")

UNIT = 2.0 ** -24
EXP_RELATIVE = 2.0 ** -20


LOG_RELATIVE = 2.0 ** -21


def denominator_bound(shape):
    """Relative error ``D`` of the computed row sum ``S`` against ``Σ exp(x_j - M)``.

    This is the Softmax study's derivation (#238), unchanged: ``K`` exponentials and ``A``
    roundings lie on any term's path to ``S``; the subtraction roundings contribute at most
    ``u ln(width)`` through the softmax-weighted average of ``M - x``; flushes add less
    than ``3 width 2^-125`` relative to ``S >= 1``."""
    import math
    rows, width, steps, lanes, rows2 = shape
    _, _, width2 = dimensions(*shape)
    k = steps + 1
    a = (steps - 1) + 1 + lanes * steps + rows2 + width2
    gamma = (1 + EXP_RELATIVE) ** k * (1 + UNIT) ** a - 1
    subtraction = 1.00001 * UNIT * math.log(width)
    underflow = 3 * width * 2.0 ** -125
    return {'exponentials_per_path': k, 'roundings_per_path': a, 'gamma': gamma,
            'subtraction_term': subtraction, 'denominator_relative': (1 + gamma) * (1 + subtraction) - 1 + underflow}


def bound(shape):
    """Uniform bound ``|Y - y| <= relative * |y| + absolute`` for every finite row whose
    shifted values ``x_i - M`` round to finite values.

    ``y = (x_i - μ) - ln Σ exp(x_j - μ)`` is the exact log-softmax of the row.
    ``|ln S_hat - ln S| <= -ln(1 - D)``; the declared log adds ``2^-21 |ln S_hat|`` with
    ``0 <= ln S <= ln(width)``; the two strict subtractions add ``u |x_i - M| <= u |y|`` and
    ``u |d - L|``, since ``|y| = (M - x_i) + ln S`` with both terms nonnegative. A subnormal
    result adds at most ``2^-150``."""
    import math
    width = shape[1]
    record = denominator_bound(shape)
    d = record['denominator_relative']
    log_sum = -math.log1p(-d) + LOG_RELATIVE * (math.log(width) + math.log1p(d))
    relative = 2 * UNIT + UNIT ** 2
    absolute = log_sum * (1 + UNIT) + 2.0 ** -150
    record.update({'log_sum_absolute': log_sum, 'relative': relative, 'absolute': absolute,
                   'criterion_fraction_at_y_0': absolute / 1e-4,
                   'criterion_fraction_at_ln_width': (absolute + relative * math.log(width))
                   / (1e-4 + 1e-4 * math.log(width))})
    return record
