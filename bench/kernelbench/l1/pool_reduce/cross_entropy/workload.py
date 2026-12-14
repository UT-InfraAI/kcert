"""KernelBench L1 #95 cross-entropy as a five-stage KDSL source pipeline.

The pinned operator is ``torch.nn.functional.cross_entropy(predictions, targets)`` with the
defaults (``weight=None``, ``ignore_index=-100``, ``reduction='mean'``, ``label_smoothing=0``)
on FP32 predictions ``[32768, 4096]`` and int64 targets ``[32768]``. It returns one FP32 scalar
``sum_i w_i * l_i / sum_i w_i`` with ``w_i = (t_i != -100)`` and
``l_i = logsumexp(x_i) - x_i[t_i]``.

Source algorithm ``cross-entropy-online-select/v1``. A tree is
``(rows, classes, steps, lanes, n1, n2)``: each row is a row-major ``[steps, columns]`` block
(``columns = classes / steps``) split into ``packets = columns / lanes`` packets of ``lanes``
adjacent columns. ``exp`` is ``fp32-exp-approx/v1`` and ``log`` is ``fp32-log-approx/v1``.

1. ``partial``: for every packet, the Softmax #238 two-carry online fold over increasing steps
   (``m = -inf``, ``s = +0``), plus a third carry ``g`` that selects the input
   element whose flat index equals ``row * classes + index_castui(t)``. Each packet holds at most
   one column of a row, so ``g`` is ``x[row, t]`` in the packet that contains ``t`` and ``-0``
   in every other packet. The third carry starts from ``-0``.
   Stores ``pm``, ``ps`` and ``px``.
2. ``loss``: per row, the same online fold over the ``packets`` partials (``m`` by the ordered
   max, ``s' = s * f + (pm_j <= -inf ? 0 : ps_j * exp(pm_j - m'))``) and the increasing sum
   ``g = (((-0) + px_0) + px_1) + ...``. Adding ``-0`` is exact for every FP32 value, so ``g`` is
   the selected label value exactly. Then ``l = (M - g) + log(S)``.
   ``loss = t <u classes ? l : (t == -100 ? +0 : NaN)``, ``weight = t == -100 ? +0 : 1``.
3. ``sum1``: the ``[rows / n1, n1]`` view of ``loss`` and ``weight``: two increasing-row folds per
   column from ``+0``.
4. ``sum2``: the same on the ``[n1 / n2, n2]`` view of the ``sum1`` outputs.
5. ``mean``: two increasing folds of the ``n2`` values, then one division ``L / W``.

Every addition, subtraction, multiplication and division is one nearest-even FP32 operation
fixed by the source; there is no reassociation and no fast-math flag. The label never indexes
memory: the only label uses are an index comparison, integer selections and comparisons.
"""
from __future__ import annotations

import copy
import math
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[5]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.norm.softmax.online.workload import (max_step, exp_words, _max, HEADER, FOOTER,
                                                                 NEG_INF, EXP)

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE / 'upstream'
UPSTREAM_FILE = '95_CrossEntropyLoss.py'
ROWS, CLASSES = 32768, 4096
IGNORE = -100
ORIGINAL = (32768, 4096, 32, 8, 16, 32, 1024, 32)
SMALL = (6, 64, 2, 4, 2, 3, 3, 1)
ALGORITHM = 'cross-entropy-online-select/v1'
LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'
NAN = '0x7FC00000'
NEG_ZERO = '0x80000000'
STAGES = ('partial', 'loss', 'sum1', 'sum2', 'mean')
NAMES = ('x', 'target', 'pm', 'ps', 'px', 'loss', 'weight', 'l1', 'w1', 'l2', 'w2', 'out')
WORKSPACE = NAMES[2:11]
OUTPUT = 11
# Shared caller arguments: the twelve allocations, then the active partial row groups, the active
# loss row groups and the active reduction slot (0 or 1).
GROUPS_ARGUMENT, LOSS_GROUPS_ARGUMENT, ACTIVE_ARGUMENT = 12, 13, 14
BINDINGS = ([0, 1, 2, 3, 4, 12], [1, 2, 3, 4, 5, 6, 13], [5, 6, 7, 8, 14], [7, 8, 9, 10, 14], [9, 10, 11, 14])
STAGE_ALLOCATIONS = tuple(tuple(i for i in b if i < 12) for b in BINDINGS)
STAGE_WRITES = ((2, 3, 4), (5, 6), (7, 8), (9, 10), (11,))
ALIGNMENT = 16
GUARD = 16
PATTERNS = ([0], [0], [0x5a], [0x5b], [0x5c], [0x3c], [0x3d], [0x2c], [0x2d], [0x1c], [0x1d], [0xa5])


def dimensions(rows, classes, steps, lanes, group, loss_group, n1, n2):
    """columns, packets, fold rows of sum1, fold rows of sum2."""
    if min(rows, classes, steps, lanes, group, loss_group, n1, n2) < 1:
        raise ValueError('positive static capacities required')
    if (classes % steps or (classes // steps) % lanes or rows % group or rows % loss_group
            or rows % n1 or n1 % n2):
        raise ValueError('whole steps, lane packets, row groups and sum views required')
    if rows * classes >= 2 ** 31:
        raise ValueError('flat input capacity must stay below 2^31 elements')
    columns = classes // steps
    return columns, columns // lanes, rows // n1, n1 // n2


def groups(*shape):
    """Partial and loss row groups at full activity."""
    return shape[0] // shape[4], shape[0] // shape[5]


def partial_source(*shape):
    """Each output row is a group of ``group`` input rows; its ``group * packets`` outputs are the
    row-major packets of those rows. Packet ``q = r * packets + j`` of group ``h`` starts at flat
    element ``(h * group + r) * classes + j * lanes = h * group * classes + q * lanes + r * (classes - columns)``."""
    rows, classes, steps, lanes, group = shape[:5]
    columns, packets, _, _ = dimensions(*shape)
    inputs, outputs = rows * classes, rows * packets
    lines = [
        f'    gpu.func @cross_entropy_partial(%x: memref<{inputs}xf32>, %target: memref<{rows}xi64>, '
        f'%pm: memref<{outputs}xf32>, %ps: memref<{outputs}xf32>, %px: memref<{outputs}xf32>, %groups: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %steps = arith.constant {steps} : index',
        f'      %columns = arith.constant {columns} : index',
        f'      %packets = arith.constant {packets} : index',
        f'      %lanes = arith.constant {lanes} : index']
    lines += [f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes)]
    lines += [
        f'      %row_pitch = arith.constant {classes} : index',
        f'      %group_rows = arith.constant {group} : index',
        f'      %group_pitch = arith.constant {group * classes} : index',
        f'      %group_packets = arith.constant {group * packets} : index',
        f'      %row_skip = arith.constant {classes - columns} : index',
        f'      %negative_infinity = arith.constant {NEG_INF} : f32',
        '      %positive_zero = arith.constant 0.0 : f32',
        f'      %negative_zero = arith.constant {NEG_ZERO} : f32',
        '      %unit = arith.constant 1.0 : f32',
        '      scf.for %group = %zero to %groups step %one {',
        '        %group_base = arith.muli %group, %group_pitch : index',
        '        %out_base = arith.muli %group, %group_packets : index',
        '        %first_row = arith.muli %group, %group_rows : index',
        '        scf.for %column = %zero to %group_packets step %one {',
        '          %local = arith.divui %column, %packets : index',
        '          %row = arith.addi %first_row, %local : index',
        f'          %label = memref.load %target[%row] : memref<{rows}xi64>',
        '          %label_index = arith.index_castui %label : i64 to index',
        '          %row_base = arith.muli %row, %row_pitch : index',
        '          %label_flat = arith.addi %row_base, %label_index : index',
        '          %lane_offset = arith.muli %column, %lanes : index',
        '          %row_offset = arith.muli %local, %row_skip : index',
        '          %first = arith.addi %lane_offset, %row_offset : index',
        '          %packet_base = arith.addi %group_base, %first : index',
        '          %m, %s, %g = scf.for %step = %zero to %steps step %one '
        'iter_args(%a = %negative_infinity, %b = %positive_zero, %c = %negative_zero) -> (f32, f32, f32) {',
        '            %offset = arith.muli %step, %columns : index',
        '            %index0 = arith.addi %packet_base, %offset : index']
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
    previous = '%c'
    for k in range(lanes):
        out = '%c_next' if k == lanes - 1 else f'%g{k}'
        lines += [f'            %hit{k} = arith.cmpi eq, %index{k}, %label_flat : index',
                  f'            {out} = arith.select %hit{k}, %v{k}, {previous} : f32']
        previous = out
    lines += [
        '            scf.yield %a_next, %b_next, %c_next : f32, f32, f32',
        '          }',
        '          %out_index = arith.addi %out_base, %column : index',
        f'          memref.store %m, %pm[%out_index] : memref<{outputs}xf32>',
        f'          memref.store %s, %ps[%out_index] : memref<{outputs}xf32>',
        f'          memref.store %g, %px[%out_index] : memref<{outputs}xf32>',
        '        }',
        '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def loss_source(*shape):
    """Each output row is a group of ``loss_group`` rows, one output per row."""
    rows, classes, steps, lanes, _, loss_group = shape[:6]
    columns, packets, _, _ = dimensions(*shape)
    partials = rows * packets
    steps_max = '\n'.join('  ' + line for line in max_step('%m_next', '%m', '%partial_max', ''))
    return (HEADER + f'''    gpu.func @cross_entropy_loss(%target: memref<{rows}xi64>, %pm: memref<{partials}xf32>, %ps: memref<{partials}xf32>, %px: memref<{partials}xf32>, %loss: memref<{rows}xf32>, %weight: memref<{rows}xf32>, %groups: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %packets = arith.constant {packets} : index
      %group_rows = arith.constant {loss_group} : index
      %classes = arith.constant {classes} : i64
      %ignore = arith.constant {IGNORE} : i64
      %negative_infinity = arith.constant {NEG_INF} : f32
      %positive_zero = arith.constant 0.0 : f32
      %unit = arith.constant 1.0 : f32
      %negative_zero = arith.constant {NEG_ZERO} : f32
      %nan = arith.constant {NAN} : f32
      scf.for %group = %zero to %groups step %one {{
        %first_row = arith.muli %group, %group_rows : index
        scf.for %column = %zero to %group_rows step %one {{
          %row = arith.addi %first_row, %column : index
          %base = arith.muli %row, %packets : index
          %label = memref.load %target[%row] : memref<{rows}xi64>
          %maximum, %total, %selected = scf.for %packet = %zero to %packets step %one iter_args(%m = %negative_infinity, %s = %positive_zero, %g = %negative_zero) -> (f32, f32, f32) {{
            %index = arith.addi %base, %packet : index
            %partial_max = memref.load %pm[%index] : memref<{partials}xf32>
            %partial_sum = memref.load %ps[%index] : memref<{partials}xf32>
            %partial_label = memref.load %px[%index] : memref<{partials}xf32>
{steps_max}
            %same = arith.cmpf ole, %m_next, %m : f32
            %rescale_argument = arith.subf %m, %m_next : f32
            %rescale_exp = math.exp %rescale_argument {EXP} : f32
            %rescale = arith.select %same, %unit, %rescale_exp : f32
            %r = arith.mulf %s, %rescale : f32
            %lowest = arith.cmpf ole, %partial_max, %negative_infinity : f32
            %difference = arith.subf %partial_max, %m_next : f32
            %scale = math.exp %difference {EXP} : f32
            %scaled = arith.mulf %partial_sum, %scale : f32
            %term = arith.select %lowest, %positive_zero, %scaled : f32
            %s_next = arith.addf %r, %term : f32
            %g_next = arith.addf %g, %partial_label : f32
            scf.yield %m_next, %s_next, %g_next : f32, f32, f32
          }}
          %logarithm = math.log %total {LOG} : f32
          %gap = arith.subf %maximum, %selected : f32
          %value = arith.addf %gap, %logarithm : f32
          %inside = arith.cmpi ult, %label, %classes : i64
          %ignored = arith.cmpi eq, %label, %ignore : i64
          %dropped = arith.select %ignored, %positive_zero, %nan : f32
          %row_loss = arith.select %inside, %value, %dropped : f32
          %row_weight = arith.select %ignored, %positive_zero, %unit : f32
          %out_index = arith.addi %first_row, %column : index
          memref.store %row_loss, %loss[%out_index] : memref<{rows}xf32>
          memref.store %row_weight, %weight[%out_index] : memref<{rows}xf32>
        }}
      }}
''' + FOOTER).encode()


def _pair_fold(name, inputs, fold_rows, columns, epilogue=None):
    """Two increasing-row folds from +0 over the ``[fold_rows, columns]`` view of two inputs.

    ``epilogue`` (mean stage) divides the first total by the second and stores one value."""
    values = fold_rows * columns
    if epilogue:
        arguments = (f'%a_in: memref<{values}xf32>, %b_in: memref<{values}xf32>, %out: memref<1xf32>')
        stores = '''          %mean = arith.divf %a_total, %b_total : f32
          memref.store %mean, %out[%out_index] : memref<1xf32>'''
    else:
        arguments = (f'%a_in: memref<{values}xf32>, %b_in: memref<{values}xf32>, '
                     f'%a_out: memref<{columns}xf32>, %b_out: memref<{columns}xf32>')
        stores = f'''          memref.store %a_total, %a_out[%out_index] : memref<{columns}xf32>
          memref.store %b_total, %b_out[%out_index] : memref<{columns}xf32>'''
    return (HEADER + f'''    gpu.func @cross_entropy_{name}({arguments}, %active: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %fold_rows = arith.constant {fold_rows} : index
      %columns = arith.constant {columns} : index
      %initial = arith.constant 0.0 : f32
      scf.for %slot = %zero to %active step %one {{
        %out_base = arith.muli %slot, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %a_total, %b_total = scf.for %fold = %zero to %fold_rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {{
            %offset = arith.muli %fold, %columns : index
            %index = arith.addi %offset, %column : index
            %a_value = memref.load %a_in[%index] : memref<{values}xf32>
            %b_value = memref.load %b_in[%index] : memref<{values}xf32>
            %a_next = arith.addf %a, %a_value : f32
            %b_next = arith.addf %b, %b_value : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %column : index
{stores}
        }}
      }}
''' + FOOTER).encode()


def sum1_source(*shape):
    _, _, k1, _ = dimensions(*shape)
    return _pair_fold('sum1', shape[0], k1, shape[6])


def sum2_source(*shape):
    _, _, _, k2 = dimensions(*shape)
    return _pair_fold('sum2', shape[6], k2, shape[7])


def mean_source(*shape):
    return _pair_fold('mean', shape[7], shape[7], 1, epilogue=True)


def sources(*shape):
    return (partial_source(*shape), loss_source(*shape), sum1_source(*shape), sum2_source(*shape),
            mean_source(*shape))


def allocation_sizes(*shape):
    """x, target, pm, ps, px, loss, weight, l1, w1, l2, w2, out in bytes."""
    rows, classes = shape[:2]
    _, packets, _, _ = dimensions(*shape)
    n1, n2 = shape[6:8]
    return [rows * classes * 4, rows * 8, rows * packets * 4, rows * packets * 4, rows * packets * 4,
            rows * 4, rows * 4, n1 * 4, n1 * 4, n2 * 4, n2 * 4, 4]


def contracts(*shape):
    rows = shape[0]
    sizes = allocation_sizes(*shape)
    result = []
    for stage, (allocations, writes) in enumerate(zip(STAGE_ALLOCATIONS, STAGE_WRITES)):
        buffers = []
        for position, allocation in enumerate(allocations):
            readable = allocation not in writes
            alignment = ALIGNMENT if stage == 0 and allocation == 0 else 8 if allocation == 1 else 4
            buffers.append({'argument': position, 'alignment': alignment, 'readable': readable,
                            'writable': not readable,
                            'initialized': [{'start': ['view_offset', position],
                                             'length': ['constant', sizes[allocation]]}] if readable else []})
        separations = [[i, j] for i in range(len(allocations)) for j in range(i + 1, len(allocations))
                       if allocations[i] in writes or allocations[j] in writes]
        upper = groups(*shape)[stage] if stage < 2 else 1
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


def shared_caller(*shape, active=0, loss_active=None, reduce=None):
    """Compact caller: twelve allocations, active partial and loss row groups and the reduction slot."""
    sizes = allocation_sizes(*shape)
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': PATTERNS[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    loss_active = active * shape[4] // shape[5] if loss_active is None else loss_active
    reduce = (1 if active else 0) if reduce is None else reduce
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + [{'integer': active}, {'integer': loss_active}, {'integer': reduce}],
            'allocations': allocations}


def stage_witness(caller, stage):
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


def bytes_caller(caller, words, labels, active, loss_active, reduce):
    """Dense small caller with explicit FP32 input words (uint32), int64 labels and activities."""
    dense = copy.deepcopy(caller)
    dense['arguments'][GROUPS_ARGUMENT]['integer'] = active
    dense['arguments'][LOSS_GROUPS_ARGUMENT]['integer'] = loss_active
    dense['arguments'][ACTIVE_ARGUMENT]['integer'] = reduce
    payloads = {0: struct.pack('<%dI' % len(words), *[int(w) for w in words]),
                1: struct.pack('<%dq' % len(labels), *[int(t) for t in labels])}
    for entry in dense['allocations']:
        segments = entry.pop('buffer')['segments']
        data = bytearray()
        for segment in segments:
            pattern = bytes(segment['buffer']['bytes'])
            data += (pattern * segment['size'])[:segment['size']]
        payload = payloads.get(entry['identity'])
        if payload is not None:
            data[:len(payload)] = payload
        entry['bytes'] = list(data)
    return dense


# ---------------------------------------------------------------------------
# Independent NumPy trace (one rounding per operation; the declared graphs evaluated with an exact FMA)

def _exp(values):
    import numpy as np
    return exp_words(np.asarray(values, dtype=np.float32).view(np.uint32)).view(np.float32)


def _log(values):
    """fp32-log-approx/v1 on float32 arrays, through the #358 host trace."""
    import numpy as np
    from bench.common.fp32_fixtures.fp32_log_fixtures import log_trace
    raw = np.asarray(values, dtype=np.float32).view(np.uint32).reshape(-1)
    return np.array([log_trace(int(w)) for w in raw], dtype=np.uint32).view(np.float32)


def partial_oracle(x, labels, shape):
    """pm, ps, px for the given rows (x: [rows, classes] float32, labels: int64)."""
    import numpy as np
    _, classes, steps, lanes = shape[:4]
    columns, packets, _, _ = dimensions(*shape)
    rows = x.shape[0]
    f = np.float32
    blocks = x.reshape(rows, steps, packets, lanes)
    label = np.asarray(labels, dtype=np.int64).view(np.uint64)
    column_index = (np.arange(steps)[:, None, None] * columns + np.arange(packets)[None, :, None] * lanes
                    + np.arange(lanes)[None, None, :]).astype(np.uint64)
    with np.errstate(all='ignore'):
        m = np.full((rows, packets), -np.inf, dtype=np.float32)
        s = np.zeros((rows, packets), dtype=np.float32)
        g = np.full((rows, packets), -0.0, dtype=np.float32)
        for step in range(steps):
            v = blocks[:, step]
            nm = m
            for lane in range(lanes):
                nm = _max(nm, v[:, :, lane])
            rescale = np.where(nm <= m, f(1), _exp((m - nm).astype(np.float32))).astype(np.float32)
            r = (s * rescale).astype(np.float32)
            for lane in range(lanes):
                t = np.where(v[:, :, lane] <= f(-np.inf), f(0), _exp((v[:, :, lane] - nm).astype(np.float32)))
                r = (r + t.astype(np.float32)).astype(np.float32)
                hit = column_index[step, :, lane][None, :] == label[:, None]
                g = np.where(hit, v[:, :, lane], g).astype(np.float32)
            m, s = nm, r
    return m, s, g


def loss_oracle(pm, ps, px, labels, shape):
    import numpy as np
    _, classes, steps, lanes = shape[:4]
    columns, packets, _, _ = dimensions(*shape)
    f = np.float32
    rows = pm.shape[0]
    labels = np.asarray(labels, dtype=np.int64)
    with np.errstate(all='ignore'):
        m = np.full(rows, -np.inf, dtype=np.float32)
        s = np.zeros(rows, dtype=np.float32)
        g = np.full(rows, -0.0, dtype=np.float32)
        for j in range(packets):
            nm = _max(m, pm[:, j])
            rescale = np.where(nm <= m, f(1), _exp((m - nm).astype(np.float32))).astype(np.float32)
            r = (s * rescale).astype(np.float32)
            term = np.where(pm[:, j] <= f(-np.inf), f(0),
                            (ps[:, j] * _exp((pm[:, j] - nm).astype(np.float32))).astype(np.float32))
            s = (r + term).astype(np.float32)
            g = (g + px[:, j]).astype(np.float32)
            m = nm
        value = ((m - g).astype(np.float32) + _log(s)).astype(np.float32)
        inside = labels.view(np.uint64) < np.uint64(classes)
        ignored = labels == IGNORE
        loss = np.where(inside, value, np.where(ignored, f(0), f(np.nan))).astype(np.float32)
        weight = np.where(ignored, f(0), f(1)).astype(np.float32)
    return loss, weight


def pair_fold(a, b, fold_rows, columns):
    import numpy as np
    with np.errstate(all='ignore'):
        sa = np.zeros(columns, dtype=np.float32)
        sb = np.zeros(columns, dtype=np.float32)
        va, vb = a.reshape(fold_rows, columns), b.reshape(fold_rows, columns)
        for i in range(fold_rows):
            sa = (sa + va[i]).astype(np.float32)
            sb = (sb + vb[i]).astype(np.float32)
    return sa, sb


def tail_oracle(loss, weight, shape):
    import numpy as np
    _, _, k1, k2 = dimensions(*shape)
    n1, n2 = shape[6:8]
    l1, w1 = pair_fold(loss, weight, k1, n1)
    l2, w2 = pair_fold(l1, w1, k2, n2)
    total_l, total_w = pair_fold(l2, w2, n2, 1)
    with np.errstate(all='ignore'):
        out = (total_l / total_w).astype(np.float32)
    return l1, w1, l2, w2, out


def oracle(words, labels, shape, active=None):
    """Independent NumPy evaluation of every buffer for the active rows.

    Returns pm, ps, px (active rows), loss, weight (active rows) and, when every row is
    active, l1, w1, l2, w2 and out (``None`` otherwise, since the sums read inactive rows)."""
    import numpy as np
    rows, classes = shape[:2]
    active = rows if active is None else active
    x = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(rows, classes)[:active]
    labels = np.asarray(labels, dtype=np.int64)[:active]
    pm, ps, px = partial_oracle(x, labels, shape)
    loss, weight = loss_oracle(pm, ps, px, labels, shape)
    return pm, ps, px, loss, weight


# ---------------------------------------------------------------------------
# Source-bound numerical policy (README, "Numerical policy")

UNIT = 2.0 ** -24
EXP_RELATIVE = 2.0 ** -20
LOG_RELATIVE = 2.0 ** -21


def bound(shape):
    """Uniform bound ``|Y - y| <= absolute + relative * y`` on the scalar for finite inputs.

    ``y`` is the exact mean cross-entropy of the rows with admitted labels ``0 <= t < classes``
    (ignored rows excluded from numerator and denominator). See the README derivation."""
    rows, classes, steps, lanes = shape[:4]
    _, packets, k1, k2 = dimensions(*shape)
    n2 = shape[7]
    k = (1 + (steps - 1)) + (1 + (packets - 1))
    a = (steps - 1) + lanes * steps + 1 + (packets - 1) + packets
    gamma = (1 + EXP_RELATIVE) ** k * (1 + UNIT) ** a - 1
    subtraction = 1.00001 * UNIT * math.log(classes)
    underflow = 3 * classes * 2.0 ** -125
    denominator = (1 + gamma) * (1 + subtraction) - 1 + underflow
    log_shift = -math.log(1 - denominator)
    log_absolute = log_shift + LOG_RELATIVE * (math.log(classes) + log_shift)
    row_absolute = 1.00001 * log_absolute * (1 + UNIT)
    row_relative = (1 + UNIT) ** 2 - 1
    path = k1 + k2 + n2
    mean_relative = (1 + UNIT) ** (path + 1) - 1
    absolute = row_absolute * (1 + mean_relative)
    relative = (1 + row_relative) * (1 + mean_relative) - 1
    return {'exponentials_per_path': k, 'roundings_per_path': a, 'gamma': gamma,
            'subtraction_term': subtraction, 'denominator_relative': denominator,
            'log_absolute': log_absolute, 'row_absolute': row_absolute, 'row_relative': row_relative,
            'mean_path_additions': path, 'absolute': absolute, 'relative': relative}
