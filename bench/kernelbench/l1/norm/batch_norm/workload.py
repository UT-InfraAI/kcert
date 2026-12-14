"""KernelBench L1 #33 BatchNorm2d (training mode) as an exact KDSL source pipeline.

The pinned operator is ``nn.BatchNorm2d(64)`` in its default training mode on
FP32 ``[64, 64, 512, 512]``: per channel ``c``, the biased mean and variance
over the ``D = N * H * W = 2^24`` elements of the 64 ``(n, c)`` planes, then
``y = (x - mean) / sqrt(var + eps)`` with ``eps = 1e-5`` (the affine weight is
one and the bias zero). Training mode also updates ``running_mean`` and
``running_var`` (momentum 0.1, unbiased variance); the pipeline computes both
updated statistics as separate caller-visible outputs.

The source algorithm is the one-pass shifted-data (assumed-mean) method of the
InstanceNorm study (#288), with a row-pairwise stage 1. The shift of channel
``c`` is the first element of its first plane, ``k_c = x[0, c, 0, 0]``, and
``d = x - k_c``:

1. ``moments``: each plane is viewed as a row-major ``[rows, columns]`` block
   and split into packets of ``lanes`` adjacent columns. The ``N * packets``
   packets of channel ``c`` are numbered ``j = n * packets + column``. For every
   packet the stage folds over increasing rows into two zero-initialized FP32
   carries; each row adds the pairwise sum of its ``lanes`` values of ``d``
   (``((d0 + d1) + (d2 + d3)) + ...``) and the same pairwise sum of ``d * d``.
2. ``combine<i>``: the ``P_{i-1}`` partials of each channel are viewed as a
   row-major ``[f_i, P_{i-1} / f_i]`` block; one two-carry fold per column over
   increasing rows. There is one such stage per fanout ``f_i``.
3. ``stats``: one two-carry increasing fold of the last ``P_k`` values of each
   channel, then ``m1 = t1 / D``, ``var = max(t2 / D - m1 * m1, +0)``,
   ``mean = k_c + m1``, ``denom = sqrt(var + eps)`` and the running-statistics
   update ``running_mean' = running_mean * 0.9 + mean * 0.1``,
   ``running_var' = running_var * 0.9 + ((var * D) / (D - 1)) * 0.1``.
4. ``normalize``: ``y[i] = (x[i] - mean[c]) / denom[c]`` with
   ``c = (i / (H * W)) % C``, for every active element ``i``.

Every addition, subtraction, multiplication, division and the square root is
one nearest-even FP32 operation fixed by the source; there is no reassociation
and no fast-math flag.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE / 'upstream'
UPSTREAM_FILE = '33_BatchNorm.py'
SHAPE = (64, 64, 512, 512)
BATCH, CHANNELS = 64, 64
PLANE = 512 * 512
EPS = 1e-5
MOMENTUM = 0.1
# A tree is (batch, channels, rows, columns, lanes, f_1, ..., f_k): each plane is [rows, columns];
# the N * columns / lanes packets of a channel are reduced by k combine stages of fanouts f_i and a
# final stats fold of the remaining width.
ORIGINAL = (BATCH, CHANNELS, 128, 2048, 8, 16, 16)
SMALL = (2, 3, 2, 16, 4, 2, 2)
ALIGNMENT = 16
GUARD = 16
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def split(shape):
    batch, channels, rows, columns, lanes = shape[:5]
    return batch, channels, rows, columns, lanes, tuple(shape[5:])


def dimensions(*shape):
    """(plane, packets per plane, partial widths P_0..P_k)."""
    batch, channels, rows, columns, lanes, fanouts = split(shape)
    if min(batch, channels, rows, columns, lanes, *fanouts) < 1 or columns % lanes or lanes & (lanes - 1):
        raise ValueError('positive static capacities, whole lane packets and a power-of-two lane count required')
    plane = rows * columns
    packets = columns // lanes
    widths = [batch * packets]
    for fanout in fanouts:
        if widths[-1] % fanout:
            raise ValueError('every fanout must divide the partial width')
        widths.append(widths[-1] // fanout)
    if batch * channels * plane >= 2 ** 31:
        raise ValueError('flat input capacity must stay below 2^31 elements')
    return plane, packets, tuple(widths)


def stages(*shape):
    fanouts = split(shape)[5]
    return ('moments',) + tuple(f'combine{i + 1}' for i in range(len(fanouts))) + ('stats', 'normalize')


def f32(value):
    """Exact MLIR spelling of the FP32 value nearest to ``value``."""
    bits = struct.unpack('<I', struct.pack('<f', value))[0]
    return f'0x{bits:08X}'


def _pairwise(lines, prefix, terms):
    """Emit the pairwise sum of ``terms`` (a power-of-two count) in source order; return its name."""
    depth = 0
    while len(terms) > 1:
        names = []
        for i in range(len(terms) // 2):
            name = f'%{prefix}{depth}_{i}'
            lines.append(f'            {name} = arith.addf {terms[2 * i]}, {terms[2 * i + 1]} : f32')
            names.append(name)
        terms, depth = names, depth + 1
    return terms[0]


def moments_source(*shape):
    batch, channels, rows, columns, lanes, _ = split(shape)
    plane, packets, widths = dimensions(*shape)
    inputs, outputs = batch * channels * plane, channels * widths[0]
    lines = [
        f'    gpu.func @batch_moments(%x: memref<{inputs}xf32>, %s1: memref<{outputs}xf32>, '
        f'%s2: memref<{outputs}xf32>, %channels: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %rows = arith.constant {rows} : index',
        f'      %columns = arith.constant {columns} : index',
        f'      %packets = arith.constant {packets} : index',
        f'      %owners = arith.constant {widths[0]} : index',
        f'      %channel_count = arith.constant {channels} : index',
        f'      %lanes = arith.constant {lanes} : index']
    lines += [f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes)]
    lines += [
        f'      %plane_pitch = arith.constant {plane} : index',
        '      %initial = arith.constant 0.0 : f32',
        '      scf.for %channel = %zero to %channels step %one {',
        '        %out_base = arith.muli %channel, %owners : index',
        '        %shift_index = arith.muli %channel, %plane_pitch : index',
        '        scf.for %packet = %zero to %owners step %one {',
        '          %sample = arith.divui %packet, %packets : index',
        '          %column = arith.remui %packet, %packets : index',
        '          %scaled = arith.muli %sample, %channel_count : index',
        '          %plane = arith.addi %scaled, %channel : index',
        '          %base = arith.muli %plane, %plane_pitch : index',
        '          %first = arith.muli %column, %lanes : index',
        f'          %shift = memref.load %x[%shift_index] : memref<{inputs}xf32>',
        '          %t1, %t2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) '
        '-> (f32, f32) {',
        '            %offset = arith.muli %row, %columns : index',
        '            %row_base = arith.addi %base, %offset : index',
        '            %index0 = arith.addi %row_base, %first : index']
    lines += [f'            %index{k} = arith.addi %index0, %lane{k} : index' for k in range(1, lanes)]
    for k in range(lanes):
        lines += [f'            %v{k} = memref.load %x[%index{k}] : memref<{inputs}xf32>',
                  f'            %d{k} = arith.subf %v{k}, %shift : f32',
                  f'            %q{k} = arith.mulf %d{k}, %d{k} : f32']
    first = _pairwise(lines, 'r', [f'%d{k}' for k in range(lanes)])
    second = _pairwise(lines, 'w', [f'%q{k}' for k in range(lanes)])
    lines += [
        f'            %a_next = arith.addf %a, {first} : f32',
        f'            %b_next = arith.addf %b, {second} : f32',
        '            scf.yield %a_next, %b_next : f32, f32',
        '          }',
        '          %out_index = arith.addi %out_base, %packet : index',
        f'          memref.store %t1, %s1[%out_index] : memref<{outputs}xf32>',
        f'          memref.store %t2, %s2[%out_index] : memref<{outputs}xf32>',
        '        }',
        '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def combine_source(level, *shape):
    """Combine stage ``level`` (1-based): fold [f_level, P_level] blocks by increasing row."""
    channels = split(shape)[1]
    fanout = split(shape)[5][level - 1]
    _, _, widths = dimensions(*shape)
    inputs, outputs = channels * widths[level - 1], channels * widths[level]
    return (HEADER + f'''    gpu.func @batch_combine{level}(%s1: memref<{inputs}xf32>, %s2: memref<{inputs}xf32>, %t1: memref<{outputs}xf32>, %t2: memref<{outputs}xf32>, %channels: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {fanout} : index
      %columns = arith.constant {widths[level]} : index
      %channel_pitch = arith.constant {widths[level - 1]} : index
      %initial = arith.constant 0.0 : f32
      scf.for %channel = %zero to %channels step %one {{
        %base = arith.muli %channel, %channel_pitch : index
        %out_base = arith.muli %channel, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %u1, %u2 = scf.for %row = %zero to %rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {{
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %column : index
            %p1 = memref.load %s1[%index] : memref<{inputs}xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %s2[%index] : memref<{inputs}xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %column : index
          memref.store %u1, %t1[%out_index] : memref<{outputs}xf32>
          memref.store %u2, %t2[%out_index] : memref<{outputs}xf32>
        }}
      }}
''' + FOOTER).encode()


def stats_source(*shape):
    batch, channels, rows, columns, lanes, _ = split(shape)
    plane, _, widths = dimensions(*shape)
    inputs, partials, width = batch * channels * plane, channels * widths[-1], widths[-1]
    count = batch * plane
    keep = 1.0 - MOMENTUM
    return (HEADER + f'''    gpu.func @batch_stats(%x: memref<{inputs}xf32>, %t1: memref<{partials}xf32>, %t2: memref<{partials}xf32>, %running_mean: memref<{channels}xf32>, %running_var: memref<{channels}xf32>, %mean: memref<{channels}xf32>, %denom: memref<{channels}xf32>, %new_mean: memref<{channels}xf32>, %new_var: memref<{channels}xf32>, %channels: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {width} : index
      %plane_pitch = arith.constant {plane} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(count)!r} : f32
      %degrees = arith.constant {float(count - 1)!r} : f32
      %epsilon = arith.constant {f32(EPS)} : f32
      %momentum = arith.constant {f32(MOMENTUM)} : f32
      %keep = arith.constant {f32(keep)} : f32
      scf.for %channel = %zero to %channels step %one {{
        %base = arith.muli %channel, %columns : index
        %first = arith.muli %channel, %plane_pitch : index
        scf.for %slot = %zero to %one step %one {{
          %shift = memref.load %x[%first] : memref<{inputs}xf32>
          %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {{
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %p1 = memref.load %t1[%index] : memref<{partials}xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %t2[%index] : memref<{partials}xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
          %m1 = arith.divf %u1, %count : f32
          %second = arith.divf %u2, %count : f32
          %square = arith.mulf %m1, %m1 : f32
          %raw = arith.subf %second, %square : f32
          %nonpositive = arith.cmpf ole, %raw, %initial : f32
          %variance = arith.select %nonpositive, %initial, %raw : f32
          %shifted = arith.addf %variance, %epsilon : f32
          %root = math.sqrt %shifted : f32
          %average = arith.addf %shift, %m1 : f32
          %out_index = arith.addi %channel, %slot : index
          %old_mean = memref.load %running_mean[%out_index] : memref<{channels}xf32>
          %old_var = memref.load %running_var[%out_index] : memref<{channels}xf32>
          %kept_mean = arith.mulf %old_mean, %keep : f32
          %moved_mean = arith.mulf %average, %momentum : f32
          %updated_mean = arith.addf %kept_mean, %moved_mean : f32
          %total = arith.mulf %variance, %count : f32
          %unbiased = arith.divf %total, %degrees : f32
          %kept_var = arith.mulf %old_var, %keep : f32
          %moved_var = arith.mulf %unbiased, %momentum : f32
          %updated_var = arith.addf %kept_var, %moved_var : f32
          memref.store %average, %mean[%out_index] : memref<{channels}xf32>
          memref.store %root, %denom[%out_index] : memref<{channels}xf32>
          memref.store %updated_mean, %new_mean[%out_index] : memref<{channels}xf32>
          memref.store %updated_var, %new_var[%out_index] : memref<{channels}xf32>
        }}
      }}
''' + FOOTER).encode()


def normalize_source(*shape):
    """``%count`` is the active element count; the operator passes ``N * C * H * W``."""
    batch, channels = split(shape)[:2]
    plane = dimensions(*shape)[0]
    inputs = batch * channels * plane
    return (HEADER + f'''    gpu.func @batch_normalize(%x: memref<{inputs}xf32>, %mean: memref<{channels}xf32>, %denom: memref<{channels}xf32>, %y: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane_pitch = arith.constant {plane} : index
      %channel_count = arith.constant {channels} : index
      scf.for %index = %zero to %count step %one {{
        %plane = arith.divui %index, %plane_pitch : index
        %channel = arith.remui %plane, %channel_count : index
        %center = memref.load %mean[%channel] : memref<{channels}xf32>
        %scale = memref.load %denom[%channel] : memref<{channels}xf32>
        %v = memref.load %x[%index] : memref<{inputs}xf32>
        %difference = arith.subf %v, %center : f32
        %normalized = arith.divf %difference, %scale : f32
        memref.store %normalized, %y[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def sources(*shape):
    levels = len(split(shape)[5])
    return ((moments_source(*shape),) + tuple(combine_source(level, *shape) for level in range(1, levels + 1))
            + (stats_source(*shape), normalize_source(*shape)))


def names(*shape):
    """Allocation names: x, s1, s2, the partials of every combine level, running statistics, outputs."""
    levels = len(split(shape)[5])
    partials = [f't{k}_{level}' for level in range(1, levels + 1) for k in (1, 2)]
    return (('x', 's1', 's2') + tuple(partials)
            + ('running_mean', 'running_var', 'mean', 'denom', 'new_running_mean', 'new_running_var', 'y'))


def allocation_sizes(*shape):
    batch, channels = split(shape)[:2]
    plane, _, widths = dimensions(*shape)
    sizes = [batch * channels * plane * 4] + [channels * width * 4 for width in widths for _ in (1, 2)]
    return sizes + [channels * 4] * 6 + [batch * channels * plane * 4]


def layout(*shape):
    """Allocation identities of every stage, the identities each stage writes, and the
    shared-caller scalar positions (active channels, active elements)."""
    levels = len(split(shape)[5])
    total = len(names(*shape))
    x, rm, rv, mean, denom, new_mean, new_var, y = 0, total - 7, total - 6, total - 5, total - 4, total - 3, total - 2, total - 1
    partial = lambda level: (1 + 2 * level, 2 + 2 * level)
    allocations = [(x, *partial(0))]
    writes = [partial(0)]
    for level in range(1, levels + 1):
        allocations.append((*partial(level - 1), *partial(level)))
        writes.append(partial(level))
    allocations.append((x, *partial(levels), rm, rv, mean, denom, new_mean, new_var))
    writes.append((mean, denom, new_mean, new_var))
    allocations.append((x, mean, denom, y))
    writes.append((y,))
    channels_argument, count_argument = total, total + 1
    bindings = [list(a) + [channels_argument] for a in allocations[:-1]] + [list(allocations[-1]) + [count_argument]]
    return tuple(map(tuple, allocations)), tuple(map(tuple, writes)), tuple(map(tuple, bindings))


def contracts(*shape):
    batch, channels = split(shape)[:2]
    plane = dimensions(*shape)[0]
    sizes = allocation_sizes(*shape)
    allocations_by_stage, writes_by_stage, _ = layout(*shape)
    last = len(allocations_by_stage) - 1
    result = []
    for stage, (allocations, writes) in enumerate(zip(allocations_by_stage, writes_by_stage)):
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
        upper = batch * channels * plane if stage == last else channels
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


def patterns(*shape):
    """Fixed byte patterns of the shared caller allocations (x first)."""
    count = len(names(*shape))
    return tuple([0x30 + identity] for identity in range(count))


def shared_caller(*shape, active=0):
    """Compact caller: every allocation, then active channels and active elements.

    Workspace is initialized with fixed patterns because the pipeline checker
    requires every region read by any stage to be initialized at setup."""
    sizes = allocation_sizes(*shape)
    fills = patterns(*shape)
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 0,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': fills[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + [{'integer': active}, {'integer': default_count(shape, active)}],
            'allocations': allocations}


def default_count(shape, active):
    """Active elements matching ``active`` channels: every element when all channels are active,
    otherwise the first ``active`` planes, which are the n = 0 planes of channels 0..active-1."""
    batch, channels = split(shape)[:2]
    plane = dimensions(*shape)[0]
    return active * plane * (batch if active == channels else 1)


def stage_witness(caller, stage, shape):
    """Project the shared caller onto one stage's arguments and allocations."""
    bindings = layout(*shape)[2]
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in bindings[stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


def bytes_caller(caller, values, running, active, count, shape):
    """Dense small caller with explicit FP32 input values and running statistics."""
    total = len(names(*shape))
    dense = copy.deepcopy(caller)
    dense['arguments'][total]['integer'] = active
    dense['arguments'][total + 1]['integer'] = count
    payloads = {0: struct.pack('<%df' % len(values), *values),
                total - 7: struct.pack('<%df' % len(running[0]), *running[0]),
                total - 6: struct.pack('<%df' % len(running[1]), *running[1])}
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


def oracle(values, running, shape, active=None):
    """Independent NumPy evaluation of the stated FP32 trace, one rounding per operation.

    Returns the moments partials, every combine level's partials, mean, denom, the two
    updated running statistics and the flat y; elements of inactive channels are zero."""
    import numpy as np
    batch, channels, rows, columns, lanes, fanouts = split(shape)
    plane, packets, widths = dimensions(*shape)
    active = channels if active is None else active
    f = np.float32
    x = np.asarray(values, dtype='<f4').reshape(batch, channels, rows, packets, lanes)[:, :active]
    with np.errstate(all='ignore'):
        shift = x[0, :, 0, 0, 0].copy()
        s1 = np.zeros((active, batch, packets), dtype='<f4')
        s2 = np.zeros((active, batch, packets), dtype='<f4')
        for row in range(rows):
            d = (x[:, :, row].transpose(1, 0, 2, 3) - shift[:, None, None, None]).astype('<f4')
            add = lambda u, v: (u + v).astype('<f4')
            s1 = (s1 + pairwise(d, add)).astype('<f4')
            s2 = (s2 + pairwise((d * d).astype('<f4'), add)).astype('<f4')
        levels = [(s1.reshape(active, widths[0]), s2.reshape(active, widths[0]))]
        for fanout, width in zip(fanouts, widths[1:]):
            blocks1 = levels[-1][0].reshape(active, fanout, width)
            blocks2 = levels[-1][1].reshape(active, fanout, width)
            t1 = np.zeros((active, width), dtype='<f4')
            t2 = np.zeros((active, width), dtype='<f4')
            for row in range(fanout):
                t1 = (t1 + blocks1[:, row]).astype('<f4')
                t2 = (t2 + blocks2[:, row]).astype('<f4')
            levels.append((t1, t2))
        u1 = np.zeros(active, dtype='<f4')
        u2 = np.zeros(active, dtype='<f4')
        for column in range(widths[-1]):
            u1 = (u1 + levels[-1][0][:, column]).astype('<f4')
            u2 = (u2 + levels[-1][1][:, column]).astype('<f4')
        count = f(batch * plane)
        m1 = (u1 / count).astype('<f4')
        second = (u2 / count).astype('<f4')
        raw = (second - (m1 * m1).astype('<f4')).astype('<f4')
        variance = np.where(raw <= f(0), f(0), raw).astype('<f4')
        denom = np.sqrt((variance + f(EPS)).astype('<f4')).astype('<f4')
        mean = (shift + m1).astype('<f4')
        keep, momentum = f(1.0 - MOMENTUM), f(MOMENTUM)
        old_mean = np.asarray(running[0], dtype='<f4')[:active]
        old_var = np.asarray(running[1], dtype='<f4')[:active]
        new_mean = ((old_mean * keep).astype('<f4') + (mean * momentum).astype('<f4')).astype('<f4')
        unbiased = ((variance * count).astype('<f4') / f(batch * plane - 1)).astype('<f4')
        new_var = ((old_var * keep).astype('<f4') + (unbiased * momentum).astype('<f4')).astype('<f4')
        full = np.asarray(values, dtype='<f4').reshape(batch, channels, plane)
        y = np.zeros((batch, channels, plane), dtype='<f4')
        y[:, :active] = (((full[:, :active] - mean[None, :, None]).astype('<f4'))
                         / denom[None, :, None]).astype('<f4')
    partials = [array for level in levels for array in level]
    return partials, mean, denom, new_mean, new_var, y.reshape(-1)


def pairwise(terms, add):
    """Pairwise sum over the last axis (the lanes of one row), in the order the stage-1 source uses."""
    level = [terms[..., k] for k in range(terms.shape[-1])]
    while len(level) > 1:
        level = [add(level[2 * i], level[2 * i + 1]) for i in range(len(level) // 2)]
    return level[0]


def path_additions(shape):
    """Rounded additions on every leaf-to-root path of the reduction tree: the pairwise row sum,
    the stage-1 carry over rows, every combine level and the final stats fold (each zero-initialized
    fold's first addition is exact)."""
    _, _, rows, _, lanes, fanouts = split(shape)
    _, _, widths = dimensions(*shape)
    return (lanes.bit_length() - 1) + (rows - 1) + sum(f - 1 for f in fanouts) + (widths[-1] - 1)


def gamma(count):
    unit = 2.0 ** -24
    return count * unit / (1 - count * unit)


def output_bound(shape, condition, mean_over_scale, magnitude):
    """First-order source-bound absolute error of one output against exact arithmetic.

    ``condition`` is kappa = (mu - k)^2 / (sigma^2 + eps), ``mean_over_scale`` is
    |mu| / sqrt(sigma^2 + eps) and ``magnitude`` is |y|. The derivation is the InstanceNorm one
    (#288) with D = N * H * W: gamma_{L+1} sqrt(1 + kappa) + u |mu| / S
    + |y| (1.5 gamma_{L+4} (1 + kappa) + 3.5 u)."""
    unit = 2.0 ** -24
    additions = path_additions(shape)
    return (gamma(additions + 1) * (1 + condition) ** 0.5 + unit * mean_over_scale
            + magnitude * (1.5 * gamma(additions + 4) * (1 + condition) + 3.5 * unit))


def problem_record():
    digest = lambda name: hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
    batch, channels, rows, columns, lanes, fanouts = split(ORIGINAL)
    plane, packets, widths = dimensions(*ORIGINAL)
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/33_BatchNorm',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM_FILE, 'source_sha256': digest(UPSTREAM_FILE),
            'license': 'MIT', 'license_sha256': digest('LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest('eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': list(SHAPE), 'output_shape': list(SHAPE),
            'operator': 'nn.BatchNorm2d(64) in training mode: batch statistics per channel over N*H*W = 2^24 '
                        'elements, biased variance, eps=1e-5, affine weight 1 and bias 0; running_mean and '
                        'running_var updated with momentum 0.1 and the unbiased variance',
            'inputs': 'x = torch.rand(64, 64, 512, 512)', 'input_bytes': BATCH * CHANNELS * PLANE * 4,
            'output_bytes': BATCH * CHANNELS * PLANE * 4},
        'observed_operator': {
            'outputs': ['y', 'new_running_mean', 'new_running_var'],
            'decision': 'the evaluator compares only y; the pipeline also computes both updated running statistics '
                        'as separate caller-visible outputs from the old ones (a functional update, not in place). '
                        'num_batches_tracked is not computed: with momentum 0.1 it affects no value.'},
        'numerical_contract': {
            'source': f'one-pass shifted-data moments with shift k_c = x[0, c, 0, 0]; each plane viewed as [{rows}, '
                      f'{columns}] with {packets} packets of {lanes} adjacent columns, {widths[0]} packets per channel '
                      f'numbered n * {packets} + column: zero-initialized two-carry folds over {rows} increasing rows, '
                      f'each row adding the pairwise sum of its {lanes} values of d = x - k_c and of d*d; '
                      f'combine stages fold [f, P/f] blocks by increasing row with '
                      f'fanouts {list(fanouts)}; one increasing fold of {widths[-1]} values; m1 = t1/D, '
                      'var = max(t2/D - m1*m1, +0), mean = k_c + m1, denom = sqrt(var + eps); '
                      'y = (x - mean) / denom with one correctly rounded FP32 division; '
                      'running_mean\' = running_mean*0.9 + mean*0.1, running_var\' = running_var*0.9 + '
                      '((var*D)/(D-1))*0.1',
            'algorithm': 'shifted-data (assumed-mean) moments, not Welford and not the mean-then-centered two-pass; '
                         'see README for the source-bound error and its checked per-channel premise',
            'path_additions': path_additions(ORIGINAL),
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'PyTorch does not specify its CUDA reduction order. KDSL proves each stage exact against its '
                        'own source; agreement with the actual pinned Model is a separate finite measurement.'},
        'formal_scope': {'small_tree': list(SMALL), 'original_tree': list(ORIGINAL),
            'pipeline': 'kcert.Session over %d exact sessions' % len(stages(*ORIGINAL)),
            'stage_generator': 'workload.sources', 'kernel_specific_production_proofs': False}}


def save_fixture(directory=PACKAGE / 'stages', shape=SMALL):
    directory = Path(directory)
    caller = shared_caller(*shape)
    for stage, (name, source, contract) in enumerate(zip(stages(*shape), sources(*shape), contracts(*shape))):
        target = directory / name
        target.mkdir(parents=True, exist_ok=True)
        (target / 'source.mlir').write_bytes(source)
        (target / 'contract.json').write_text(json.dumps(contract, indent=2) + '\n')
        (target / 'witness.json').write_text(json.dumps(stage_witness(caller, stage, shape), indent=2) + '\n')
    (directory / 'pipeline.witness.json').write_text(json.dumps(caller, indent=2) + '\n')


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(problem_record(), indent=2) + '\n')
