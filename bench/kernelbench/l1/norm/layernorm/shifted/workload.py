"""KernelBench L1 #40 LayerNorm as an exact five-stage KDSL source pipeline.

The pinned operator is ``nn.LayerNorm((64, 256, 256))`` (``eps=1e-5``, biased
variance, elementwise affine weight and bias of 4,194,304 entries each) on FP32
``[16, 64, 256, 256]``. Each of the 16 samples holds ``D = 2^22`` contiguous
elements and is normalized independently over all of them, then scaled and
shifted elementwise.

The source algorithm is the one-pass shifted-data (assumed-mean) method of the
InstanceNorm (#288) and GroupNorm (#305) studies. The shift of sample ``s`` is its
first element ``k_s = x[s, 0]``. With ``d = x - k_s``:

1. ``moments``: each sample is viewed as a row-major ``[rows, columns]`` block and
   split into packets of ``lanes`` adjacent columns. For every packet the stage
   folds ``d`` and ``d * d`` over increasing rows and, within a row, increasing
   lanes, into two zero-initialized FP32 carries.
2. ``combine``: the ``packets`` partials of each sample are viewed as a row-major
   ``[rows2, packets / rows2]`` block; one two-carry fold per column over
   increasing rows.
3. ``merge``: the ``width = packets / rows2`` values of each sample, viewed as
   ``[rows3, width / rows3]``; the same column fold.
4. ``stats``: one two-carry increasing fold of the ``width / rows3`` values of
   each sample, then ``m1 = t1 / D``, ``var = max(t2 / D - m1 * m1, +0)``,
   ``mean = k_s + m1`` and ``denom = sqrt(var + eps)``.
5. ``normalize``: ``y[i] = ((x[i] - mean[s]) / denom[s]) * w[j] + b[j]``
   with ``s = i / D`` and ``j = i mod D``, for every active element ``i``.

Every addition, subtraction, multiplication, division and the square root is one
nearest-even FP32 operation fixed by the source; there is no reassociation, no
contraction and no fast-math flag. Each difference is one strict FP32
``arith.subf`` (#293).
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE.parent / 'upstream'
UPSTREAM_FILE = '40_LayerNorm.py'
SHAPE = (16, 64, 256, 256)
SLICES = 16
SLICE = 64 * 256 * 256
EPS = 1e-5
# A tree is (batch, rows, columns, lanes, rows2, rows3): each of the batch samples is a
# row-major [rows, columns] block; the stage-1 packets number columns / lanes per sample
# and are folded in [rows2, packets / rows2] blocks, then [rows3, width / rows3] blocks.
ORIGINAL = (16, 32, 131072, 4, 16, 32)
SMALL = (2, 4, 16, 4, 2, 2)
STAGES = ('moments', 'combine', 'merge', 'stats', 'normalize')
ALIGNMENT = 16
GUARD = 16
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def dimensions(batch, rows, columns, lanes, rows2, rows3):
    """slices, slice (= affine length D), packets, width, width3."""
    if min(batch, rows, columns, lanes, rows2, rows3) < 1:
        raise ValueError('positive static capacities required')
    if columns % lanes or (columns // lanes) % rows2 or (columns // lanes // rows2) % rows3:
        raise ValueError('whole lane packets, combine rows and merge rows required')
    slices, slice_ = batch, rows * columns
    packets = columns // lanes
    width = packets // rows2
    if slices * slice_ >= 2 ** 31:
        raise ValueError('flat input capacity must stay below 2^31 elements')
    return slices, slice_, packets, width, width // rows3


def f32(value):
    """Exact MLIR spelling of the FP32 value nearest to ``value``."""
    bits = struct.unpack('<I', struct.pack('<f', value))[0]
    return f'0x{bits:08X}'


def moments_source(*shape):
    rows, columns, lanes = shape[1:4]
    slices, slice_, packets, _, _ = dimensions(*shape)
    inputs, outputs = slices * slice_, slices * packets
    lines = [
        f'    gpu.func @layer_moments(%x: memref<{inputs}xf32>, %s1: memref<{outputs}xf32>, '
        f'%s2: memref<{outputs}xf32>, %slices: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %rows = arith.constant {rows} : index',
        f'      %columns = arith.constant {columns} : index',
        f'      %packets = arith.constant {packets} : index',
        f'      %lanes = arith.constant {lanes} : index']
    lines += [f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes)]
    lines += [
        f'      %slice_pitch = arith.constant {slice_} : index',
        '      %initial = arith.constant 0.0 : f32',
        '      scf.for %slice = %zero to %slices step %one {',
        '        %base = arith.muli %slice, %slice_pitch : index',
        '        %out_base = arith.muli %slice, %packets : index',
        '        scf.for %column = %zero to %packets step %one {',
        '          %first = arith.muli %column, %lanes : index',
        f'          %shift = memref.load %x[%base] : memref<{inputs}xf32>',
        '          %t1, %t2 = scf.for %row = %zero to %rows step %one '
        'iter_args(%a = %initial, %b = %initial) -> (f32, f32) {',
        '            %offset = arith.muli %row, %columns : index',
        '            %row_base = arith.addi %base, %offset : index',
        '            %index0 = arith.addi %row_base, %first : index']
    lines += [f'            %index{k} = arith.addi %index0, %lane{k} : index' for k in range(1, lanes)]
    a, b = '%a', '%b'
    for k in range(lanes):
        last = k == lanes - 1
        na, nb = ('%a_next', '%b_next') if last else (f'%a{k}', f'%b{k}')
        lines += [
            f'            %v{k} = memref.load %x[%index{k}] : memref<{inputs}xf32>',
            f'            %d{k} = arith.subf %v{k}, %shift : f32',
            f'            {na} = arith.addf {a}, %d{k} : f32',
            f'            %q{k} = arith.mulf %d{k}, %d{k} : f32',
            f'            {nb} = arith.addf {b}, %q{k} : f32']
        a, b = na, nb
    lines += [
        '            scf.yield %a_next, %b_next : f32, f32',
        '          }',
        '          %out_index = arith.addi %out_base, %column : index',
        f'          memref.store %t1, %s1[%out_index] : memref<{outputs}xf32>',
        f'          memref.store %t2, %s2[%out_index] : memref<{outputs}xf32>',
        '        }',
        '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def fold_source(name, slices, pitch, rows):
    """Column folds of each sample's ``pitch`` partials viewed as ``[rows, pitch / rows]``."""
    columns = pitch // rows
    inputs, outputs = slices * pitch, slices * columns
    return (HEADER + f'''    gpu.func @layer_{name}(%s1: memref<{inputs}xf32>, %s2: memref<{inputs}xf32>, %t1: memref<{outputs}xf32>, %t2: memref<{outputs}xf32>, %slices: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {rows} : index
      %columns = arith.constant {columns} : index
      %slice_pitch = arith.constant {pitch} : index
      %initial = arith.constant 0.0 : f32
      scf.for %slice = %zero to %slices step %one {{
        %base = arith.muli %slice, %slice_pitch : index
        %out_base = arith.muli %slice, %columns : index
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


def combine_source(*shape):
    slices, _, packets, _, _ = dimensions(*shape)
    return fold_source('combine', slices, packets, shape[4])


def merge_source(*shape):
    slices, _, _, width, _ = dimensions(*shape)
    return fold_source('merge', slices, width, shape[5])


def stats_source(*shape):
    slices, slice_, _, _, width3 = dimensions(*shape)
    inputs, partials = slices * slice_, slices * width3
    return (HEADER + f'''    gpu.func @layer_stats(%x: memref<{inputs}xf32>, %t1: memref<{partials}xf32>, %t2: memref<{partials}xf32>, %mean: memref<{slices}xf32>, %denom: memref<{slices}xf32>, %slices: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {width3} : index
      %slice_pitch = arith.constant {slice_} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(slice_)!r} : f32
      %epsilon = arith.constant {f32(EPS)} : f32
      scf.for %slice = %zero to %slices step %one {{
        %base = arith.muli %slice, %columns : index
        %first = arith.muli %slice, %slice_pitch : index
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
          %out_index = arith.addi %slice, %slot : index
          memref.store %average, %mean[%out_index] : memref<{slices}xf32>
          memref.store %root, %denom[%out_index] : memref<{slices}xf32>
        }}
      }}
''' + FOOTER).encode()


def normalize_source(*shape):
    """``%count`` is the active element count; the operator passes ``slices * D``."""
    slices, slice_, _, _, _ = dimensions(*shape)
    inputs = slices * slice_
    return (HEADER + f'''    gpu.func @layer_normalize(%x: memref<{inputs}xf32>, %w: memref<{slice_}xf32>, %b: memref<{slice_}xf32>, %mean: memref<{slices}xf32>, %denom: memref<{slices}xf32>, %y: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %slice_pitch = arith.constant {slice_} : index
      scf.for %index = %zero to %count step %one {{
        %slice = arith.divui %index, %slice_pitch : index
        %element = arith.remui %index, %slice_pitch : index
        %center = memref.load %mean[%slice] : memref<{slices}xf32>
        %scale = memref.load %denom[%slice] : memref<{slices}xf32>
        %gain = memref.load %w[%element] : memref<{slice_}xf32>
        %offset = memref.load %b[%element] : memref<{slice_}xf32>
        %v = memref.load %x[%index] : memref<{inputs}xf32>
        %difference = arith.subf %v, %center : f32
        %normalized = arith.divf %difference, %scale : f32
        %scaled = arith.mulf %normalized, %gain : f32
        %shifted = arith.addf %scaled, %offset : f32
        memref.store %shifted, %y[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def sources(*shape):
    return (moments_source(*shape), combine_source(*shape), merge_source(*shape), stats_source(*shape),
            normalize_source(*shape))


NAMES = ('x', 'w', 'b', 's1', 's2', 't1', 't2', 'r1', 'r2', 'mean', 'denom', 'y')
WORKSPACE = NAMES[3:11]
OUTPUT = 11
SLICES_ARGUMENT, COUNT_ARGUMENT = 12, 13


def allocation_sizes(*shape):
    """x, w, b, s1, s2, t1, t2, r1, r2, mean, denom, y in bytes."""
    slices, slice_, packets, width, width3 = dimensions(*shape)
    return [slices * slice_ * 4, slice_ * 4, slice_ * 4, slices * packets * 4, slices * packets * 4,
            slices * width * 4, slices * width * 4, slices * width3 * 4, slices * width3 * 4,
            slices * 4, slices * 4, slices * slice_ * 4]


def workspace_words(*shape):
    """Words per sample of s1, s2, t1, t2, r1, r2, mean and denom."""
    _, _, packets, width, width3 = dimensions(*shape)
    return (packets, packets, width, width, width3, width3, 1, 1)


# Shared caller arguments: the twelve allocations, then active samples and active elements.
BINDINGS = ([0, 3, 4, 12], [3, 4, 5, 6, 12], [5, 6, 7, 8, 12], [0, 7, 8, 9, 10, 12], [0, 1, 2, 9, 10, 11, 13])
STAGE_ALLOCATIONS = tuple(tuple(i for i in b if i < 12) for b in BINDINGS)
STAGE_WRITES = ((3, 4), (5, 6), (7, 8), (9, 10), (11,))


def contracts(*shape):
    slices, slice_ = dimensions(*shape)[:2]
    sizes = allocation_sizes(*shape)
    result = []
    for stage, (allocations, writes) in enumerate(zip(STAGE_ALLOCATIONS, STAGE_WRITES)):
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
        upper = slices * slice_ if stage == 4 else slices
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


# x and the affine parameters are inputs; the default weight is 1 and the default bias 0.
PATTERNS = ([0], [0x00, 0x00, 0x80, 0x3f], [0], [0x5a], [0x5b], [0x3c], [0x3d], [0x2c], [0x2d], [0x6e], [0x6f],
            [0xa5])


def shared_caller(*shape, active=0):
    """Compact caller: twelve allocations, active samples and active elements.

    Workspace is initialized with fixed patterns because the pipeline checker
    requires every region read by any stage to be initialized at setup."""
    sizes = allocation_sizes(*shape)
    slice_ = dimensions(*shape)[1]
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 2,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': PATTERNS[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + [{'integer': active}, {'integer': active * slice_}],
            'allocations': allocations}


def stage_witness(caller, stage):
    """Project the shared caller onto one stage's arguments and allocations."""
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


def bytes_caller(caller, values, weight, bias, active, slice_, count=None):
    """Dense small caller with explicit FP32 input, weight and bias values."""
    dense = copy.deepcopy(caller)
    dense['arguments'][SLICES_ARGUMENT]['integer'] = active
    dense['arguments'][COUNT_ARGUMENT]['integer'] = active * slice_ if count is None else count
    payloads = {identity: struct.pack('<%df' % len(v), *v) for identity, v in ((0, values), (1, weight), (2, bias))}
    for entry in dense['allocations']:
        segments = entry.pop('buffer')['segments']
        data = bytearray()
        for segment in segments:
            pattern = bytes(segment['buffer']['bytes'])
            data += (pattern * segment['size'])[:segment['size']]
        if entry['identity'] in payloads:
            payload = payloads[entry['identity']]
            data[:len(payload)] = payload
        entry['bytes'] = list(data)
    return dense


def oracle(values, weight, bias, shape, active=None):
    """Independent NumPy evaluation of the stated FP32 trace, one rounding per operation.

    Returns s1, s2, t1, t2, r1, r2, mean, denom and y for the active samples."""
    import numpy as np
    batch, rows, columns, lanes, rows2, rows3 = shape
    slices, slice_, packets, width, width3 = dimensions(*shape)
    active = slices if active is None else active
    f = np.float32
    x = np.asarray(values, dtype='<f4').reshape(slices, rows, packets, lanes)[:active]
    w = np.asarray(weight, dtype='<f4')
    b = np.asarray(bias, dtype='<f4')
    with np.errstate(all='ignore'):
        shift = x[:, 0, 0, 0].copy()
        s1 = np.zeros((active, packets), dtype='<f4')
        s2 = np.zeros((active, packets), dtype='<f4')
        for row in range(rows):
            for lane in range(lanes):
                d = (x[:, row, :, lane] - shift[:, None]).astype('<f4')
                s1 = (s1 + d).astype('<f4')
                s2 = (s2 + (d * d).astype('<f4')).astype('<f4')

        def fold(p1, p2, rows_):
            blocks1 = p1.reshape(active, rows_, p1.shape[1] // rows_)
            blocks2 = p2.reshape(active, rows_, p2.shape[1] // rows_)
            q1 = np.zeros((active, blocks1.shape[2]), dtype='<f4')
            q2 = np.zeros((active, blocks1.shape[2]), dtype='<f4')
            for row in range(rows_):
                q1 = (q1 + blocks1[:, row]).astype('<f4')
                q2 = (q2 + blocks2[:, row]).astype('<f4')
            return q1, q2
        t1, t2 = fold(s1, s2, rows2)
        r1, r2 = fold(t1, t2, rows3)
        u1, u2 = fold(r1, r2, width3)
        u1, u2 = u1[:, 0], u2[:, 0]
        count = f(slice_)
        m1 = (u1 / count).astype('<f4')
        second = (u2 / count).astype('<f4')
        raw = (second - (m1 * m1).astype('<f4')).astype('<f4')
        variance = np.where(raw <= f(0), f(0), raw).astype('<f4')
        denom = np.sqrt((variance + f(EPS)).astype('<f4')).astype('<f4')
        mean = (shift + m1).astype('<f4')
        flat = x.reshape(active, slice_)
        normalized = ((flat - mean[:, None]).astype('<f4') / denom[:, None]).astype('<f4')
        y = ((normalized * w[None, :]).astype('<f4') + b[None, :]).astype('<f4')
    return s1, s2, t1, t2, r1, r2, mean, denom, y


def path_additions(shape):
    """Rounded additions on every leaf-to-root path of the reduction tree."""
    rows, lanes, rows2, rows3 = shape[1], shape[3], shape[4], shape[5]
    width3 = dimensions(*shape)[4]
    return (rows * lanes - 1) + (rows2 - 1) + (rows3 - 1) + (width3 - 1)


UNIT = 2.0 ** -24


def gamma(count):
    return count * UNIT / (1 - count * UNIT)


def normalized_bound(shape, condition, mean_over_scale, magnitude):
    """First-order source-bound absolute error of one normalized value ``(x - mean) / denom``.

    ``condition`` is kappa = (mu - k)^2 / (sigma^2 + eps), ``mean_over_scale`` is
    |mu| / sqrt(sigma^2 + eps) and ``magnitude`` is |y|. See the README derivation:
    gamma_{L+1} sqrt(1 + kappa) + u |mu| / S + |y| (1.5 gamma_{L+4} (1 + kappa) + 3.5 u)."""
    additions = path_additions(shape)
    return (gamma(additions + 1) * (1 + condition) ** 0.5 + UNIT * mean_over_scale
            + magnitude * (1.5 * gamma(additions + 4) * (1 + condition) + 3.5 * UNIT))


def output_bound(shape, condition, mean_over_scale, y, weight, bias):
    """First-order bound on the affine output ``fl(fl(n * w) + b)`` against ``w * y + b``:
    ``|w| E_n(|y|) + u |w| |y| + u |w y + b|``. Accepts floats or array-like tensors."""
    return (abs(weight) * normalized_bound(shape, condition, mean_over_scale, abs(y)) + UNIT * abs(weight * y)
            + UNIT * abs(weight * y + bias))


def problem_record():
    digest = lambda name: hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
    batch, rows, columns, lanes, rows2, rows3 = ORIGINAL
    _, _, packets, width, width3 = dimensions(*ORIGINAL)
    additions = path_additions(ORIGINAL)
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/40_LayerNorm',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM_FILE, 'source_sha256': digest(UPSTREAM_FILE),
            'license': 'MIT', 'license_sha256': digest('LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest('eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': list(SHAPE), 'output_shape': list(SHAPE),
            'operator': 'nn.LayerNorm((64, 256, 256)): eps=1e-5, biased variance over each sample of 4194304 '
                        'elements, then elementwise affine weight and bias of 4194304 entries',
            'model_state': 'weight = 1 and bias = 0, the nn.LayerNorm initialization; the operator reads the '
                           'actual parameter tensors',
            'inputs': 'x = torch.rand(16, 64, 256, 256)', 'input_bytes': SLICES * SLICE * 4,
            'output_bytes': SLICES * SLICE * 4},
        'numerical_contract': {
            'source': f'one-pass shifted-data moments with shift k_s = x[s, 0]; sample viewed as [{rows}, {columns}] '
                      f'with {packets} packets of {lanes} adjacent columns: zero-initialized two-carry folds of '
                      f'd = x - k_s and d*d over {rows} rows then {lanes} lanes; {packets} partials per sample folded '
                      f'as [{rows2}, {width}] by increasing row, then [{rows3}, {width3}] by increasing row; one '
                      f'increasing fold of {width3} values; m1 = t1/D, var = max(t2/D - m1*m1, +0), mean = k_s + m1, '
                      'denom = sqrt(var + eps); y = ((x - mean) / denom) * w[j] + b[j], j = i mod D, with one '
                      'correctly rounded FP32 operation each and no contraction',
            'algorithm': 'shifted-data (assumed-mean) moments, not Welford and not the mean-then-centered two-pass; '
                         'see README for the source-bound error and its checked per-element premise',
            'path_additions': additions,
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'PyTorch does not specify its CUDA reduction order (it uses Welford updates and a fused '
                        'scale-and-shift). KDSL proves each stage exact against its own source; agreement with the '
                        'actual pinned Model is a separate finite measurement.'},
        'formal_scope': {'small_tree': list(SMALL), 'original_tree': list(ORIGINAL),
            'pipeline': 'kcert.Session over five exact sessions',
            'stage_generator': 'shifted/workload.sources', 'kernel_specific_production_proofs': False}}


def save_fixture(directory=PACKAGE / 'stages', shape=SMALL):
    directory = Path(directory)
    caller = shared_caller(*shape)
    for stage, (name, source, contract) in enumerate(zip(STAGES, sources(*shape), contracts(*shape))):
        target = directory / name
        target.mkdir(parents=True, exist_ok=True)
        (target / 'source.mlir').write_bytes(source)
        (target / 'contract.json').write_text(json.dumps(contract, indent=2) + '\n')
        (target / 'witness.json').write_text(json.dumps(stage_witness(caller, stage), indent=2) + '\n')
    (directory / 'pipeline.witness.json').write_text(json.dumps(caller, indent=2) + '\n')


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(problem_record(), indent=2) + '\n')
