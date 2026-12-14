"""KernelBench L1 #34 InstanceNorm2d as an exact four-stage KDSL source pipeline.

The pinned operator is ``nn.InstanceNorm2d(64)`` (``affine=False``,
``track_running_stats=False``, ``eps=1e-5``, biased variance) on FP32
``[112, 64, 512, 512]``. Each of the 7168 ``(n, c)`` planes holds
``D = 262144`` contiguous elements and is normalized independently.

The source algorithm is the one-pass shifted-data (assumed-mean) method. The
shift of plane ``p`` is its first element ``k_p = x[p, 0]``. With
``d = x - k_p`` (spelled ``x + k_p * -1``):

1. ``moments``: each plane is viewed as a row-major ``[rows, columns]`` block
   and split into packets of ``lanes`` adjacent columns. For every packet the
   stage folds ``d`` and ``d * d`` over increasing rows and, within a row,
   increasing lanes, into two zero-initialized FP32 carries.
2. ``combine``: the ``packets`` partials of each plane are viewed as a
   row-major ``[rows2, packets / rows2]`` block; one two-carry fold per column
   over increasing rows.
3. ``stats``: one two-carry increasing fold of the ``packets / rows2`` values
   of each plane, then ``m1 = t1 / D``, ``var = max(t2 / D - m1 * m1, +0)``,
   ``mean = k_p + m1`` and ``denom = sqrt(var + eps)``.
4. ``normalize``: ``y[i] = (x[i] + mean[p] * -1) / denom[p]`` with
   ``p = i / D``, for every active element ``i``.

Every addition, multiplication, division and the square root is one
nearest-even FP32 operation fixed by the source; there is no reassociation
and no fast-math flag. Multiplication by -1 is an exact negation, so each
``a + b * -1`` is bitwise the rounded difference ``a - b`` for every non-NaN
result. Public intake refuses ``arith.subf`` (#293).
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE / 'upstream'
UPSTREAM_FILE = '34_InstanceNorm.py'
SHAPE = (112, 64, 512, 512)
PLANES = 112 * 64
PLANE = 512 * 512
EPS = 1e-5
# A tree is (planes, rows, columns, lanes, rows2): each plane is [rows, columns], the stage-1
# packets number columns / lanes per plane and are folded in [rows2, packets / rows2] blocks.
ORIGINAL = (PLANES, 64, 4096, 4, 32)
SMALL = (3, 4, 8, 4, 2)
STAGES = ('moments', 'combine', 'stats', 'normalize')
ALIGNMENT = 16
GUARD = 16
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def dimensions(planes, rows, columns, lanes, rows2):
    if min(planes, rows, columns, lanes, rows2) < 1 or columns % lanes or (columns // lanes) % rows2:
        raise ValueError('positive static capacities, whole lane packets and whole combine rows required')
    plane = rows * columns
    packets = columns // lanes
    width = packets // rows2
    if planes * plane >= 2 ** 31:
        raise ValueError('flat input capacity must stay below 2^31 elements')
    return plane, packets, width


def f32(value):
    """Exact MLIR spelling of the FP32 value nearest to ``value``."""
    bits = struct.unpack('<I', struct.pack('<f', value))[0]
    return f'0x{bits:08X}'


def moments_source(planes, rows, columns, lanes, rows2):
    plane, packets, _ = dimensions(planes, rows, columns, lanes, rows2)
    inputs, outputs = planes * plane, planes * packets
    lines = [
        f'    gpu.func @instance_moments(%x: memref<{inputs}xf32>, %s1: memref<{outputs}xf32>, '
        f'%s2: memref<{outputs}xf32>, %planes: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %rows = arith.constant {rows} : index',
        f'      %columns = arith.constant {columns} : index',
        f'      %packets = arith.constant {packets} : index',
        f'      %lanes = arith.constant {lanes} : index']
    lines += [f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes)]
    lines += [
        f'      %plane_pitch = arith.constant {plane} : index',
        '      %initial = arith.constant 0.0 : f32',
        '      %negative_unit = arith.constant -1.0 : f32',
        '      scf.for %plane = %zero to %planes step %one {',
        '        %base = arith.muli %plane, %plane_pitch : index',
        '        %out_base = arith.muli %plane, %packets : index',
        '        scf.for %column = %zero to %packets step %one {',
        '          %first = arith.muli %column, %lanes : index',
        f'          %shift = memref.load %x[%base] : memref<{inputs}xf32>',
        '          %negated = arith.mulf %shift, %negative_unit : f32',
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
            f'            %d{k} = arith.addf %v{k}, %negated : f32',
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


def combine_source(planes, rows, columns, lanes, rows2):
    _, packets, width = dimensions(planes, rows, columns, lanes, rows2)
    inputs, outputs = planes * packets, planes * width
    return (HEADER + f'''    gpu.func @instance_combine(%s1: memref<{inputs}xf32>, %s2: memref<{inputs}xf32>, %t1: memref<{outputs}xf32>, %t2: memref<{outputs}xf32>, %planes: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {rows2} : index
      %columns = arith.constant {width} : index
      %plane_pitch = arith.constant {packets} : index
      %initial = arith.constant 0.0 : f32
      scf.for %plane = %zero to %planes step %one {{
        %base = arith.muli %plane, %plane_pitch : index
        %out_base = arith.muli %plane, %columns : index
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


def stats_source(planes, rows, columns, lanes, rows2):
    plane, packets, width = dimensions(planes, rows, columns, lanes, rows2)
    inputs, partials = planes * plane, planes * width
    return (HEADER + f'''    gpu.func @instance_stats(%x: memref<{inputs}xf32>, %t1: memref<{partials}xf32>, %t2: memref<{partials}xf32>, %mean: memref<{planes}xf32>, %denom: memref<{planes}xf32>, %planes: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {width} : index
      %plane_pitch = arith.constant {plane} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(plane)!r} : f32
      %negative_unit = arith.constant -1.0 : f32
      %epsilon = arith.constant {f32(EPS)} : f32
      scf.for %plane = %zero to %planes step %one {{
        %base = arith.muli %plane, %columns : index
        %first = arith.muli %plane, %plane_pitch : index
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
          %negated = arith.mulf %square, %negative_unit : f32
          %raw = arith.addf %second, %negated : f32
          %nonpositive = arith.cmpf ole, %raw, %initial : f32
          %variance = arith.select %nonpositive, %initial, %raw : f32
          %shifted = arith.addf %variance, %epsilon : f32
          %root = math.sqrt %shifted : f32
          %average = arith.addf %shift, %m1 : f32
          %out_index = arith.addi %plane, %slot : index
          memref.store %average, %mean[%out_index] : memref<{planes}xf32>
          memref.store %root, %denom[%out_index] : memref<{planes}xf32>
        }}
      }}
''' + FOOTER).encode()


def normalize_source(planes, rows, columns, lanes, rows2):
    """``%count`` is the active element count; the operator passes ``planes * D``."""
    plane, _, _ = dimensions(planes, rows, columns, lanes, rows2)
    inputs = planes * plane
    return (HEADER + f'''    gpu.func @instance_normalize(%x: memref<{inputs}xf32>, %mean: memref<{planes}xf32>, %denom: memref<{planes}xf32>, %y: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane_pitch = arith.constant {plane} : index
      %negative_unit = arith.constant -1.0 : f32
      scf.for %index = %zero to %count step %one {{
        %plane = arith.divui %index, %plane_pitch : index
        %center = memref.load %mean[%plane] : memref<{planes}xf32>
        %scale = memref.load %denom[%plane] : memref<{planes}xf32>
        %v = memref.load %x[%index] : memref<{inputs}xf32>
        %negated = arith.mulf %center, %negative_unit : f32
        %difference = arith.addf %v, %negated : f32
        %normalized = arith.divf %difference, %scale : f32
        memref.store %normalized, %y[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def sources(*shape):
    return (moments_source(*shape), combine_source(*shape), stats_source(*shape), normalize_source(*shape))


def allocation_sizes(planes, rows, columns, lanes, rows2):
    """x, s1, s2, t1, t2, mean, denom, y in bytes."""
    plane, packets, width = dimensions(planes, rows, columns, lanes, rows2)
    return [planes * plane * 4, planes * packets * 4, planes * packets * 4, planes * width * 4,
            planes * width * 4, planes * 4, planes * 4, planes * plane * 4]


NAMES = ('x', 's1', 's2', 't1', 't2', 'mean', 'denom', 'y')
# Shared caller arguments: the eight allocations, then active planes and active elements.
BINDINGS = ([0, 1, 2, 8], [1, 2, 3, 4, 8], [0, 3, 4, 5, 6, 8], [0, 5, 6, 7, 9])
STAGE_ALLOCATIONS = ((0, 1, 2), (1, 2, 3, 4), (0, 3, 4, 5, 6), (0, 5, 6, 7))
STAGE_WRITES = ((1, 2), (3, 4), (5, 6), (7,))


def contracts(*shape):
    planes = shape[0]
    plane = dimensions(*shape)[0]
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
        upper = planes * plane if stage == 3 else planes
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


PATTERNS = ([0], [0x5a], [0x5b], [0x3c], [0x3d], [0x6e], [0x6f], [0xa5])


def shared_caller(*shape, active=0):
    """Compact caller: eight allocations, active planes and active elements.

    Workspace is initialized with fixed patterns because the pipeline checker
    requires every region read by any stage to be initialized at setup."""
    sizes = allocation_sizes(*shape)
    plane = dimensions(*shape)[0]
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 0,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': PATTERNS[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + [{'integer': active}, {'integer': active * plane}],
            'allocations': allocations}


def stage_witness(caller, stage):
    """Project the shared caller onto one stage's arguments and allocations."""
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


def bytes_caller(caller, values, active, plane, count=None):
    """Dense small caller with explicit FP32 input values."""
    dense = copy.deepcopy(caller)
    dense['arguments'][8]['integer'] = active
    dense['arguments'][9]['integer'] = active * plane if count is None else count
    payload = struct.pack('<%df' % len(values), *values)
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


def oracle(values, shape, active=None):
    """Independent NumPy evaluation of the stated FP32 trace, one rounding per operation.

    Returns s1, s2, t1, t2, mean, denom and y for the active planes."""
    import numpy as np
    planes, rows, columns, lanes, rows2 = shape
    plane, packets, width = dimensions(*shape)
    active = planes if active is None else active
    f = np.float32
    x = np.asarray(values, dtype='<f4').reshape(planes, rows, packets, lanes)[:active]
    with np.errstate(all='ignore'):
        shift = x[:, 0, 0, 0].copy()
        negated = (shift * f(-1)).astype('<f4')
        s1 = np.zeros((active, packets), dtype='<f4')
        s2 = np.zeros((active, packets), dtype='<f4')
        for row in range(rows):
            for lane in range(lanes):
                d = (x[:, row, :, lane] + negated[:, None]).astype('<f4')
                s1 = (s1 + d).astype('<f4')
                s2 = (s2 + (d * d).astype('<f4')).astype('<f4')
        blocks1, blocks2 = s1.reshape(active, rows2, width), s2.reshape(active, rows2, width)
        t1 = np.zeros((active, width), dtype='<f4')
        t2 = np.zeros((active, width), dtype='<f4')
        for row in range(rows2):
            t1 = (t1 + blocks1[:, row]).astype('<f4')
            t2 = (t2 + blocks2[:, row]).astype('<f4')
        u1 = np.zeros(active, dtype='<f4')
        u2 = np.zeros(active, dtype='<f4')
        for column in range(width):
            u1 = (u1 + t1[:, column]).astype('<f4')
            u2 = (u2 + t2[:, column]).astype('<f4')
        count = f(plane)
        m1 = (u1 / count).astype('<f4')
        second = (u2 / count).astype('<f4')
        raw = (second + ((m1 * m1).astype('<f4') * f(-1)).astype('<f4')).astype('<f4')
        variance = np.where(raw <= f(0), f(0), raw).astype('<f4')
        denom = np.sqrt((variance + f(EPS)).astype('<f4')).astype('<f4')
        mean = (shift + m1).astype('<f4')
        flat = x.reshape(active, plane)
        y = (((flat + (mean * f(-1)).astype('<f4')[:, None]).astype('<f4')) / denom[:, None]).astype('<f4')
    return s1, s2, t1, t2, mean, denom, y


def path_additions(shape):
    """Rounded additions on every leaf-to-root path of the reduction tree."""
    planes, rows, columns, lanes, rows2 = shape
    _, packets, width = dimensions(*shape)
    return (rows * lanes - 1) + (rows2 - 1) + (width - 1)


def gamma(count):
    unit = 2.0 ** -24
    return count * unit / (1 - count * unit)


def output_bound(shape, condition, mean_over_scale, magnitude):
    """First-order source-bound absolute error of one output against exact arithmetic.

    ``condition`` is kappa = (mu - k)^2 / (sigma^2 + eps), ``mean_over_scale`` is
    |mu| / sqrt(sigma^2 + eps) and ``magnitude`` is |y|. See the README derivation:
    gamma_{L+1} sqrt(1 + kappa) + u |mu| / S + |y| (1.5 gamma_{L+4} (1 + kappa) + 3.5 u)."""
    unit = 2.0 ** -24
    additions = path_additions(shape)
    return (gamma(additions + 1) * (1 + condition) ** 0.5 + unit * mean_over_scale
            + magnitude * (1.5 * gamma(additions + 4) * (1 + condition) + 3.5 * unit))


def problem_record():
    digest = lambda name: hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
    planes, rows, columns, lanes, rows2 = ORIGINAL
    _, packets, width = dimensions(*ORIGINAL)
    additions = path_additions(ORIGINAL)
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/34_InstanceNorm',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM_FILE, 'source_sha256': digest(UPSTREAM_FILE),
            'license': 'MIT', 'license_sha256': digest('LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest('eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': list(SHAPE), 'output_shape': list(SHAPE),
            'operator': 'nn.InstanceNorm2d(64): affine=False, track_running_stats=False, eps=1e-5, biased variance '
                        'over each (n, c) plane of 262144 elements',
            'inputs': 'x = torch.rand(112, 64, 512, 512)', 'input_bytes': PLANES * PLANE * 4,
            'output_bytes': PLANES * PLANE * 4},
        'numerical_contract': {
            'source': f'one-pass shifted-data moments with shift k_p = x[p, 0]; plane viewed as [{rows}, {columns}] '
                      f'with {packets} packets of {lanes} adjacent columns: zero-initialized two-carry folds of '
                      f'd = x - k_p and d*d over {rows} rows then {lanes} lanes; {packets} partials per plane folded '
                      f'as [{rows2}, {width}] by increasing row; one increasing fold of {width} values; '
                      f'm1 = t1/D, var = max(t2/D - m1*m1, +0), mean = k_p + m1, denom = sqrt(var + eps); '
                      'y = (x - mean) / denom with one correctly rounded FP32 division',
            'algorithm': 'shifted-data (assumed-mean) moments, not Welford and not the mean-then-centered two-pass; '
                         'see README for the source-bound error and its checked per-plane premise',
            'path_additions': additions,
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'PyTorch does not specify its CUDA reduction order (it uses Welford updates). KDSL proves '
                        'each stage exact against its own source; agreement with the actual pinned Model is a '
                        'separate finite measurement.'},
        'formal_scope': {'small_tree': list(SMALL), 'original_tree': list(ORIGINAL),
            'pipeline': 'kcert.Session over four exact sessions',
            'stage_generator': 'workload.sources', 'kernel_specific_production_proofs': False}}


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
