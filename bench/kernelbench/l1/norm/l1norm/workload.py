"""KernelBench L1 #38 L1 normalization as an exact three-stage KDSL source pipeline.

The pinned operator is ``x / mean(abs(x), dim=1, keepdim=True)`` on FP32
``[32768, 65535]``. Each row of width ``D = folds * columns`` is viewed as a
row-major ``[folds, columns]`` block. The source trace is:

1. ``partial[r, c] = sum_k |x[r, k*columns + c]|`` in increasing ``k``;
2. ``mean[r] = (sum_c partial[r, c]) / D`` in increasing ``c``;
3. ``out[r, j] = x[r, j] / mean[r]``.

Every addition starts from ``+0`` and rounds to FP32. The magnitude uses the
ordinary supported ``x <= +0 ? x * -1 : x`` form because ``math.absf`` is not
a source primitive. Stage outputs are explicit caller workspace.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

ROWS, WIDTH = 32768, 65535
FOLDS, COLUMNS = 257, 255
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = PACKAGE / 'upstream'

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def _check(rows, folds, columns):
    if min(rows, folds, columns) < 1:
        raise ValueError('positive static capacities required')
    if rows * folds * columns >= 2**31:
        raise ValueError('flat input capacity must stay below 2^31 elements')


def partial_source(rows=3, folds=4, columns=5):
    """Stage 1: ordered magnitude sums over the fold dimension of each row block."""
    _check(rows, folds, columns)
    width = folds * columns
    inputs, partials = rows * width, rows * columns
    return (HEADER + f'''    gpu.func @l1_partial(%input: memref<{inputs}xf32>, %partial: memref<{partials}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %folds = arith.constant {folds} : index
      %columns = arith.constant {columns} : index
      %row_pitch = arith.constant {width} : index
      %initial = arith.constant 0.0 : f32
      %fzero = arith.constant 0.0 : f32
      %minus_one = arith.constant -1.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %row_pitch : index
        %out_base = arith.muli %row, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %total = scf.for %fold = %zero to %folds step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %fold, %columns : index
            %fold_base = arith.addi %base, %offset : index
            %index = arith.addi %fold_base, %column : index
            %x = memref.load %input[%index] : memref<{inputs}xf32>
            %nonpositive = arith.cmpf ole, %x, %fzero : f32
            %negated = arith.mulf %x, %minus_one : f32
            %magnitude = arith.select %nonpositive, %negated, %x : f32
            %next = arith.addf %acc, %magnitude : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %out_base, %column : index
          memref.store %total, %partial[%out_index] : memref<{partials}xf32>
        }}
      }}
''' + FOOTER).encode()


def mean_source(rows=3, folds=4, columns=5):
    """Stage 2: ordered sum of each row's partials, then one FP32 division by D."""
    _check(rows, folds, columns)
    width = folds * columns
    partials = rows * columns
    return (HEADER + f'''    gpu.func @l1_mean(%partial: memref<{partials}xf32>, %mean: memref<{rows}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {columns} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(width)!r} : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %columns : index
        scf.for %slot = %zero to %one step %one {{
          %total = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {{
            %row_index = arith.addi %base, %column : index
            %index = arith.addi %row_index, %slot : index
            %x = memref.load %partial[%index] : memref<{partials}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
          %average = arith.divf %total, %count : f32
          %out_index = arith.addi %row, %slot : index
          memref.store %average, %mean[%out_index] : memref<{rows}xf32>
        }}
      }}
''' + FOOTER).encode()


def normalize_source(rows=3, folds=4, columns=5):
    """Stage 3: flat elementwise division of each element by its row mean.

    ``%count`` is the active element count; the operator passes ``rows * D``.
    """
    _check(rows, folds, columns)
    width = folds * columns
    inputs = rows * width
    return (HEADER + f'''    gpu.func @l1_normalize(%input: memref<{inputs}xf32>, %mean: memref<{rows}xf32>, %output: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant {width} : index
      scf.for %index = %zero to %count step %one {{
        %row = arith.divui %index, %width : index
        %scale = memref.load %mean[%row] : memref<{rows}xf32>
        %x = memref.load %input[%index] : memref<{inputs}xf32>
        %y = arith.divf %x, %scale : f32
        memref.store %y, %output[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def normalize_rectangular_source(rows=3, folds=4, columns=5):
    """Alternative stage 3 in rectangular row/column form (measured, not selected)."""
    _check(rows, folds, columns)
    width = folds * columns
    inputs = rows * width
    return (HEADER + f'''    gpu.func @l1_normalize(%input: memref<{inputs}xf32>, %mean: memref<{rows}xf32>, %output: memref<{inputs}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant {width} : index
      scf.for %row = %zero to %rows step %one {{
        %scale = memref.load %mean[%row] : memref<{rows}xf32>
        %base = arith.muli %row, %width : index
        scf.for %column = %zero to %width step %one {{
          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : memref<{inputs}xf32>
          %y = arith.divf %x, %scale : f32
          memref.store %y, %output[%index] : memref<{inputs}xf32>
        }}
      }}
''' + FOOTER).encode()


def _buffer(argument, readable, length):
    return {'argument': argument, 'alignment': 4, 'readable': readable, 'writable': not readable,
            'initialized': [{'start': ['view_offset', argument], 'length': ['constant', length]}] if readable else []}


def contracts(rows=3, folds=4, columns=5):
    width = folds * columns
    inputs, partials = rows * width * 4, rows * columns * 4
    scalar = lambda argument: [{'argument': argument, 'lower': 0, 'upper': rows}]
    return (
        {'schema': 'kcert.source-contract/v1', 'scalars': scalar(2),
         'buffers': [_buffer(0, True, inputs), _buffer(1, False, 0)], 'separations': [[0, 1]]},
        {'schema': 'kcert.source-contract/v1', 'scalars': scalar(2),
         'buffers': [_buffer(0, True, partials), _buffer(1, False, 0)], 'separations': [[0, 1]]},
        {'schema': 'kcert.source-contract/v1',
         'scalars': [{'argument': 3, 'lower': 0, 'upper': rows * width}],
         'buffers': [_buffer(0, True, inputs), _buffer(1, True, rows * 4), _buffer(2, False, 0)],
         'separations': [[0, 2], [1, 2]]},
    )


def rectangular_contract(rows=3, folds=4, columns=5):
    contract = contracts(rows, folds, columns)[2]
    contract['scalars'] = [{'argument': 3, 'lower': 0, 'upper': rows}]
    return contract


GUARD = 16
BINDINGS = ([0, 1, 4], [1, 2, 4], [0, 2, 3, 5])


def allocation_sizes(rows=3, folds=4, columns=5):
    width = folds * columns
    return [rows * width * 4, rows * columns * 4, rows * 4, rows * width * 4]


def shared_caller(rows=3, folds=4, columns=5, active=0):
    """Compact caller: x, partial workspace, mean workspace, output, active rows, active elements.

    The workspace is initialized with a pattern because the pipeline checker
    requires every region read by any stage to be initialized at setup.
    """
    sizes = allocation_sizes(rows, folds, columns)
    patterns = ([0], [0x5a], [0x3c], [0xa5])
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 0,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': patterns[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(4)] + [{'integer': active},
                                                                  {'integer': active * folds * columns}],
            'allocations': allocations}


def stage_witness(caller, stage):
    """Project the shared caller onto one stage's arguments and allocations."""
    witness = {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[stage]],
               'allocations': copy.deepcopy(caller['allocations'])}
    return witness


def sources(rows=3, folds=4, columns=5):
    return (partial_source(rows, folds, columns), mean_source(rows, folds, columns),
            normalize_source(rows, folds, columns))


def bytes_caller(caller, values, rows_active, width, count=None):
    """Dense small caller with explicit FP32 input values.

    The operator passes ``count = rows_active * width``; another count can be
    supplied to exercise the stage-3 caller domain directly.
    """
    dense = copy.deepcopy(caller)
    dense['arguments'][4]['integer'] = rows_active
    dense['arguments'][5]['integer'] = rows_active * width if count is None else count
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


def oracle(values, rows_active, rows, folds, columns):
    """Independent NumPy evaluation of the stated FP32 trace (one rounding per op)."""
    import numpy as np
    width = folds * columns
    x = np.asarray(values, dtype='<f4').reshape(rows, folds, columns)
    with np.errstate(all='ignore'):
        magnitude = np.where(x <= 0, x * np.float32(-1), x).astype('<f4')
        partial = np.zeros((rows, columns), dtype='<f4')
        for fold in range(folds):
            partial = (partial + magnitude[:, fold, :]).astype('<f4')
        total = np.zeros(rows, dtype='<f4')
        for column in range(columns):
            total = (total + partial[:, column]).astype('<f4')
        mean = (total / np.float32(width)).astype('<f4')
        out = (x.reshape(rows, width) / mean[:, None]).astype('<f4')
    return partial[:rows_active], mean[:rows_active], out[:rows_active]


def problem_record():
    digest = lambda name: hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/38_L1Norm_',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/38_L1Norm_.py', 'source_sha256': digest('38_L1Norm_.py'),
            'license': 'MIT', 'license_sha256': digest('LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest('eval.py')},
        'benchmark': {'dtype': 'float32', 'shape': [ROWS, WIDTH], 'reduction_dimension': 1, 'keepdim': True,
            'operator': 'x / torch.mean(torch.abs(x), dim=1, keepdim=True)',
            'input_bytes': ROWS * WIDTH * 4, 'output_bytes': ROWS * WIDTH * 4,
            'input_distribution': 'torch.rand: independent uniform FP32 [0,1)'},
        'numerical_contract': {
            'source': f'row block [{FOLDS},{COLUMNS}]; increasing-fold FP32 magnitude sums per column, '
                      'increasing-column FP32 sum of the partials, one FP32 division by 65535, '
                      'then one FP32 division per element; +0 initial carries; no reassociation or fast math',
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'PyTorch does not specify its CUDA reduction tree. Finite comparison with the actual '
                        'pinned Model is separate from the exact KDSL source-refinement proofs; no universal '
                        'equivalence to every PyTorch reduction order is claimed.'},
        'formal_scope': {'small_source_capacity': [3, 4, 5], 'full_fixture_generator': 'workload.sources',
            'pipeline': 'kcert.Session over three exact sessions',
            'kernel_specific_production_proofs': False},
        'starting_revision': '56af9fe77d77508f1bc65398b0af0a6eda5c4cd8'}


def save_fixture(directory=PACKAGE, shape=(3, 4, 5)):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    caller = shared_caller(*shape)
    names = ('partial', 'mean', 'normalize')
    for stage, (name, source, contract) in enumerate(zip(names, sources(*shape), contracts(*shape))):
        (directory / f'{name}.mlir').write_bytes(source)
        (directory / f'{name}.contract.json').write_text(json.dumps(contract, indent=2) + '\n')
        (directory / f'{name}.witness.json').write_text(json.dumps(stage_witness(caller, stage), indent=2) + '\n')
    (directory / 'pipeline.witness.json').write_text(json.dumps(caller, indent=2) + '\n')


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(problem_record(), indent=2) + '\n')
