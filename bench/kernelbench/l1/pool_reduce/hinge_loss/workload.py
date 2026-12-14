"""Pinned FP32 hinge loss as strict, separately admitted source stages.

The upstream operator is ``mean(clamp(1 - predictions * targets, min=0))`` over a
``[32768, 32768]`` input with ``targets`` broadcast along the last dimension.
KDSL sources have one kernel and one launch, so the complete scalar reduction is
written as an explicit, fixed FP32 tree of ordinary sources:

1. ``hinge_partials``: for every row group ``g`` and packet ``j`` of ``lanes`` adjacent
   columns, a zero-initialized FP32 fold of ``clamp(1 + predictions[g, r, c] * (-targets[c]), 0)``
   over increasing rows ``r`` and, within a row, increasing columns ``c = lanes*j + k``.
2. ``sum1 .. sumM``: the unchanged #237 middle-dimension sum source with one batch,
   folding the row-major ``[n/w, w]`` view of the previous stage's ``n`` values.
3. ``mean_stage``: one increasing-index fold of the last ``w`` sums followed by one
   correctly rounded FP32 division by the complete element count.

Every addition, multiplication, comparison and the final division is a single
nearest-even FP32 operation fixed by the sources. Stage-to-stage handoff passes each
stage's complete, initialized output buffer as the next stage's readonly input.
"""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.pool_reduce.sum_reduction.workload import fixture as sum_fixture

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '100_HingeLoss.py'
BATCH, COLUMNS = 32768, 32768
# A tree is (groups, rows per group, columns, lanes, widths). Stage 1 folds ``rows * lanes``
# hinge terms per (group, packet of ``lanes`` adjacent columns), row by row and then lane by
# lane. Each width w_k adds one sum stage that folds the row-major [n_k / w_k, w_k] view of
# the previous stage's n_k values by increasing row. The mean stage folds the final values
# in increasing order and divides by groups*rows*columns.
GROUPS, GROUP_ROWS, LANES, WIDTHS = 128, 256, 4, (8192, 128)
ORIGINAL = (GROUPS, GROUP_ROWS, COLUMNS, LANES, WIDTHS)
SMALL = (2, 4, 8, 4, (2,))
# Stage-1 buffers are 16-byte aligned so that lane packets are naturally aligned words.
ALIGNMENT = 16
GUARD = 16
POISON = 165


def _allocations(witness, sizes, readable):
    for identity, (size, read) in enumerate(zip(sizes, readable)):
        witness["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + GUARD, "live": True,
            "readable": read, "writable": not read,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [0 if read else POISON]}},
                {"size": GUARD, "buffer": {"kind": "pattern", "bytes": [POISON]}}]}})
        witness["windows"].extend({"identity": identity, "start": start, "count": 16}
                                  for start in (0, size))


def partials_fixture(groups, rows, columns, lanes=1, alignment=4):
    """Stage 1. Arguments: predictions, targets, partials, active row groups.

    Output ``partials[g * (columns / lanes) + j]`` is one zero-initialized increasing fold
    over rows ``r`` and then lanes ``k`` of the hinge term at ``[g, r, lanes * j + k]``."""
    if min(groups, rows, columns, lanes) < 1 or columns % lanes:
        raise ValueError("positive static capacities and whole lane packets required")
    packets = columns // lanes
    inputs, outputs = groups * rows * columns, groups * packets
    vector = lanes > 1
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @hinge_partials(%predictions: memref<{inputs}xf32>, %targets: memref<{columns}xf32>, '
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
        '      %unit = arith.constant 1.0 : f32',
        '      %negative_unit = arith.constant -1.0 : f32',
        '      scf.for %group = %zero to %groups step %one {',
        '        %base = arith.muli %group, %group_pitch : index',
        f'        %out_base = arith.muli %group, {count} : index',
        f'        scf.for %column = %zero to {count} step %one {{']
    lane_columns = ['%column'] if not vector else ['%first'] + [f'%column{k}' for k in range(1, lanes)]
    if vector:
        lines.append('          %first = arith.muli %column, %lanes : index')
        lines.extend(f'          %column{k} = arith.addi %first, %lane{k} : index' for k in range(1, lanes))
    for k, column in enumerate(lane_columns):
        suffix = str(k) if vector else ''
        lines.append(f'          %target{suffix} = memref.load %targets[{column}] : memref<{columns}xf32>')
        lines.append(f'          %negated{suffix} = arith.mulf %target{suffix}, %negative_unit : f32')
    lines += [
        '          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {',
        '            %offset = arith.muli %row, %columns : index',
        '            %row_base = arith.addi %base, %offset : index',
        f'            %index = arith.addi %row_base, {lane_columns[0]} : index']
    lines.extend(f'            %index{k} = arith.addi %index, %lane{k} : index' for k in range(1, lanes))
    carry = '%acc'
    for k in range(lanes):
        suffix = str(k) if vector else ''
        index = '%index' if k == 0 else f'%index{k}'
        lines += [
            f'            %x{suffix} = memref.load %predictions[{index}] : memref<{inputs}xf32>',
            f'            %product{suffix} = arith.mulf %x{suffix}, %negated{suffix} : f32',
            f'            %margin{suffix} = arith.addf %unit, %product{suffix} : f32',
            f'            %nonpositive{suffix} = arith.cmpf ole, %margin{suffix}, %initial : f32',
            f'            %hinge{suffix} = arith.select %nonpositive{suffix}, %initial, %margin{suffix} : f32']
        result = '%next' if k == lanes - 1 else f'%partial{k}'
        lines.append(f'            {result} = arith.addf {carry}, %hinge{suffix} : f32')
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
                             "initialized": [{"start": ["view_offset", 1], "length": ["constant", columns * 4]}]},
                            {"argument": 2, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 2], [1, 2]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": columns},
                             {"allocation": 2, "extent": outputs}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4, columns * 4, outputs * 4), (True, True, False))
    return source, contract, witness


def mean_fixture(rows, count):
    """Stage 3. Arguments: sums, output scalar, active outputs in [0, 1]."""
    if rows < 1 or count < 1:
        raise ValueError("positive static capacities required")
    divisor = struct.unpack('<f', struct.pack('<f', float(count)))[0]
    if divisor != count:
        raise ValueError("element count must be exactly representable in FP32")
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @mean_stage(%sums: memref<{rows}xf32>, %output: memref<1xf32>, %active: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {rows} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(count)!r} : f32
      scf.for %slot = %zero to %active step %one {{
        %base = arith.muli %slot, %rows : index
        scf.for %column = %zero to %one step %one {{
          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {{
            %row_base = arith.addi %base, %row : index
            %index = arith.addi %row_base, %column : index
            %x = memref.load %sums[%index] : memref<{rows}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
          %mean = arith.divf %total, %count : f32
          %out_index = arith.addi %slot, %column : index
          memref.store %mean, %output[%out_index] : memref<1xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 2, "lower": 0, "upper": 1}],
                "buffers": [{"argument": 0, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", rows * 4]}]},
                            {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 1]]}
    witness = {"arguments": [{"allocation": 0, "extent": rows}, {"allocation": 1, "extent": 1}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (rows * 4, 4), (True, False))
    return source, contract, witness


def stage_names(widths):
    return ('partials',) + tuple('sum%d' % (k + 1) for k in range(len(widths))) + ('mean',)


def stages(groups, rows, columns, lanes, widths):
    """Ordered stage fixtures of one fixed tree; each width must divide its stage input count."""
    count = groups * columns // lanes
    result = {'partials': partials_fixture(groups, rows, columns, lanes, ALIGNMENT if lanes > 1 else 4)}
    for k, width in enumerate(widths):
        if width < 1 or count % width:
            raise ValueError("each stage width must divide its input count")
        result['sum%d' % (k + 1)] = sum_fixture(1, count // width, width)
        count = width
    result['mean'] = mean_fixture(count, groups * rows * columns)
    return result


def reference(predictions, targets, shape, active=None):
    """Independent NumPy FP32 evaluation of the fixed tree; one rounding per source operation.

    ``active`` limits stage-1 row groups; inactive partials stay zero here and are only
    used by stage-1 inactive-output checks. Returns every stage's output array."""
    import numpy as np
    groups, rows, columns, lanes, widths = shape
    active = groups if active is None else active
    x = np.asarray(predictions, dtype='<f4').reshape(groups, rows, columns // lanes, lanes)
    negated = np.multiply(np.asarray(targets, dtype='<f4'), np.float32(-1.0)).reshape(columns // lanes, lanes)
    partials = np.zeros((groups, columns // lanes), dtype='<f4')
    outputs = []
    with np.errstate(all='ignore'):
        for row in range(rows):
            margin = np.add(np.float32(1.0), np.multiply(x[:active, row], negated))
            hinge = np.where(margin <= np.float32(0.0), np.float32(0.0), margin).astype('<f4')
            for lane in range(lanes):
                np.add(partials[:active], hinge[..., lane], out=partials[:active])
        outputs.append(partials[:active].reshape(-1).copy())
        values = partials.reshape(-1)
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
        mean = np.divide(total, np.float32(groups * rows * columns), dtype=np.float32)
    outputs.append(np.asarray([mean], dtype='<f4'))
    return outputs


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


def save_fixture(directory, shape=SMALL):
    directory.mkdir(parents=True, exist_ok=True)
    for name, (source, contract, witness) in stages(*shape).items():
        stage = directory / name
        stage.mkdir(exist_ok=True)
        (stage / 'source.mlir').write_bytes(source)
        for file, value in [('contract.json', contract), ('witness.json', witness)]:
            (stage / file).write_text(json.dumps(value, indent=2) + '\n')


def pinned_problem():
    source = PACKAGE / 'upstream' / UPSTREAM
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/100_HingeLoss',
       'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(source),
         'license': 'MIT', 'license_sha256': digest(PACKAGE / 'upstream/LICENSE'),
         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(PACKAGE / 'upstream/eval.py')},
       'benchmark': {'dtype': 'float32', 'predictions_shape': [BATCH, COLUMNS], 'targets_shape': [COLUMNS],
         'broadcast': 'targets along the last predictions dimension', 'output_shape': [],
         'operator': 'torch.mean(torch.clamp(1 - predictions * targets, min=0))',
         'input_bytes': BATCH * COLUMNS * 4 + COLUMNS * 4},
       'numerical_contract': {
         'source': 'fixed four-stage FP32 tree: 128 x 8192 zero-initialized folds of 1024 hinge terms '
                   '(256 rows, then 4 adjacent columns), 8192 increasing-row folds of 128 partials, 128 folds of 64 sums, '
                   'one increasing fold of 128 sums, one correctly rounded FP32 division by 2^30',
         'term': 'select(1 + p*(-t) <= 0, +0, 1 + p*(-t)) with one rounded multiplication and addition; '
                 'bitwise equal to clamp(1 - p*t, min=0) for every non-NaN result; NaN propagates',
         'source_bound': 'every term is nonnegative, so without overflow the tree sum differs from the exact sum of the '
                         'same rounded terms by at most gamma_1340 = 1340u/(1-1340u) < 7.99e-5 relative (u = 2^-24): '
                         '1023 + 127 + 63 + 127 rounded additions on every leaf-to-root path; division by 2^30 is exact',
         'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
         'boundary': 'The upstream operator does not specify a CUDA reduction tree. KDSL proves each stage exact '
                     'against its own source; finite comparison to the actual pinned Model is separate evidence.'},
       'formal_scope': {'small_tree': [*SMALL[:4], list(SMALL[4])], 'original_tree': [*ORIGINAL[:4], list(ORIGINAL[4])],
         'stage_generator': 'workload.stages', 'kernel_specific_production_proofs': False},
       'starting_revision': '33cab978'}


if __name__ == '__main__':
    save_fixture(PACKAGE / 'stages')
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
