"""Pinned FP32 Frobenius normalization as strict, separately admitted source stages.

The upstream operator is ``x / torch.norm(x, p='fro')`` over one contiguous FP32
``[112, 64, 512, 512]`` input (1,879,048,192 elements). KDSL sources have one kernel and one
launch, so the operator is an explicit, fixed chain of ordinary sources. The reduction
reuses the fixed FP32 tree of the hinge-loss study (#268) over the flat input viewed as
``[groups, rows, columns]``:

1. ``partials``: for every row group ``g`` and packet ``j`` of ``lanes`` adjacent columns, a
   zero-initialized FP32 fold of ``x * x`` over increasing rows ``r`` and, within a row,
   increasing columns ``c = lanes*j + k``.
2. ``sum1 .. sumM``: the unchanged #237 middle-dimension sum source with one batch,
   folding the row-major ``[n/w, w]`` view of the previous stage's ``n`` values.
3. ``norm``: one increasing-index fold of the last ``w`` sums followed by one strict
   nearest-even FP32 ``math.sqrt`` (#250).
4. ``normalize``: for every active element ``i``, one correctly rounded FP32 division
   ``x[i] / norm[0]``; the norm is a runtime one-element readonly view (the #5
   matrix-scalar broadcast form).

Every multiplication, addition, the square root and every division is a single nearest-even
FP32 operation fixed by the sources. Stage-to-stage handoff passes each stage's complete,
initialized output buffer as the next stage's readonly input.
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
from bench.kernelbench.l1.pool_reduce.hinge_loss.workload import _allocations, GUARD, POISON

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '37_FrobeniusNorm_.py'
SHAPE = (112, 64, 512, 512)
ELEMENTS = 112 * 64 * 512 * 512
# A tree is (groups, rows per group, columns, lanes, widths) over the flat input viewed as
# [groups * rows, columns]. Stage 1 folds ``rows * lanes`` squares per (group, packet of
# ``lanes`` adjacent columns), row by row and then lane by lane. Each width w_k adds one sum
# stage that folds the row-major [n_k / w_k, w_k] view of the previous stage's n_k values by
# increasing row. The norm stage folds the final values in increasing order and takes the
# strict square root; the normalize stage divides every element by that norm.
COLUMNS = 32768
GROUPS, GROUP_ROWS, LANES, WIDTHS = 224, 256, 4, (8192, 128)
ORIGINAL = (GROUPS, GROUP_ROWS, COLUMNS, LANES, WIDTHS)
SMALL = (2, 4, 8, 4, (2,))
# Stage-1 buffers are 16-byte aligned so that lane packets are naturally aligned words.
ALIGNMENT = 16

__all__ = ['stages', 'stage_names', 'reference', 'small_caller', 'GUARD', 'POISON', 'ORIGINAL', 'SMALL']


def elements(shape):
    groups, rows, columns = shape[:3]
    return groups * rows * columns


def partials_fixture(groups, rows, columns, lanes=1, alignment=4):
    """Stage 1. Arguments: x, partials, active row groups.

    Output ``partials[g * (columns / lanes) + j]`` is one zero-initialized increasing fold
    over rows ``r`` and then lanes ``k`` of ``x * x`` at ``[g, r, lanes * j + k]``."""
    if min(groups, rows, columns, lanes) < 1 or columns % lanes:
        raise ValueError("positive static capacities and whole lane packets required")
    packets = columns // lanes
    inputs, outputs = groups * rows * columns, groups * packets
    vector = lanes > 1
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @frobenius_partials(%x: memref<{inputs}xf32>, '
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
        '            %row_base = arith.addi %base, %offset : index',
        f'            %index = arith.addi %row_base, {first} : index']
    lines.extend(f'            %index{k} = arith.addi %index, %lane{k} : index' for k in range(1, lanes))
    carry = '%acc'
    for k in range(lanes):
        suffix = str(k) if vector else ''
        index = '%index' if k == 0 else f'%index{k}'
        lines += [
            f'            %v{suffix} = memref.load %x[{index}] : memref<{inputs}xf32>',
            f'            %square{suffix} = arith.mulf %v{suffix}, %v{suffix} : f32']
        result = '%next' if k == lanes - 1 else f'%partial{k}'
        lines.append(f'            {result} = arith.addf {carry}, %square{suffix} : f32')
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
                "scalars": [{"argument": 2, "lower": 0, "upper": groups}],
                "buffers": [{"argument": 0, "alignment": alignment, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", inputs * 4]}]},
                            {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 1]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": outputs},
                             {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4, outputs * 4), (True, False))
    return source, contract, witness


def norm_fixture(rows):
    """Norm stage. Arguments: sums, output scalar, active outputs in [0, 1]."""
    if rows < 1:
        raise ValueError("positive static capacity required")
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @frobenius_norm_stage(%sums: memref<{rows}xf32>, %output: memref<1xf32>, %active: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {rows} : index
      %initial = arith.constant 0.0 : f32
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
          %root = math.sqrt %total : f32
          %out_index = arith.addi %slot, %column : index
          memref.store %root, %output[%out_index] : memref<1xf32>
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


def normalize_fixture(count):
    """Final stage. Arguments: x, norm, output, active elements in [0, count].

    ``output[i] = x[i] / norm[0]`` for every ``i < active``; the norm is a runtime readonly
    one-element view, read in each iteration as in the #5 matrix-scalar source."""
    if count < 1:
        raise ValueError("positive static capacity required")
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @frobenius_normalize(%x: memref<{count}xf32>, %norm: memref<1xf32>, %output: memref<{count}xf32>, %n: index) kernel {{
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {{
        %value = memref.load %x[%i] : memref<{count}xf32>
        %divisor = memref.load %norm[%lower] : memref<1xf32>
        %quotient = arith.divf %value, %divisor : f32
        memref.store %quotient, %output[%i] : memref<{count}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 3, "lower": 0, "upper": count}],
                "buffers": [{"argument": 0, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", count * 4]}]},
                            {"argument": 1, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 1], "length": ["constant", 4]}]},
                            {"argument": 2, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 2], [1, 2]]}
    witness = {"arguments": [{"allocation": 0, "extent": count}, {"allocation": 1, "extent": 1},
                             {"allocation": 2, "extent": count}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (count * 4, 4, count * 4), (True, True, False))
    return source, contract, witness


def stage_names(widths):
    return ('partials',) + tuple('sum%d' % (k + 1) for k in range(len(widths))) + ('norm', 'normalize')


def stages(groups, rows, columns, lanes, widths):
    """Ordered stage fixtures of one fixed tree; each width must divide its stage input count."""
    count = groups * columns // lanes
    result = {'partials': partials_fixture(groups, rows, columns, lanes, ALIGNMENT if lanes > 1 else 4)}
    for k, width in enumerate(widths):
        if width < 1 or count % width:
            raise ValueError("each stage width must divide its input count")
        result['sum%d' % (k + 1)] = sum_fixture(1, count // width, width)
        count = width
    result['norm'] = norm_fixture(count)
    result['normalize'] = normalize_fixture(groups * rows * columns)
    return result


def reduction_reference(x, shape, active=None):
    """Independent NumPy FP32 evaluation of the fixed reduction tree, one rounding per source
    operation. ``active`` limits stage-1 row groups. Returns partials, every sum and the norm."""
    import numpy as np
    groups, rows, columns, lanes, widths = shape
    active = groups if active is None else active
    v = np.asarray(x, dtype='<f4').reshape(groups, rows, columns // lanes, lanes)
    partials = np.zeros((groups, columns // lanes), dtype='<f4')
    outputs = []
    with np.errstate(all='ignore'):
        for row in range(rows):
            square = np.multiply(v[:active, row], v[:active, row])
            for lane in range(lanes):
                np.add(partials[:active], square[..., lane], out=partials[:active])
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
        outputs.append(np.asarray([np.sqrt(total, dtype=np.float32)], dtype='<f4'))
    return outputs


def reference(x, shape, active=None, normalize_active=None):
    """Every stage output of the fixed operator: reduction stages, then ``x[:n] / norm``."""
    import numpy as np
    outputs = reduction_reference(x, shape, active)
    count = elements(shape) if normalize_active is None else normalize_active
    with np.errstate(all='ignore'):
        quotient = np.divide(np.asarray(x, dtype='<f4')[:count], outputs[-1][0], dtype=np.float32)
    outputs.append(quotient.astype('<f4'))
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


def path_additions(shape):
    """Rounded additions on every leaf-to-root path of the reduction tree."""
    groups, rows, columns, lanes, widths = shape
    count, additions = groups * columns // lanes, rows * lanes - 1
    for width in widths:
        additions += count // width - 1
        count = width
    return additions + count - 1


def pinned_problem():
    source = PACKAGE / 'upstream' / UPSTREAM
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    additions = path_additions(ORIGINAL)
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/37_FrobeniusNorm_',
       'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(source),
         'license': 'MIT', 'license_sha256': digest(PACKAGE / 'upstream/LICENSE'),
         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(PACKAGE / 'upstream/eval.py')},
       'benchmark': {'dtype': 'float32', 'input_shape': list(SHAPE), 'output_shape': list(SHAPE),
         'inputs': 'x = torch.rand(112, 64, 512, 512)', 'operator': "x / torch.norm(x, p='fro')",
         'input_bytes': ELEMENTS * 4, 'output_bytes': ELEMENTS * 4},
       'numerical_contract': {
         'source': 'fixed five-stage FP32 chain over the flat input viewed as [57344, 32768]: 224 x 8192 '
                   'zero-initialized folds of 1024 squares (256 rows, then 4 adjacent columns), 8192 increasing-row '
                   'folds of 224 partials, 128 folds of 64 sums, one increasing fold of 128 sums followed by one strict '
                   'FP32 sqrt, then one correctly rounded FP32 division x[i] / norm per element',
         'term': 'x * x: one rounded multiplication per element',
         'source_bound': 'every term is nonnegative, so without overflow the tree sum differs from the exact sum of the '
                         'same rounded terms by at most gamma_%d = %du/(1-%du) < %.3g relative (u = 2^-24): '
                         '1023 + 223 + 63 + 127 rounded additions on every leaf-to-root path. With the rounded squares, '
                         'the sqrt and the final division, every finite normal output has relative error below '
                         '(1+u)^2 sqrt((1+u)(1+gamma)) - 1 < 4.5e-5 against x / ||x||_F'
                         % (additions, additions, additions, additions * 2.0 ** -24 / (1 - additions * 2.0 ** -24)),
         'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
         'boundary': 'The upstream operator does not specify a CUDA reduction tree. KDSL proves each stage exact '
                     'against its own source; finite comparison to the actual pinned Model is separate evidence.'},
       'formal_scope': {'small_tree': [*SMALL[:4], list(SMALL[4])], 'original_tree': [*ORIGINAL[:4], list(ORIGINAL[4])],
         'stage_generator': 'workload.stages', 'kernel_specific_production_proofs': False},
       'starting_revision': 'a7808788'}


if __name__ == '__main__':
    save_fixture(PACKAGE / 'stages')
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
