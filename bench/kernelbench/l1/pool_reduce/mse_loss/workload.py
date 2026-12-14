"""Pinned FP32 MSE loss as strict, separately admitted source stages.

The upstream operator is ``mean((predictions - targets) ** 2)`` over two ``[32768, 32768]``
FP32 inputs. KDSL sources have one kernel and one launch, so the complete scalar reduction
reuses the fixed FP32 tree of the hinge-loss study (#268):

1. ``mse_partials``: for every row group ``g`` and packet ``j`` of ``lanes`` adjacent columns,
   a zero-initialized FP32 fold of ``d * d`` with ``d = predictions[g, r, c] - targets[g, r, c]``
   (strict FP32 ``arith.subf``, #293) over increasing rows ``r`` and, within a row, increasing
   columns ``c = lanes*j + k``.
2. ``sum1 .. sumM``: the unchanged #237 middle-dimension sum source with one batch,
   folding the row-major ``[n/w, w]`` view of the previous stage's ``n`` values.
3. ``mean_stage``: the unchanged hinge-loss mean source: one increasing-index fold of the
   last ``w`` sums followed by one correctly rounded FP32 division by the element count.

Every subtraction, multiplication, addition and the final division is a single nearest-even
FP32 operation fixed by the sources. Stage-to-stage handoff passes each stage's complete,
initialized output buffer as the next stage's readonly input.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.pool_reduce.sum_reduction.workload import fixture as sum_fixture
from bench.kernelbench.l1.pool_reduce.hinge_loss.workload import (mean_fixture, stage_names, small_caller,
    _allocations, GUARD, POISON)

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '94_MSELoss.py'
BATCH, COLUMNS = 32768, 32768
# A tree is (groups, rows per group, columns, lanes, widths), with the hinge-loss meaning:
# stage 1 folds ``rows * lanes`` squared differences per (group, packet of ``lanes`` adjacent
# columns), row by row and then lane by lane; each width adds one increasing-row sum stage;
# the mean stage folds the final values in increasing order and divides by the element count.
GROUPS, GROUP_ROWS, LANES, WIDTHS = 128, 256, 4, (8192, 128)
ORIGINAL = (GROUPS, GROUP_ROWS, COLUMNS, LANES, WIDTHS)
SMALL = (2, 4, 8, 4, (2,))
# Stage-1 buffers are 16-byte aligned so that lane packets are naturally aligned words.
ALIGNMENT = 16

__all__ = ['stages', 'stage_names', 'reference', 'small_caller', 'GUARD', 'POISON', 'ORIGINAL', 'SMALL']


def partials_fixture(groups, rows, columns, lanes=1, alignment=4):
    """Stage 1. Arguments: predictions, targets, partials, active row groups.

    Output ``partials[g * (columns / lanes) + j]`` is one zero-initialized increasing fold
    over rows ``r`` and then lanes ``k`` of ``d * d``, ``d = p - t``, at ``[g, r, lanes * j + k]``."""
    if min(groups, rows, columns, lanes) < 1 or columns % lanes:
        raise ValueError("positive static capacities and whole lane packets required")
    packets = columns // lanes
    inputs, outputs = groups * rows * columns, groups * packets
    vector = lanes > 1
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @mse_partials(%predictions: memref<{inputs}xf32>, %targets: memref<{inputs}xf32>, '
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
            f'            %x{suffix} = memref.load %predictions[{index}] : memref<{inputs}xf32>',
            f'            %y{suffix} = memref.load %targets[{index}] : memref<{inputs}xf32>',
            f'            %difference{suffix} = arith.subf %x{suffix}, %y{suffix} : f32',
            f'            %square{suffix} = arith.mulf %difference{suffix}, %difference{suffix} : f32']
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
    y = np.asarray(targets, dtype='<f4').reshape(groups, rows, columns // lanes, lanes)
    partials = np.zeros((groups, columns // lanes), dtype='<f4')
    outputs = []
    with np.errstate(all='ignore'):
        for row in range(rows):
            difference = np.subtract(x[:active, row], y[:active, row])
            square = np.multiply(difference, difference)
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
        mean = np.divide(total, np.float32(groups * rows * columns), dtype=np.float32)
    outputs.append(np.asarray([mean], dtype='<f4'))
    return outputs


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
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/94_MSELoss',
       'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(source),
         'license': 'MIT', 'license_sha256': digest(PACKAGE / 'upstream/LICENSE'),
         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(PACKAGE / 'upstream/eval.py')},
       'benchmark': {'dtype': 'float32', 'predictions_shape': [BATCH, COLUMNS], 'targets_shape': [BATCH, COLUMNS],
         'inputs': 'predictions = rand * scale with one scalar scale = rand(()); targets = rand',
         'output_shape': [], 'operator': 'torch.mean((predictions - targets) ** 2)',
         'input_bytes': 2 * BATCH * COLUMNS * 4},
       'numerical_contract': {
         'source': 'fixed four-stage FP32 tree (the #268 hinge-loss tree): 128 x 8192 zero-initialized folds of 1024 '
                   'squared differences (256 rows, then 4 adjacent columns), 8192 increasing-row folds of 128 partials, '
                   '128 folds of 64 sums, one increasing fold of 128 sums, one correctly rounded FP32 division by 2^30',
         'term': 'd * d with d = p - t: one strict nearest-even FP32 subtraction (arith.subf, #293) and one '
                 'rounded multiplication',
         'source_bound': 'every term is nonnegative, so without overflow the tree sum differs from the exact sum of the '
                         'same rounded terms by at most gamma_1340 = 1340u/(1-1340u) < 7.99e-5 relative (u = 2^-24): '
                         '1023 + 127 + 63 + 127 rounded additions on every leaf-to-root path; division by 2^30 is exact '
                         'unless the result is subnormal',
         'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
         'boundary': 'The upstream operator does not specify a CUDA reduction tree. KDSL proves each stage exact '
                     'against its own source; finite comparison to the actual pinned Model is separate evidence.'},
       'formal_scope': {'small_tree': [*SMALL[:4], list(SMALL[4])], 'original_tree': [*ORIGINAL[:4], list(ORIGINAL[4])],
         'stage_generator': 'workload.stages', 'kernel_specific_production_proofs': False},
       'starting_revision': '29d5ada8'}


if __name__ == '__main__':
    save_fixture(PACKAGE / 'stages')
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
