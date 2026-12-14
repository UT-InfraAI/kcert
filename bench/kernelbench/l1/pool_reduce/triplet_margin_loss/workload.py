"""Pinned FP32 triplet-margin loss as strict, separately admitted source stages.

The upstream operator is ``TripletMarginLoss(margin=1.0)`` on ``anchor``, ``positive`` and
``negative``, each ``[32768, 8192]`` FP32. PyTorch evaluates
``d(x, y) = vector_norm(x - y + eps, 2, dim=-1)`` with ``eps = float32(1e-6)``, then
``mean(clamp_min(margin + d(a, p) - d(a, n), 0))``. KDSL sources have one kernel and one
launch, so the operator is a fixed chain of ordinary sources:

1. ``triplet_distances``: for every row ``r`` and owner ``j`` of ``P`` per row, one
   zero-initialized two-carry FP32 fold over steps ``k`` and, within a step, the ``lanes``
   adjacent columns ``c = lanes*(k*P + j) + l`` of the squared terms
   ``t = (a + y*(-1)) + eps`` for ``y = positive`` and ``y = negative``. Both carries share
   the anchor loads. The positive partial is stored at ``2P*r + j`` and the negative one at
   ``2P*r + P + j``.
2. ``triplet_losses``: for every row, one two-carry increasing fold of the ``P`` positive
   and ``P`` negative partials, two strict ``sqrt`` roots, ``g = (margin + d_pos) + d_neg*(-1)``
   and ``loss = select(0 > g, 0, g)``, which is ``clamp_min(g, 0)`` including NaN and signed
   zero behaviour (``max(g, 0)`` returns ``g`` unless ``g < 0``).
3. ``sum1 .. sumM``: the unchanged #237 middle-dimension sum source with one batch.
4. ``mean_stage``: the unchanged hinge-loss mean source: one increasing fold of the last
   ``w`` sums and one correctly rounded FP32 division by the row count.

Public intake refuses ``arith.subf``; multiplication by -1 is an exact negation, so each
``x + y*(-1)`` is bitwise the rounded difference ``x - y`` for every non-NaN result.
Every operation is a single nearest-even FP32 operation fixed by the sources; no pass
changes any addition order and no fast-math flag is used.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.pool_reduce.sum_reduction.workload import fixture as sum_fixture
from bench.kernelbench.l1.pool_reduce.hinge_loss.workload import mean_fixture, small_caller, _allocations, GUARD, POISON

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '99_TripletMarginLoss.py'
BATCH, FEATURES = 32768, 8192
EPS_BITS = 0x358637BD          # float32(1e-6), the value PyTorch adds to an FP32 tensor
MARGIN = 1.0
# A tree is (rows, columns, owners, lanes, row_lanes, group_rows, widths): stage 1 has
# ``owners`` partial folds per row and distance, each over columns / (owners * lanes) steps of
# ``lanes`` adjacent columns, and maps groups of ``row_lanes`` adjacent rows; stage 2 maps row
# groups of ``group_rows`` rows; each width adds one increasing-row sum stage over the row
# losses; the mean stage folds the final values and divides by ``rows``.
OWNERS, LANES, ROW_LANES, GROUP_ROWS, WIDTHS = 16, 4, 2, 128, (1024, 32)
ORIGINAL = (BATCH, FEATURES, OWNERS, LANES, ROW_LANES, GROUP_ROWS, WIDTHS)
SMALL = (4, 32, 2, 4, 2, 2, (2,))
ALIGNMENT = 16

__all__ = ['stages', 'stage_names', 'reference', 'small_caller', 'GUARD', 'POISON', 'ORIGINAL', 'SMALL']


def f32(value):
    return struct.unpack('<f', struct.pack('<f', value))[0]


def distances_fixture(rows, columns, owners, lanes=1, row_lanes=1, alignment=4):
    """Stage 1. Arguments: anchor, positive, negative, partials, active row groups.

    Row group ``g`` holds ``row_lanes`` adjacent rows. Its output owner ``c`` is row
    ``row_lanes*g + c / owners`` and owner ``j = c % owners`` of that row. Both partials of
    the group are stored as ``[2, row_lanes, owners]``: the positive one at
    ``2*R*P*g + c`` and the negative one at ``2*R*P*g + R*P + c``."""
    if min(rows, columns, owners, lanes, row_lanes) < 1 or columns % (owners * lanes) or rows % row_lanes:
        raise ValueError("positive static capacities, whole steps of owner packets and whole row groups required")
    steps = columns // (owners * lanes)
    groups, group_owners = rows // row_lanes, row_lanes * owners
    inputs, outputs = rows * columns, rows * 2 * owners
    m = f'memref<{inputs}xf32>'
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @triplet_distances(%anchor: {m}, %positive: {m}, %negative: {m}, '
        f'%partials: memref<{outputs}xf32>, %groups: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %owners = arith.constant {owners} : index',
        f'      %group_owners = arith.constant {group_owners} : index',
        f'      %steps = arith.constant {steps} : index',
        f'      %lanes = arith.constant {lanes} : index',
        f'      %step_pitch = arith.constant {owners * lanes} : index',
        f'      %row_pitch = arith.constant {columns} : index',
        f'      %group_pitch = arith.constant {row_lanes * columns} : index',
        f'      %out_pitch = arith.constant {2 * group_owners} : index']
    lines.extend(f'      %lane{k} = arith.constant {k} : index' for k in range(1, lanes))
    lines += [
        '      %initial = arith.constant 0.0 : f32',
        '      %negative_unit = arith.constant -1.0 : f32',
        f'      %eps = arith.constant 0x{EPS_BITS:08X} : f32',
        '      scf.for %group = %zero to %groups step %one {',
        '        %base = arith.muli %group, %group_pitch : index',
        '        %out_base = arith.muli %group, %out_pitch : index',
        '        scf.for %column = %zero to %group_owners step %one {',
        '          %row = arith.divui %column, %owners : index',
        '          %owner = arith.remui %column, %owners : index',
        '          %row_offset = arith.muli %row, %row_pitch : index',
        '          %first = arith.muli %owner, %lanes : index',
        '          %row_base = arith.addi %base, %row_offset : index',
        '          %owner_base = arith.addi %row_base, %first : index',
        '          %pos, %neg = scf.for %step = %zero to %steps step %one '
        'iter_args(%acc_p = %initial, %acc_n = %initial) -> (f32, f32) {',
        '            %offset = arith.muli %step, %step_pitch : index',
        '            %index = arith.addi %owner_base, %offset : index']
    lines.extend(f'            %index{k} = arith.addi %index, %lane{k} : index' for k in range(1, lanes))
    carry_p, carry_n = '%acc_p', '%acc_n'
    for k in range(lanes):
        index = '%index' if k == 0 else f'%index{k}'
        last = k == lanes - 1
        next_p = '%next_p' if last else f'%sum_p{k}'
        next_n = '%next_n' if last else f'%sum_n{k}'
        lines += [
            f'            %a{k} = memref.load %anchor[{index}] : {m}',
            f'            %p{k} = memref.load %positive[{index}] : {m}',
            f'            %n{k} = memref.load %negative[{index}] : {m}',
            f'            %negated_p{k} = arith.mulf %p{k}, %negative_unit : f32',
            f'            %difference_p{k} = arith.addf %a{k}, %negated_p{k} : f32',
            f'            %shifted_p{k} = arith.addf %difference_p{k}, %eps : f32',
            f'            %square_p{k} = arith.mulf %shifted_p{k}, %shifted_p{k} : f32',
            f'            {next_p} = arith.addf {carry_p}, %square_p{k} : f32',
            f'            %negated_n{k} = arith.mulf %n{k}, %negative_unit : f32',
            f'            %difference_n{k} = arith.addf %a{k}, %negated_n{k} : f32',
            f'            %shifted_n{k} = arith.addf %difference_n{k}, %eps : f32',
            f'            %square_n{k} = arith.mulf %shifted_n{k}, %shifted_n{k} : f32',
            f'            {next_n} = arith.addf {carry_n}, %square_n{k} : f32']
        carry_p, carry_n = next_p, next_n
    lines += [
        '            scf.yield %next_p, %next_n : f32, f32',
        '          }',
        '          %pos_index = arith.addi %out_base, %column : index',
        f'          memref.store %pos, %partials[%pos_index] : memref<{outputs}xf32>',
        '          %neg_base = arith.addi %out_base, %group_owners : index',
        '          %neg_index = arith.addi %neg_base, %column : index',
        f'          memref.store %neg, %partials[%neg_index] : memref<{outputs}xf32>',
        '        }',
        '      }',
        '      gpu.return',
        '    }',
        '  }',
        '}']
    source = ('\n'.join(lines) + '\n').encode()
    readable = lambda argument, offset: {"argument": argument, "alignment": alignment, "readable": True,
        "writable": False, "initialized": [{"start": ["view_offset", offset], "length": ["constant", inputs * 4]}]}
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 4, "lower": 0, "upper": groups}],
                "buffers": [readable(0, 0), readable(1, 1), readable(2, 2),
                            {"argument": 3, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 3], [1, 3], [2, 3]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": inputs},
                             {"allocation": 2, "extent": inputs}, {"allocation": 3, "extent": outputs},
                             {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4,) * 3 + (outputs * 4,), (True, True, True, False))
    return source, contract, witness


def losses_fixture(rows, owners, row_lanes, group_rows):
    """Stage 2. Arguments: partials, losses, active row groups of ``group_rows`` rows.

    Row ``r = group_rows*g + i`` is output owner ``(g, i)``; its loss is stored at ``r``.
    Its partials are at ``2*R*P*(r / R) + P*(r % R) + j`` and ``R*P`` words later, with
    ``R = row_lanes`` the stage-1 row-group size."""
    if min(rows, owners, row_lanes, group_rows) < 1 or rows % group_rows or rows % row_lanes:
        raise ValueError("positive static capacities and whole row groups required")
    groups = rows // group_rows
    inputs = rows * 2 * owners
    m = f'memref<{inputs}xf32>'
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @triplet_losses(%partials: {m}, %losses: memref<{rows}xf32>, %groups: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %owners = arith.constant {owners} : index
      %group_rows = arith.constant {group_rows} : index
      %row_lanes = arith.constant {row_lanes} : index
      %lane_pitch = arith.constant {2 * row_lanes * owners} : index
      %negative_pitch = arith.constant {row_lanes * owners} : index
      %initial = arith.constant 0.0 : f32
      %negative_unit = arith.constant -1.0 : f32
      %margin = arith.constant {MARGIN!r} : f32
      scf.for %group = %zero to %groups step %one {{
        %out_base = arith.muli %group, %group_rows : index
        scf.for %column = %zero to %group_rows step %one {{
          %row = arith.addi %out_base, %column : index
          %lane_group = arith.divui %row, %row_lanes : index
          %lane_row = arith.remui %row, %row_lanes : index
          %group_offset = arith.muli %lane_group, %lane_pitch : index
          %row_offset = arith.muli %lane_row, %owners : index
          %row_base = arith.addi %group_offset, %row_offset : index
          %neg_base = arith.addi %row_base, %negative_pitch : index
          %pos, %neg = scf.for %owner = %zero to %owners step %one iter_args(%acc_p = %initial, %acc_n = %initial) -> (f32, f32) {{
            %pos_index = arith.addi %row_base, %owner : index
            %neg_index = arith.addi %neg_base, %owner : index
            %x = memref.load %partials[%pos_index] : {m}
            %y = memref.load %partials[%neg_index] : {m}
            %next_p = arith.addf %acc_p, %x : f32
            %next_n = arith.addf %acc_n, %y : f32
            scf.yield %next_p, %next_n : f32, f32
          }}
          %distance_p = math.sqrt %pos : f32
          %distance_n = math.sqrt %neg : f32
          %shifted = arith.addf %margin, %distance_p : f32
          %negated = arith.mulf %distance_n, %negative_unit : f32
          %gap = arith.addf %shifted, %negated : f32
          %below = arith.cmpf ogt, %initial, %gap : f32
          %loss = arith.select %below, %initial, %gap : f32
          %out_index = arith.addi %out_base, %column : index
          memref.store %loss, %losses[%out_index] : memref<{rows}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 2, "lower": 0, "upper": groups}],
                "buffers": [{"argument": 0, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", inputs * 4]}]},
                            {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 1]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": rows}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4, rows * 4), (True, False))
    return source, contract, witness


def fused_fixture(rows, columns, owners=32, lanes=4):
    """Capability-request source (not used by the registered chain): stages 1 and 2 in one kernel.

    Arguments: anchor, positive, negative, losses, active rows. Each row keeps ``2*owners``
    independent carries, one positive and one negative per owner ``j``, over the same steps
    and lane order as stage 1. The owner partials are then combined by the fixed pairwise tree
    ``s[j] = s[j] + s[j + h]`` for ``h = owners/2, ..., 1``, which is the order of an XOR
    butterfly across a warp read at lane 0, and the loss is formed exactly as in stage 2."""
    if owners & (owners - 1) or columns % (owners * lanes):
        raise ValueError("power-of-two owners and whole steps required")
    steps = columns // (owners * lanes)
    inputs = rows * columns
    m = f'memref<{inputs}xf32>'
    results = [f'%pos{j}' for j in range(owners)] + [f'%neg{j}' for j in range(owners)]
    carries = [f'%acc_p{j} = %initial' for j in range(owners)] + [f'%acc_n{j} = %initial' for j in range(owners)]
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @triplet_fused(%anchor: {m}, %positive: {m}, %negative: {m}, '
        f'%losses: memref<{rows}xf32>, %rows: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        f'      %steps = arith.constant {steps} : index',
        f'      %step_pitch = arith.constant {owners * lanes} : index',
        f'      %row_pitch = arith.constant {columns} : index']
    lines.extend(f'      %column{c} = arith.constant {c} : index' for c in range(1, owners * lanes))
    lines += [
        '      %initial = arith.constant 0.0 : f32',
        '      %negative_unit = arith.constant -1.0 : f32',
        f'      %margin = arith.constant {MARGIN!r} : f32',
        f'      %eps = arith.constant 0x{EPS_BITS:08X} : f32',
        '      scf.for %row = %zero to %rows step %one {',
        '        %base = arith.muli %row, %row_pitch : index',
        '        scf.for %slot = %zero to %one step %one {',
        '          %row_base = arith.addi %base, %slot : index',
        f'          {", ".join(results)} = scf.for %step = %zero to %steps step %one '
        f'iter_args({", ".join(carries)}) -> ({", ".join(["f32"] * 2 * owners)}) {{',
        '            %offset = arith.muli %step, %step_pitch : index',
        '            %index0 = arith.addi %row_base, %offset : index']
    lines.extend(f'            %index{c} = arith.addi %index0, %column{c} : index' for c in range(1, owners * lanes))
    yields = {}
    for j in range(owners):
        carry_p, carry_n = f'%acc_p{j}', f'%acc_n{j}'
        for k in range(lanes):
            c = j * lanes + k
            lines += [
                f'            %a{c} = memref.load %anchor[%index{c}] : {m}',
                f'            %p{c} = memref.load %positive[%index{c}] : {m}',
                f'            %n{c} = memref.load %negative[%index{c}] : {m}',
                f'            %negated_p{c} = arith.mulf %p{c}, %negative_unit : f32',
                f'            %difference_p{c} = arith.addf %a{c}, %negated_p{c} : f32',
                f'            %shifted_p{c} = arith.addf %difference_p{c}, %eps : f32',
                f'            %square_p{c} = arith.mulf %shifted_p{c}, %shifted_p{c} : f32',
                f'            %sum_p{c} = arith.addf {carry_p}, %square_p{c} : f32',
                f'            %negated_n{c} = arith.mulf %n{c}, %negative_unit : f32',
                f'            %difference_n{c} = arith.addf %a{c}, %negated_n{c} : f32',
                f'            %shifted_n{c} = arith.addf %difference_n{c}, %eps : f32',
                f'            %square_n{c} = arith.mulf %shifted_n{c}, %shifted_n{c} : f32',
                f'            %sum_n{c} = arith.addf {carry_n}, %square_n{c} : f32']
            carry_p, carry_n = f'%sum_p{c}', f'%sum_n{c}'
        yields[j] = (carry_p, carry_n)
    lines += [f'            scf.yield {", ".join([yields[j][0] for j in range(owners)] + [yields[j][1] for j in range(owners)])} : '
              f'{", ".join(["f32"] * 2 * owners)}', '          }']
    for kind in ('pos', 'neg'):
        level = [f'%{kind}{j}' for j in range(owners)]
        depth = 0
        while len(level) > 1:
            half = len(level) // 2
            nxt = []
            for j in range(half):
                name = f'%{kind}_tree{depth}_{j}'
                lines.append(f'          {name} = arith.addf {level[j]}, {level[j + half]} : f32')
                nxt.append(name)
            level, depth = nxt, depth + 1
        yields[kind] = level[0]
    lines += [
        f'          %distance_p = math.sqrt {yields["pos"]} : f32',
        f'          %distance_n = math.sqrt {yields["neg"]} : f32',
        '          %shifted = arith.addf %margin, %distance_p : f32',
        '          %negated = arith.mulf %distance_n, %negative_unit : f32',
        '          %gap = arith.addf %shifted, %negated : f32',
        '          %below = arith.cmpf ogt, %initial, %gap : f32',
        '          %loss = arith.select %below, %initial, %gap : f32',
        '          %out_index = arith.addi %row, %slot : index',
        f'          memref.store %loss, %losses[%out_index] : memref<{rows}xf32>',
        '        }',
        '      }',
        '      gpu.return',
        '    }',
        '  }',
        '}']
    source = ('\n'.join(lines) + '\n').encode()
    readable = lambda argument, offset: {"argument": argument, "alignment": ALIGNMENT, "readable": True,
        "writable": False, "initialized": [{"start": ["view_offset", offset], "length": ["constant", inputs * 4]}]}
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 4, "lower": 0, "upper": rows}],
                "buffers": [readable(0, 0), readable(1, 1), readable(2, 2),
                            {"argument": 3, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 3], [1, 3], [2, 3]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": inputs},
                             {"allocation": 2, "extent": inputs}, {"allocation": 3, "extent": rows}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4,) * 3 + (rows * 4,), (True, True, True, False))
    return source, contract, witness


def warp_fixture(rows, columns, owners=32, lanes=4):
    """Warp chain stage 1 (``loop.warp_fold_tree``, #324): distances and losses in one source.

    Arguments: anchor, positive, negative, losses, active rows. Each row keeps ``2*owners``
    independent carries over the same steps and lane order as ``fused_fixture``: owner ``j``
    reads the ``lanes`` adjacent columns ``lanes*(owners*k + j) + l`` at step ``k``. Each
    family is combined by the fixed tree ``s[j] = s[j] + s[j + h]``, ``h = owners/2, ..., 1``,
    and the loss is formed exactly as in stage 2. The output loop has one explicit column per
    row (``%columns = 1``), which is the form the warp-fold pass checks."""
    if owners != 32 or columns % (owners * lanes):
        raise ValueError("32 owners and whole steps required")
    steps = columns // (owners * lanes)
    inputs = rows * columns
    m = f'memref<{inputs}xf32>'
    carries = [f'%acc_p{j}' for j in range(owners)] + [f'%acc_n{j}' for j in range(owners)]
    results = [f'%res_p{j}' for j in range(owners)] + [f'%res_n{j}' for j in range(owners)]
    lines = [
        'module attributes {gpu.container_module} {',
        '  gpu.module @device {',
        f'    gpu.func @triplet_warp_losses(%anchor: {m}, %positive: {m}, %negative: {m}, '
        f'%losses: memref<{rows}xf32>, %rows: index) kernel {{',
        '      %zero = arith.constant 0 : index',
        '      %one = arith.constant 1 : index',
        '      %columns = arith.constant 1 : index',
        f'      %steps = arith.constant {steps} : index',
        f'      %step_pitch = arith.constant {owners * lanes} : index',
        f'      %row_pitch = arith.constant {columns} : index',
        f'      %output_pitch = arith.constant {columns} : index']
    lines.extend(f'      %column{c} = arith.constant {c} : index' for c in range(owners * lanes))
    lines += [
        '      %initial = arith.constant 0.0 : f32',
        '      %negative_unit = arith.constant -1.0 : f32',
        f'      %margin = arith.constant {MARGIN!r} : f32',
        f'      %eps = arith.constant 0x{EPS_BITS:08X} : f32',
        '      scf.for %row = %zero to %rows step %one {',
        '        %base = arith.muli %row, %row_pitch : index',
        '        %out_base = arith.muli %row, %columns : index',
        '        scf.for %col = %zero to %columns step %one {',
        '          %col_offset = arith.muli %col, %output_pitch : index',
        '          %row_base = arith.addi %base, %col_offset : index',
        f'          {", ".join(results)} = scf.for %step = %zero to %steps step %one '
        f'iter_args({", ".join(name + " = %initial" for name in carries)}) -> ({", ".join(["f32"] * 2 * owners)}) {{',
        '            %offset = arith.muli %step, %step_pitch : index',
        '            %index_base = arith.addi %row_base, %offset : index']
    yields = {}
    for j in range(owners):
        carry_p, carry_n = f'%acc_p{j}', f'%acc_n{j}'
        for k in range(lanes):
            c = j * lanes + k
            lines += [
                f'            %index{c} = arith.addi %index_base, %column{c} : index',
                f'            %a{c} = memref.load %anchor[%index{c}] : {m}',
                f'            %p{c} = memref.load %positive[%index{c}] : {m}',
                f'            %n{c} = memref.load %negative[%index{c}] : {m}']
            for y in ('p', 'n'):
                lines += [
                    f'            %negated_{y}{c} = arith.mulf %{y}{c}, %negative_unit : f32',
                    f'            %difference_{y}{c} = arith.addf %a{c}, %negated_{y}{c} : f32',
                    f'            %shifted_{y}{c} = arith.addf %difference_{y}{c}, %eps : f32',
                    f'            %square_{y}{c} = arith.mulf %shifted_{y}{c}, %shifted_{y}{c} : f32']
            lines += [f'            %sum_p{c} = arith.addf {carry_p}, %square_p{c} : f32',
                      f'            %sum_n{c} = arith.addf {carry_n}, %square_n{c} : f32']
            carry_p, carry_n = f'%sum_p{c}', f'%sum_n{c}'
        yields[j] = (carry_p, carry_n)
    lines += [f'            scf.yield {", ".join([yields[j][0] for j in range(owners)] + [yields[j][1] for j in range(owners)])} : '
              f'{", ".join(["f32"] * 2 * owners)}', '          }']
    roots = {}
    for tag in ('p', 'n'):
        level = [f'%res_{tag}{j}' for j in range(owners)]
        depth = 0
        while len(level) > 1:
            half = len(level) // 2
            nxt = []
            for j in range(half):
                name = f'%tree_{tag}{depth}_{j}'
                lines.append(f'          {name} = arith.addf {level[j]}, {level[j + half]} : f32')
                nxt.append(name)
            level, depth = nxt, depth + 1
        roots[tag] = level[0]
    lines += [
        f'          %distance_p = math.sqrt {roots["p"]} : f32',
        f'          %distance_n = math.sqrt {roots["n"]} : f32',
        '          %shifted = arith.addf %margin, %distance_p : f32',
        '          %negated = arith.mulf %distance_n, %negative_unit : f32',
        '          %gap = arith.addf %shifted, %negated : f32',
        '          %below = arith.cmpf ogt, %initial, %gap : f32',
        '          %value = arith.select %below, %initial, %gap : f32',
        '          %out_index = arith.addi %out_base, %col : index',
        f'          memref.store %value, %losses[%out_index] : memref<{rows}xf32>',
        '        }',
        '      }',
        '      gpu.return',
        '    }',
        '  }',
        '}']
    source = ('\n'.join(lines) + '\n').encode()
    readable = lambda argument, offset: {"argument": argument, "alignment": ALIGNMENT, "readable": True,
        "writable": False, "initialized": [{"start": ["view_offset", offset], "length": ["constant", inputs * 4]}]}
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 4, "lower": 0, "upper": rows}],
                "buffers": [readable(0, 0), readable(1, 1), readable(2, 2),
                            {"argument": 3, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 3], [1, 3], [2, 3]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": inputs},
                             {"allocation": 2, "extent": inputs}, {"allocation": 3, "extent": rows}, {"integer": 0}],
               "allocations": [], "windows": []}
    _allocations(witness, (inputs * 4,) * 3 + (rows * 4,), (True, True, True, False))
    return source, contract, witness


def is_warp(shape):
    """``row_lanes = 0`` selects the warp chain: one ``loop.warp_fold_tree`` losses stage, then the sums and mean."""
    return shape[4] == 0


def chain_names(shape):
    """Stage names of the chain selected by ``shape``."""
    names = stage_names(shape[-1])
    return names[1:] if is_warp(shape) else names


def stage_names(widths):
    return ('distances', 'losses') + tuple('sum%d' % (k + 1) for k in range(len(widths))) + ('mean',)


def stages(rows, columns, owners, lanes, row_lanes, group_rows, widths):
    """Ordered stage fixtures of one fixed chain; each width must divide its stage input count.

    ``row_lanes = 0`` selects the warp chain, whose first stage is ``warp_fixture``."""
    if row_lanes == 0:
        result = {'losses': warp_fixture(rows, columns, owners, lanes)}
    else:
        result = {'distances': distances_fixture(rows, columns, owners, lanes, row_lanes, ALIGNMENT if lanes > 1 else 4),
                  'losses': losses_fixture(rows, owners, row_lanes, group_rows)}
    count = rows
    for k, width in enumerate(widths):
        if width < 1 or count % width:
            raise ValueError("each stage width must divide its input count")
        result['sum%d' % (k + 1)] = sum_fixture(1, count // width, width)
        count = width
    result['mean'] = mean_fixture(count, rows)
    return result


def stage_counts(shape):
    """Output words written by each stage at full activity."""
    rows, columns, owners, lanes, row_lanes, group_rows, widths = shape
    return ([] if row_lanes == 0 else [rows * 2 * owners]) + [rows] + list(widths) + [1]


def partial_layout(partials, row_lanes):
    """Stage-1 storage order ``[rows / R, 2, R, owners]`` of row-major ``[rows, 2, owners]`` partials."""
    rows, _, owners = partials.shape
    return partials.reshape(rows // row_lanes, row_lanes, 2, owners).transpose(0, 2, 1, 3).reshape(-1)


def owner_tree(values):
    """The warp chain's fixed tree ``s[j] = s[j] + s[j + h]`` over the last axis, ``h = n/2, ..., 1``."""
    import numpy as np
    with np.errstate(all='ignore'):
        while values.shape[-1] > 1:
            half = values.shape[-1] // 2
            values = np.add(values[..., :half], values[..., half:])
    return values[..., 0]


def reference(anchor, positive, negative, shape, active=None):
    """Independent NumPy FP32 evaluation of the fixed chain; one rounding per source operation.

    ``active`` limits stage-1 row groups (rows of the warp chain); it only affects the
    returned stage-1 prefix. The warp chain's first output is the losses of the source tree."""
    import numpy as np
    rows, columns, owners, lanes, row_lanes, group_rows, widths = shape
    warp = row_lanes == 0
    active = rows if active is None else active * (row_lanes or 1)
    steps = columns // (owners * lanes)
    eps = np.uint32(EPS_BITS).view(np.float32)
    a = np.asarray(anchor, dtype='<f4').reshape(rows, steps, owners, lanes)
    partials = np.zeros((rows, 2, owners), dtype='<f4')
    outputs = []
    with np.errstate(all='ignore'):
        for slot, other in enumerate((positive, negative)):
            y = np.asarray(other, dtype='<f4').reshape(rows, steps, owners, lanes)
            term = np.add(np.subtract(a[:active], y[:active]), eps)
            square = np.multiply(term, term)
            for step in range(steps):
                for lane in range(lanes):
                    np.add(partials[:active, slot], square[:, step, :, lane], out=partials[:active, slot])
        if warp:
            pos, neg = owner_tree(partials[:, 0]), owner_tree(partials[:, 1])
        else:
            outputs.append(partial_layout(partials[:active], row_lanes).copy())
            pos = np.zeros(rows, dtype='<f4')
            neg = np.zeros(rows, dtype='<f4')
            for owner in range(owners):
                np.add(pos, partials[:, 0, owner], out=pos)
                np.add(neg, partials[:, 1, owner], out=neg)
        gap = np.subtract(np.add(np.float32(MARGIN), np.sqrt(pos)), np.sqrt(neg))
        losses = np.where(np.float32(0.0) > gap, np.float32(0.0), gap).astype('<f4')
        outputs.append(losses[:active] if warp else losses)
        values = losses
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
        mean = np.divide(total, np.float32(rows), dtype=np.float32)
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
    rows, columns, owners, lanes, row_lanes, group_rows, widths = ORIGINAL
    steps = columns // (owners * lanes)
    row_path = steps * lanes - 1 + owners - 1
    counts = [rows] + list(widths)
    mean_path = sum(n // w - 1 for n, w in zip(counts, widths)) + widths[-1] - 1
    sums = ', '.join(f'{w} increasing-row folds of {n // w}' for n, w in zip(counts, widths))
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/99_TripletMarginLoss',
       'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(source),
         'license': 'MIT', 'license_sha256': digest(PACKAGE / 'upstream/LICENSE'),
         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(PACKAGE / 'upstream/eval.py')},
       'benchmark': {'dtype': 'float32', 'anchor_shape': [BATCH, FEATURES], 'positive_shape': [BATCH, FEATURES],
         'negative_shape': [BATCH, FEATURES],
         'inputs': 'anchor = rand * scale with one scalar scale = rand(()); positive = rand; negative = rand',
         'output_shape': [], 'operator': 'torch.nn.TripletMarginLoss(margin=1.0)(anchor, positive, negative)',
         'pytorch_formula': 'mean(clamp_min(margin + d(a, p) - d(a, n), 0)), d(x, y) = vector_norm(x - y + eps, 2, -1), '
                            'eps = 1e-6 (float32 0x358637BD)',
         'input_bytes': 3 * BATCH * FEATURES * 4},
       'numerical_contract': {
         'source': f'fixed {3 + len(widths)}-stage FP32 chain: {rows} x {owners} zero-initialized two-carry folds of '
                   f'{steps * lanes} squared terms per distance ({steps} steps of {lanes} adjacent columns, owner '
                   f'stride {owners * lanes} columns); per row two increasing folds of {owners} partials, two sqrt.rn '
                   f'roots, (1 + d_pos) + d_neg*(-1) and clamp_min(., 0); {sums} values; one increasing fold of '
                   f'{widths[-1]} sums and one correctly rounded FP32 division by {rows}',
         'term': 't = (a + y*(-1)) + eps, t*t: an exact negation, two rounded additions and one rounded '
                 'multiplication; bitwise equal to the rounded ((a - y) + eps)^2 that PyTorch defines for every '
                 'non-NaN result; NaN propagates. Public intake refuses arith.subf, so the source spells each '
                 'subtraction as addition of the negation',
         'clamp': 'select(0 > g, +0, g): bitwise equal to clamp_min(g, 0) = (g < 0 ? 0 : g), including -0 and NaN',
         'source_bound': f'every squared term is nonnegative, so without overflow each row sum is within gamma_{row_path} '
                         f'= {row_path}u/(1-{row_path}u) relative of the exact sum of the same rounded terms (u = 2^-24), '
                         f'and each distance within gamma_{row_path}/2 + u after sqrt.rn. The loss subtracts two '
                         f'distances, so its absolute error is bounded by (d_pos + d_neg)(gamma_{row_path}/2 + u) plus two '
                         f'roundings, not by a relative bound: about 1.2e-3 in the worst case for distances near 37, '
                         f'above the evaluator tolerance. Losses are nonnegative, so the mean path adds at most '
                         f'gamma_{mean_path} relative ({mean_path} rounded additions); division by 2^15 is exact unless '
                         f'subnormal. Meeting the criterion is a finite measurement (#243), as for PyTorch itself',
         'row_sum_rounded_additions': row_path, 'mean_rounded_additions': mean_path,
         'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
         'boundary': 'The upstream operator does not specify a CUDA reduction tree. KDSL proves each stage exact '
                     'against its own source; finite comparison to the actual pinned Model is separate evidence.'},
       'formal_scope': {'small_tree': [*SMALL[:6], list(SMALL[6])], 'original_tree': [*ORIGINAL[:6], list(ORIGINAL[6])],
         'stage_generator': 'workload.stages', 'kernel_specific_production_proofs': False},
       'starting_revision': 'f39ecd2c'}


if __name__ == '__main__':
    save_fixture(PACKAGE / 'stages')
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
