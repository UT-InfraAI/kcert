"""Pinned row cumulative sum: strict left-to-right FP32 inclusive scan per row."""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

ROWS, COLUMNS = 32768, 32768
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '89_cumsum.py'
SMALL = (3, 5)


def fixture(rows=SMALL[0], columns=SMALL[1]):
    """Compact witness permits zero active rows; the contract allows every row count up to capacity.

    The carry starts at negative zero, the FP32 additive identity, so the first output
    preserves finite first-input bits (including either zero sign). NaNs may be quieted by addition."""
    if min(rows, columns) < 1:
        raise ValueError("positive static capacities required")
    cells = rows * columns
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @cumsum(%input: memref<{cells}xf32>, %output: memref<{cells}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {columns} : index
      %initial = arith.constant -0.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %columns : index
        %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {{
          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : memref<{cells}xf32>
          %next = arith.addf %acc, %x : f32
          memref.store %next, %output[%index] : memref<{cells}xf32>
          scf.yield %next : f32
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 2, "lower": 0, "upper": rows}],
                "buffers": [{"argument": 0, "alignment": 4, "readable": True, "writable": False,
                             "initialized": [{"start": ["view_offset", 0], "length": ["constant", cells * 4]}]},
                            {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[0, 1]]}
    witness = {"arguments": [{"allocation": 0, "extent": cells}, {"allocation": 1, "extent": cells}, {"integer": 0}],
               "allocations": [], "windows": []}
    for identity in (0, 1):
        size = cells * 4
        witness["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + 16, "live": True,
            "readable": identity == 0, "writable": identity == 1,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [0 if identity == 0 else 165]}},
                {"size": 16, "buffer": {"kind": "pattern", "bytes": [165]}}]}})
        witness["windows"].extend({"identity": identity, "start": start, "count": 16} for start in (0, size))
    return source, contract, witness


def small_caller(witness, values, rows):
    """Dense caller: input holds `values` then a 0xa5 guard; output starts as 0xa5 bytes."""
    caller = copy.deepcopy(witness)
    caller.pop("windows", None)
    caller["arguments"][-1]["integer"] = rows
    for identity, allocation in enumerate(caller["allocations"]):
        allocation.pop("buffer")
        if identity == 0:
            allocation["bytes"] = list(struct.pack('<%df' % len(values), *values) + bytes([165]) * 16)
        else:
            allocation["bytes"] = [165] * allocation["size"]
    return caller


def ordered_cumsum(values, rows, columns):
    """Independent NumPy oracle: one rounded FP32 addition per increasing column, carry from -0.0."""
    import numpy as np
    data = np.asarray(values, dtype='<f4').reshape(-1, columns)[:rows]
    result = np.empty_like(data)
    acc = np.full(rows, -0.0, dtype='<f4')
    with np.errstate(over='ignore', invalid='ignore', under='ignore'):
        for column in range(columns):
            np.add(acc, data[:, column], out=acc)
            result[:, column] = acc
    return result


def save_fixture(directory, shape=SMALL):
    source, contract, witness = fixture(*shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')
    return source, contract, witness


def pinned_problem():
    source = PACKAGE / 'upstream' / UPSTREAM
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/89_cumsum',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + source.name,
            'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'license': 'MIT', 'license_sha256': hashlib.sha256((PACKAGE / 'upstream/LICENSE').read_bytes()).hexdigest(),
            'evaluator_path': 'src/kernelbench/eval.py',
            'evaluator_sha256': hashlib.sha256((PACKAGE / 'upstream/eval.py').read_bytes()).hexdigest()},
        'benchmark': {'dtype': 'float32', 'shape': [ROWS, COLUMNS], 'scan_dimension': 1,
            'output_shape': [ROWS, COLUMNS], 'input_bytes': ROWS * COLUMNS * 4, 'output_bytes': ROWS * COLUMNS * 4},
        'numerical_contract': {'source': 'inclusive scan per row: carry starts at FP32 negative zero, one rounded FP32 addition per increasing column, each partial stored; no reassociation or fast-math',
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'The upstream Python operator does not specify a CUDA scan tree. Finite comparison to the actual pinned Model is separate from the KDSL exact source-refinement proof; no universal PyTorch implementation equivalence is claimed.'},
        'formal_scope': {'small_source_capacity': list(SMALL), 'full_fixture_generator': 'workload.fixture',
            'source': 'source.mlir', 'contract': 'contract.json', 'kernel_specific_production_proofs': False},
        'starting_revision': '33cab978'}


if __name__ == '__main__':
    save_fixture(PACKAGE, SMALL)
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
