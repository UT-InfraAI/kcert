"""Pinned FP32 row scans (KernelBench level 1 #90-#93): strict serial sources, contracts, witnesses and oracles.

Every variant scans each row of a row-major [rows, columns] FP32 matrix with one rounded FP32 operation per
element, in a fixed column order, from a constant carry:

- `cumprod` (#90): inclusive product in increasing column order, carry 1.0;
- `reverse` (#91): inclusive sum in decreasing column order, carry -0.0;
- `exclusive` (#92): output column 0 is +0.0 and column j > 0 is the inclusive sum of columns 0..j-1, carry -0.0;
- `masked` (#93): inclusive sum of `x * float(mask)` in increasing column order, carry -0.0. The boolean
  mask is passed as its own storage (one byte per element, 0 or 1), read as little-endian 32-bit words:
  the source loads word `index / 4` and converts byte `index % 4`.
"""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

ROWS, COLUMNS = 32768, 32768
PACKAGE = Path(__file__).resolve().parent
SMALL = (3, 5)
NEGATIVE_ZERO, ONE = '-0.0', '1.0'

VARIANTS = {
    'cumprod': {'upstream': '90_cumprod.py', 'problem': 'kernelbench/level1/90_cumprod', 'function': 'cumprod'},
    'reverse': {'upstream': '91_cumsum_reverse.py', 'problem': 'kernelbench/level1/91_cumsum_reverse', 'function': 'cumsum_reverse'},
    'exclusive': {'upstream': '92_cumsum_exclusive.py', 'problem': 'kernelbench/level1/92_cumsum_exclusive', 'function': 'cumsum_exclusive'},
    'masked': {'upstream': '93_masked_cumsum.py', 'problem': 'kernelbench/level1/93_masked_cumsum', 'function': 'masked_cumsum'},
}


def _column_body(variant, cells, columns):
    f = f'memref<{cells}xf32>'
    if variant == 'cumprod':
        return f'''          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : {f}
          %next = arith.mulf %acc, %x : f32
          memref.store %next, %output[%index] : {f}
          scf.yield %next : f32'''
    if variant == 'reverse':
        # C-1-column, written as ((column+1)*(C-1)) mod C: public admission has no index subtraction rule.
        return f'''          %final = arith.constant {columns - 1} : index
          %succ = arith.addi %column, %one : index
          %scaled = arith.muli %succ, %final : index
          %flipped = arith.remui %scaled, %columns : index
          %index = arith.addi %base, %flipped : index
          %x = memref.load %input[%index] : {f}
          %next = arith.addf %acc, %x : f32
          memref.store %next, %output[%index] : {f}
          scf.yield %next : f32'''
    if variant == 'exclusive':
        return f'''          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : {f}
          memref.store %acc, %output[%index] : {f}
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32'''
    if variant == 'masked':
        w = f'memref<{cells // 4}xi32>'
        return f'''          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : {f}
          %four = arith.constant 4 : index
          %word_index = arith.divui %index, %four : index
          %lane = arith.remui %index, %four : index
          %word = memref.load %mask[%word_index] : {w}
          %eight = arith.constant 8 : index
          %shift_index = arith.muli %lane, %eight : index
          %shift = arith.index_castui %shift_index : index to i32
          %shifted = arith.shrui %word, %shift : i32
          %byte_mask = arith.constant 255 : i32
          %byte = arith.andi %shifted, %byte_mask : i32
          %w = arith.uitofp %byte : i32 to f32
          %y = arith.mulf %x, %w : f32
          %next = arith.addf %acc, %y : f32
          memref.store %next, %output[%index] : {f}
          scf.yield %next : f32'''
    raise ValueError(variant)


def source_text(variant, rows=SMALL[0], columns=SMALL[1]):
    if min(rows, columns) < 1:
        raise ValueError("positive static capacities required")
    cells = rows * columns
    f = f'memref<{cells}xf32>'
    if variant == 'masked' and cells % 4:
        raise ValueError('the masked source reads the mask as 32-bit words: rows*columns must be a multiple of 4')
    parameters = f'%input: {f}, %output: {f}, %rows: index' + (f', %mask: memref<{cells // 4}xi32>' if variant == 'masked' else '')
    initial = ONE if variant == 'cumprod' else '0.0' if variant == 'exclusive' else NEGATIVE_ZERO
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{VARIANTS[variant]['function']}({parameters}) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {columns} : index
      %initial = arith.constant {initial} : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %columns : index
        %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {{
{_column_body(variant, cells, columns)}
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def fixture(variant, rows=SMALL[0], columns=SMALL[1]):
    """Compact witness with zero active rows; the contract allows every row count up to capacity."""
    source = source_text(variant, rows, columns)
    cells = rows * columns
    masked = variant == 'masked'
    buffers = [{"argument": 0, "alignment": 4, "readable": True, "writable": False,
                "initialized": [{"start": ["view_offset", 0], "length": ["constant", cells * 4]}]},
               {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []}]
    if masked:
        buffers.append({"argument": 3, "alignment": 4, "readable": True, "writable": False,
                        "initialized": [{"start": ["view_offset", 3], "length": ["constant", cells]}]})
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": 2, "lower": 0, "upper": rows}],
                "buffers": buffers,
                "separations": [[0, 1], [1, 3]] if masked else [[0, 1]]}
    # Allocations: input, output and, for the masked source, the mask's bytes.
    widths = [4, 4, 1] if masked else [4, 4]
    arguments = [{"allocation": 0, "extent": cells}, {"allocation": 1, "extent": cells}, {"integer": 0}]
    if masked:
        arguments.append({"allocation": 2, "extent": cells // 4})
    witness = {"arguments": arguments, "allocations": [], "windows": []}
    for identity, width in enumerate(widths):
        size = cells * width
        output = identity == 1
        witness["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + 16, "live": True,
            "readable": not output, "writable": output,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [165 if output else 0]}},
                {"size": 16, "buffer": {"kind": "pattern", "bytes": [165]}}]}})
        witness["windows"].extend({"identity": identity, "start": start, "count": 16} for start in (0, size))
    return source, contract, witness


def small_caller(witness, values, rows, mask=None):
    """Dense caller: inputs hold their values then a 0xa5 guard; the output starts as 0xa5 bytes."""
    caller = copy.deepcopy(witness)
    caller.pop("windows", None)
    caller["arguments"][2]["integer"] = rows
    payloads = {0: struct.pack('<%df' % len(values), *values)}
    if mask is not None:
        payloads[2] = bytes(int(m) for m in mask)
    for identity, allocation in enumerate(caller["allocations"]):
        allocation.pop("buffer")
        if identity in payloads:
            allocation["bytes"] = list(payloads[identity] + bytes([165]) * 16)
        else:
            allocation["bytes"] = [165] * allocation["size"]
    return caller


def ordered_scan(variant, values, rows, columns, mask=None):
    """Independent NumPy oracle: one rounded FP32 operation per element in the variant's column order."""
    import numpy as np
    data = np.asarray(values, dtype='<f4').reshape(-1, columns)[:rows]
    result = np.empty_like(data)
    with np.errstate(over='ignore', invalid='ignore', under='ignore'):
        if variant == 'cumprod':
            acc = np.full(rows, 1.0, dtype='<f4')
            for column in range(columns):
                np.multiply(acc, data[:, column], out=acc); result[:, column] = acc
        elif variant == 'reverse':
            acc = np.full(rows, -0.0, dtype='<f4')
            for column in reversed(range(columns)):
                np.add(acc, data[:, column], out=acc); result[:, column] = acc
        elif variant == 'exclusive':
            acc = np.full(rows, 0.0, dtype='<f4')
            for column in range(columns):
                result[:, column] = acc; np.add(acc, data[:, column], out=acc)
        elif variant == 'masked':
            weights = np.asarray(mask, dtype=np.uint8).reshape(-1, columns)[:rows].astype('<f4')
            acc = np.full(rows, -0.0, dtype='<f4')
            for column in range(columns):
                np.add(acc, np.multiply(data[:, column], weights[:, column]), out=acc); result[:, column] = acc
        else:
            raise ValueError(variant)
    return result


def save_fixture(variant, directory, shape=SMALL):
    if variant == 'masked':
        shape = (shape[0], 4)
    source, contract, witness = fixture(variant, *shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')
    return source, contract, witness


NUMERICS = {
    'cumprod': 'inclusive product per row: carry starts at FP32 1.0, one rounded FP32 multiplication per increasing column, each partial stored',
    'reverse': 'inclusive sum per row in decreasing column order: carry starts at FP32 negative zero, one rounded FP32 addition per element from the last column down, each partial stored',
    'exclusive': 'exclusive sum per row: column 0 stores +0.0; column j>0 stores the carry after j rounded FP32 additions of columns 0..j-1 from a +0.0 carry',
    'masked': 'inclusive sum per row of x*uitofp(mask): one rounded FP32 multiplication by 0.0 or 1.0 and one rounded FP32 addition per increasing column from a negative-zero carry, each partial stored',
}
REPOSITORY = 'https://' + 'github.com/ScalingIntelligence/KernelBench'


def pinned_problems():
    def digest(name):
        return hashlib.sha256((PACKAGE / 'upstream' / name).read_bytes()).hexdigest()
    problems = {}
    for variant, info in VARIANTS.items():
        problems[variant] = {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': info['problem'],
            'upstream': {'repository': REPOSITORY,
                'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
                'source_path': 'KernelBench/level1/' + info['upstream'], 'source_sha256': digest(info['upstream']),
                'license': 'MIT', 'license_sha256': digest('LICENSE'),
                'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest('eval.py')},
            'benchmark': {'dtype': 'float32', 'shape': [ROWS, COLUMNS], 'scan_dimension': 1, 'output_shape': [ROWS, COLUMNS],
                'input_bytes': ROWS * COLUMNS * (5 if variant == 'masked' else 4), 'output_bytes': ROWS * COLUMNS * 4},
            'numerical_contract': {'source': NUMERICS[variant],
                'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
                'boundary': 'The upstream Python operator does not specify a CUDA scan order. Finite comparison to the actual pinned Model is separate from the KDSL exact source-refinement proof; no universal PyTorch implementation equivalence is claimed.'},
            'formal_scope': {'small_source_capacity': list(SMALL), 'full_fixture_generator': 'workload.fixture',
                'source': f'fixtures/{variant}/source.mlir', 'contract': f'fixtures/{variant}/contract.json',
                'kernel_specific_production_proofs': False},
            'starting_revision': 'af174825'}
    return problems


if __name__ == '__main__':
    for variant in VARIANTS:
        save_fixture(variant, PACKAGE / 'fixtures' / variant)
    (PACKAGE / 'problems.json').write_text(json.dumps(pinned_problems(), indent=2) + '\n')
