"""Pinned matrix/scalar workload, caller generators and independent bit oracle."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (65536, 16384)
FULL = SHAPE[0] * SHAPE[1]
SCALAR_BITS = 0x4048F5C3  # nearest-even FP32 conversion of Python 3.14
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000, 1, 0x80000001,
              0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
              0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345,
              0x3F000000, 0xBF000000, 0x3EAAAAAB, 0xBEAAAAAB)


def source(capacity=64):
    if type(capacity) is not int or not 1 <= capacity <= FULL:
        raise ValueError('capacity must be a positive prefix of the pinned capacity')
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @matrix_scalar(%input: memref<{capacity}xf32>, %scalar: memref<1xf32>, %output: memref<{capacity}xf32>, %n: index) kernel {{
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {{
        %x = memref.load %input[%i] : memref<{capacity}xf32>
        %s = memref.load %scalar[%lower] : memref<1xf32>
        %product = arith.mulf %x, %s : f32
        memref.store %product, %output[%i] : memref<{capacity}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def fold_source(capacity=64):
    """Equivalent serial output-fold form for the existing independent-fold pass."""
    text = source(capacity).decode()
    text = text.replace('      scf.for %i',
                        '      %zero = arith.constant 0.0 : f32\n      scf.for %i')
    begin = text.index('        %x =')
    end = text.index('\n      }', begin)
    text = text[:begin] + f'''        %result = scf.for %lane = %lower to %step step %step iter_args(%acc = %zero) -> (f32) {{
          %x = memref.load %input[%i] : memref<{capacity}xf32>
          %s = memref.load %scalar[%lane] : memref<1xf32>
          %product = arith.mulf %x, %s : f32
          scf.yield %product : f32
        }}
        memref.store %result, %output[%i] : memref<{capacity}xf32>''' + text[end:]
    return text.encode()


def contract(capacity=64):
    source(capacity)  # Apply the same capacity validation to the caller schema.
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 3, 'lower': 0, 'upper': capacity}],
            'buffers': [{'argument': i, 'alignment': 4, 'readable': i != 2,
                         'writable': i == 2,
                         'initialized': [] if i == 2 else [
                             {'start': ['view_offset', i],
                              'length': ['constant', 4 if i == 1 else 4 * capacity]}]}
                        for i in range(3)],
            'separations': [[0, 2], [1, 2]]}


def dense_caller(capacity=64, active=None, *, scalar_bits=SCALAR_BITS,
                 words=EDGE_WORDS, residue=0, alias_inputs=False):
    if type(capacity) is not int or not 1 <= capacity <= 4096:
        raise ValueError('dense callers are small fixtures only')
    active = capacity if active is None else active
    if type(active) is not int or not 0 <= active <= capacity:
        raise ValueError('active count must fit the original capacity')
    if residue not in (0, 4, 8, 12) or not words:
        raise ValueError('use a supported aligned pointer residue and nonempty pattern')
    inputs = struct.pack('<' + str(capacity) + 'I',
                         *(words[i % len(words)] for i in range(capacity)))
    values = [inputs, struct.pack('<I', scalar_bits), bytes([0xA5]) * (4 * capacity)]
    allocations = [{'identity': i, 'base': 4096 + i * 1048576 + residue,
                    'virtual_base': 4096 + i * 1048576 + residue,
                    'size': len(value) + 32,
                    'live': True, 'readable': i != 2, 'writable': i == 2,
                    'bytes': list(value + bytes([0xD0 + i]) * 32)}
                   for i, value in enumerate(values)]
    args = [{'allocation': i, 'offset': 0, 'extent': 1 if i == 1 else capacity,
             'stride': 1} for i in range(3)] + [{'integer': active}]
    if alias_inputs:
        args[1]['allocation'] = 0
    return {'arguments': args, 'allocations': allocations}


def compact_caller(capacity=FULL, active=0):
    source(capacity)
    if type(active) is not int or not 0 <= active <= capacity:
        raise ValueError('active count must fit the original capacity')
    sizes = (4 * capacity, 4, 4 * capacity)
    patterns = (list(struct.pack('<f', 0.25)), list(struct.pack('<I', SCALAR_BITS)), [0xA5])
    args = [{'allocation': i, 'offset': 0, 'extent': 1 if i == 1 else capacity,
             'stride': 1} for i in range(3)] + [{'integer': active}]
    allocations = []
    for i, (size, pattern) in enumerate(zip(sizes, patterns)):
        base = 4096 + i * (4 * capacity + 4096)
        allocations.append({'identity': i, 'base': base, 'virtual_base': base,
                            'live': True, 'readable': i != 2, 'writable': i == 2,
                            'size': size + 32,
                            'buffer': {'kind': 'segments', 'segments': [
                                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': pattern}},
                                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + i]}}]}})
    windows = [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(sizes)]
    windows += [{'identity': i, 'start': size, 'count': 32} for i, size in enumerate(sizes)]
    return {'arguments': args, 'allocations': allocations, 'windows': windows}


def fixture(capacity=64):
    return source(capacity), contract(capacity), (dense_caller(capacity) if capacity <= 4096
                                                 else compact_caller(capacity))


def reference_word(left, right):
    """One FP32 product, canonical modeled NaNs and nearest-even rounding.

    A finite FP32 product has at most 48 significant bits and fits binary64
    exactly. Packing once into FP32 supplies the sole finite rounding step.
    """
    def nan(raw):
        return raw & 0x7F800000 == 0x7F800000 and raw & 0x007FFFFF != 0

    a, b = left & 0x7FFFFFFF, right & 0x7FFFFFFF
    if nan(left) or nan(right) or (a == 0 and b == 0x7F800000) or (b == 0 and a == 0x7F800000):
        return 0x7FC00000
    negative = (left ^ right) & 0x80000000
    if a == 0x7F800000 or b == 0x7F800000:
        return negative | 0x7F800000
    value = struct.unpack('<f', struct.pack('<I', left))[0]
    scale = struct.unpack('<f', struct.pack('<I', right))[0]
    try:
        return struct.unpack('<I', struct.pack('<f', value * scale))[0]
    except OverflowError:
        return negative | 0x7F800000


def expected_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    by_id = {a['identity']: a for a in result}
    input_arg, scalar_arg, output_arg, count_arg = caller['arguments']
    if any(a['offset'] != 0 for a in (input_arg, scalar_arg, output_arg)):
        raise ValueError('this dense fixture oracle requires zero view offsets')
    raw = by_id[input_arg['allocation']]['bytes']
    scale = int.from_bytes(bytes(by_id[scalar_arg['allocation']]['bytes'][:4]), 'little')
    active = count_arg['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(raw[:4 * active]))
    by_id[output_arg['allocation']]['bytes'][:4 * active] = list(struct.pack(
        '<' + str(active) + 'I', *(reference_word(word, scale) for word in words)))
    return result


def save_fixture(output, capacity=64, *, fold=False):
    output.mkdir(parents=True, exist_ok=True)
    text, schema, witness = fixture(capacity)
    if fold:
        text = fold_source(capacity)
    (output / 'source.mlir').write_bytes(text)
    for name, data in [('contract', schema), ('witness', witness)]:
        (output / (name + '.json')).write_text(json.dumps(data, indent=2) + '\n')
    return text, schema, witness
