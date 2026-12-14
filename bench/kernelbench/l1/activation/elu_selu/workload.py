"""Pinned ELU and SELU sources, callers and an independent strict FP32 trace.

Both problems use one flat elementwise loop over a contiguous FP32 view whose
loop bound is the caller's active element count. `x > 0` selects `x * scale`;
every other input, including signed zeros, negative values, negative infinity
and NaN, gives `(exp(x) - 1) * negcoef` with the declared
`fp32-exp-software/v2` exponential.

Two source forms compute the same values:

* `guarded` (the package source) evaluates the exponential only inside a
  readonly `scf.if` on `x <= 0 or NaN`; otherwise the conditional yields `x`
  and the final select discards it.
* `select` evaluates the exponential for every element and selects.
"""
from __future__ import annotations
import copy
import ctypes
import json
from pathlib import Path
import struct

import numpy as np

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
SMALL = 64
GUARD = 32
# Original-shape callers keep 4096-byte tail guards (#264 harness note).
FULL_GUARD = 4096
PROBLEMS = ('elu', 'selu')
FORMS = ('guarded', 'select')
# FP32 constants. ELU: alpha = scale = 1. SELU: scale and alpha rounded to FP32
# and negcoef = fl32(fl32(alpha) * fl32(scale)), as PyTorch's CUDA ELU kernel.
CONSTANTS = {
    'elu': {'scale': 0x3F800000, 'negcoef': 0x3F800000},
    'selu': {'scale': 0x3F867D5F, 'negcoef': 0x3FE10966},
}
SELU_ALPHA = 1.6732632423543772848170429916717
SELU_SCALE = 1.0507009873554804934193349852946
# Declared `fp32-exp-software/v2` Taylor coefficients, highest degree last.
COEFFICIENTS = (0x3F800000, 0x3F800000, 0x3F000000, 0x3E2AAAAB, 0x3D2AAAAB,
                0x3C088889, 0x3AB60B61, 0x39500D01, 0x37D00D01, 0x3638EF1D, 0x3493F27E)
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000,
              1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F000000, 0xBF000000,
              0x35800000, 0xB5800000, 0x357FFFFF, 0xB57FFFFF,
              0x35800001, 0xB5800001, 0x42D00000, 0xC2D00000,
              0x42CFFFFF, 0xC2CFFFFF, 0x42B20000, 0xC2B20000,
              0x42B1FFFF, 0xC2B1FFFF, 0x42B17217, 0xC2B17218,
              0xC2CE8ED0, 0x42CE8ED1, 0x40A00000, 0xC0A00000,
              0x41200000, 0xC1200000, 0x4B000000, 0xCB000000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x33800000, 0xB3800000,
              0x3E800000, 0x3F400000, 0x3DCCCCCD, 0x3F7FFFFE,
              0x3C23D70A, 0x3A83126F, 0x3F19999A, 0x3F333333,
              0x3EAAAAAB, 0xBEAAAAAB, 0x41A00000, 0xC1A00000,
              0x42000000, 0xC2000000, 0x3F666666, 0x3F59999A)

HEADER = '''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: memref<{capacity}xf32>, %output: memref<{capacity}xf32>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %fzero = arith.constant 0.0 : f32
      %fone = arith.constant 1.0 : f32
      %scale = arith.constant 0x{scale:08X} : f32
      %negcoef = arith.constant 0x{negcoef:08X} : f32
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<{capacity}xf32>
        %positive = arith.cmpf ogt, %x, %fzero : f32
'''
GUARDED_BODY = '''        %ordered_nonpositive = arith.cmpf ole, %x, %fzero : f32
        %unordered = arith.cmpf uno, %x, %x : f32
        %nonpositive = arith.ori %ordered_nonpositive, %unordered : i1
        %e = scf.if %nonpositive -> (f32) {{
          %exp = math.exp %x {{kcert.arithmetic = "fp32-exp-software/v2"}} : f32
          scf.yield %exp : f32
        }} else {{
          scf.yield %x : f32
        }}
'''
SELECT_BODY = '''        %e = math.exp %x {{kcert.arithmetic = "fp32-exp-software/v2"}} : f32
'''
FOOTER = '''        %expm1 = arith.subf %e, %fone : f32
        %negative = arith.mulf %expm1, %negcoef : f32
        %scaled = arith.mulf %x, %scale : f32
        %y = arith.select %positive, %scaled, %negative : f32
        memref.store %y, %output[%i] : memref<{capacity}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''
# Instruction paths in the unchanged sources: the element loop follows six
# constants, and the parallel rewrite inserts seven instructions before it.
SOURCE_LOOP = [6]
MAPPED_LOOP = [13]

_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def check_problem(problem):
    if problem not in PROBLEMS:
        raise ValueError('problem must be elu or selu')


def check_form(form):
    if form not in FORMS:
        raise ValueError('form must be guarded or select')


def source_text(problem, capacity=SMALL, form='guarded'):
    check_problem(problem)
    check_form(form)
    template = HEADER + (GUARDED_BODY if form == 'guarded' else SELECT_BODY) + FOOTER
    return template.format(name=problem, capacity=capacity, **CONSTANTS[problem]).encode()


def fixture_name(problem, form):
    return f'{problem}.mlir' if form == 'guarded' else f'{problem}_select.mlir'


def contract(capacity=SMALL):
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 2, 'lower': 0, 'upper': capacity}],
            'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0],
                                          'length': ['constant', capacity * 4]}]},
                        {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True,
                         'initialized': []}],
            'separations': [[0, 1]]}


def as_float(word):
    return np.array([word], dtype='<u4').view('<f4')[0]


def bits(value):
    return int(np.array([value], dtype='<f4').view('<u4')[0])


def fma(a, b, c):
    """Single-rounding fused multiply-add from the host C library."""
    return np.float32(_libm.fmaf(float(a), float(b), float(c)))


def software_exp(raw):
    """Independent trace of the declared `fp32-exp-software/v2` engine."""
    magnitude = raw & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return 0x7FC00000
    if magnitude <= 0x35800000:
        return 0x3F800000
    if raw >= 0x80000000 and magnitude >= 0x42D00000:
        return 0
    if raw < 0x80000000 and magnitude >= 0x42B20000:
        return 0x7F800000
    with np.errstate(all='ignore'):
        r = as_float(magnitude) * as_float(0x3C000000)
        value = as_float(COEFFICIENTS[-1])
        for coefficient in reversed(COEFFICIENTS[:-1]):
            value = fma(r, value, as_float(coefficient))
        for _ in range(6):
            value = value * value
        if raw >= 0x80000000:
            value = np.float32(1) / value
        return bits(value * value)


def reference_word(problem, raw):
    """Source trace, one nearest-even FP32 rounding per operation.

    `x > 0` selects `x * scale`. Otherwise the result is
    `(exp(x) - 1) * negcoef`. Arithmetic NaNs are returned canonically; the
    native relation compares output NaNs by class only.
    """
    check_problem(problem)
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    constants = CONSTANTS[problem]
    x = as_float(raw)
    with np.errstate(all='ignore'):
        if x > np.float32(0):
            y = x * as_float(constants['scale'])
        else:
            e = as_float(software_exp(raw))
            y = (e - np.float32(1)) * as_float(constants['negcoef'])
    word = bits(y)
    return 0x7FC00000 if word & 0x7FFFFFFF > 0x7F800000 else word


def compact_caller(capacity, active, guard=GUARD):
    """A pattern-filled caller for large capacities, with external guards."""
    if not 0 <= active <= capacity:
        raise ValueError('active count must fit the capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = struct.pack('<4f', -1.0, 0.5, -0.125, 0.25)
    for identity in (0, 1):
        base = 4096 + identity * (capacity * 4 + 2 * 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + guard, 'live': True, 'readable': identity == 0,
            'writable': identity == 1, 'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': {'kind': 'pattern',
                                                  'bytes': list(pattern) if identity == 0 else [0xA5]}},
                {'size': guard, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': guard} for i in (0, 1)]
    return caller


def small_witness(capacity=SMALL, words=None):
    if words is None:
        words = (list(EDGE_WORDS) * ((capacity + len(EDGE_WORDS) - 1) // len(EDGE_WORDS)))[:capacity]
    data = struct.pack('<' + str(capacity) + 'I', *words)
    allocations = []
    for identity in (0, 1):
        contents = data if identity == 0 else bytes([0xA5]) * (capacity * 4)
        allocations.append({'identity': identity, 'base': 4096 * (identity + 1),
                            'virtual_base': 4096 * (identity + 1),
                            'size': capacity * 4 + GUARD, 'live': True, 'readable': identity == 0,
                            'writable': identity == 1,
                            'bytes': list(contents) + [0xD0 + identity] * GUARD})
    return {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                          for i in (0, 1)] + [{'integer': capacity}], 'allocations': allocations}


def fixture(problem, capacity=SMALL, form='guarded'):
    """Source, contract and witness. The committed files are the small case."""
    source = source_text(problem, capacity, form)
    if capacity == SMALL:
        if (PACKAGE / fixture_name(problem, form)).read_bytes() != source:
            raise AssertionError(f'{fixture_name(problem, form)} differs from the generated source')
        witness = json.loads((PACKAGE / 'witness.json').read_text())
    else:
        witness = compact_caller(capacity, 0)
    return source, contract(capacity), witness


def expected_allocations(problem, caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                               *(reference_word(problem, word) for word in words))
    return result
