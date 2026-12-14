"""Pinned GELU source, callers and an independent strict FP32 trace (#398).

KernelBench Level 1 #26 computes `torch.nn.functional.gelu(x)` with the
default `approximate='none'`. PyTorch's CUDA kernel evaluates, in FP32,

    x * 0.5 * (1 + erf(x * kAlpha)),   kAlpha = fl32(M_SQRT1_2) = 0x3F3504F3,

left to right: `(x * 0.5) * (1 + erf(x * kAlpha))`. The source uses the same
constants and order, with the declared `fp32-erf-approx/v1` error function.
One flat elementwise loop runs over a contiguous FP32 view whose loop bound is
the caller's active element count.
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
HALF, ONE, ALPHA = 0x3F000000, 0x3F800000, 0x3F3504F3
CANONICAL_NAN = 0x7FC00000
# The declared erf graph (spec/ir/FloatingErfSoftware.v), lowest degree first.
SMALL_COEFFICIENTS = (0x3E0375D4, 0xBEC0939F, 0x3DE7167C, 0xBCDBFC87, 0x3BAA02D9, 0xBA51FB80, 0x38A4B519)
LARGE_COEFFICIENTS = (0xB9D55C4C, 0x3B0EBFF4, 0xBBB271A3, 0x3C08D5A2, 0xBC0D462B, 0x3BC8308C, 0xBB3753BA,
                      0x3A12D147, 0x398784B3, 0xB98DC439, 0x38AA6850, 0x3794533B, 0xB7844584, 0x3508B914,
                      0x35708DFD)
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000,
              1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F000000, 0xBF000000,
              0x3FB504F3, 0xBFB504F3, 0x3FB504F4, 0xBFB504F4,   # |z| at the small/large switch
              0x40B504F3, 0xC0B504F3, 0x40B504F4, 0xC0B504F4,   # |z| at the saturation threshold 4
              0x40000000, 0xC0000000, 0x40400000, 0xC0400000,
              0x40A00000, 0xC0A00000, 0x41200000, 0xC1200000,
              0x41A00000, 0xC1A00000, 0x4B000000, 0xCB000000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x33800000, 0xB3800000,
              0x3E800000, 0x3F400000, 0x3DCCCCCD, 0x3F7FFFFE,
              0x3C23D70A, 0x3A83126F, 0x3F19999A, 0x3F333333,
              0x3EAAAAAB, 0xBEAAAAAB, 0x3F666666, 0x3F59999A,
              0x40200000, 0xC0200000, 0x3FC00000, 0xBFC00000,
              0x00000123, 0x80000123, 0x0C000000, 0x8C000000)

SOURCE = '''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @gelu(%input: memref<{capacity}xf32>, %output: memref<{capacity}xf32>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %half = arith.constant 0x3F000000 : f32
      %fone = arith.constant 0x3F800000 : f32
      %alpha = arith.constant 0x3F3504F3 : f32
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<{capacity}xf32>
        %z = arith.mulf %x, %alpha : f32
        %e = math.erf %z {{kcert.arithmetic = "fp32-erf-approx/v1"}} : f32
        %h = arith.mulf %x, %half : f32
        %w = arith.addf %fone, %e : f32
        %y = arith.mulf %h, %w : f32
        memref.store %y, %output[%i] : memref<{capacity}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''
# Instruction paths: the element loop follows five constants, and the
# parallel rewrite inserts seven instructions before it.
SOURCE_LOOP = [5]
MAPPED_LOOP = [12]

_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def source_text(capacity=SMALL):
    return SOURCE.format(capacity=capacity).encode()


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
    return np.array([word & 0xFFFFFFFF], dtype='<u4').view('<f4')[0]


def bits(value):
    return int(np.array([value], dtype='<f4').view('<u4')[0])


def fma(a, b, c):
    """Single-rounding fused multiply-add from the host C library."""
    return np.float32(_libm.fmaf(float(a), float(b), float(c)))


def erf_word(raw):
    """Independent trace of the declared `fp32-erf-approx/v1` graph."""
    magnitude = raw & 0x7FFFFFFF
    with np.errstate(all='ignore'):
        if magnitude < 0x3F800000:
            x = as_float(raw)
            s = x * x
            p = as_float(SMALL_COEFFICIENTS[-1])
            for coefficient in reversed(SMALL_COEFFICIENTS[:-1]):
                p = fma(p, s, as_float(coefficient))
            return bits(fma(p, x, x))
        if magnitude > 0x7F800000:
            return CANONICAL_NAN
        if magnitude >= 0x40800000:
            unsigned = 0x3F800000
        else:
            v = as_float(magnitude) + np.float32(-2.5)
            q = as_float(LARGE_COEFFICIENTS[-1])
            for coefficient in reversed(LARGE_COEFFICIENTS[:-1]):
                q = fma(q, v, as_float(coefficient))
            unsigned = bits(q + np.float32(1.0))
        return (unsigned + (raw & 0x80000000)) & 0xFFFFFFFF


def reference_word(raw):
    """Source trace, one nearest-even FP32 rounding per operation. Arithmetic
    NaNs are returned canonically; the native relation compares output NaNs by
    class only."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    x = as_float(raw)
    with np.errstate(all='ignore'):
        z = x * as_float(ALPHA)
        e = as_float(erf_word(bits(z)))
        y = (x * as_float(HALF)) * (as_float(ONE) + e)
    word = bits(y)
    return CANONICAL_NAN if word & 0x7FFFFFFF > 0x7F800000 else word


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


def fixture(capacity=SMALL):
    """Source, contract and witness. The committed files are the small case."""
    source = source_text(capacity)
    if capacity == SMALL:
        if (PACKAGE / 'gelu.mlir').read_bytes() != source:
            raise AssertionError('gelu.mlir differs from the generated source')
        witness = json.loads((PACKAGE / 'witness.json').read_text())
    else:
        witness = compact_caller(capacity, 0)
    return source, contract(capacity), witness


def expected_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I', *(reference_word(word) for word in words))
    return result
