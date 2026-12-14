"""Pinned Softplus source, callers and an independent strict FP32 trace.

`torch.nn.functional.softplus(x)` with its defaults (beta = 1, threshold = 20).
PyTorch's CUDA kernel computes `(x * beta) > threshold ? x : log1p(exp(x * beta)) / beta`.
With beta = 1 both the scaling and the division are exact, so the source is

    y = x > 20 ? x : log1p(exp(x))

for every FP32 input, with the declared `fp32-exp-approx/v1` exponential and
the declared `fp32-log1p-approx/v1` logarithm. NaN fails `x > 20` and takes
the logarithm side, as in PyTorch. The select evaluates both sides; the
discarded side is always a finite value or an infinity, never a trap.

The source is one flat elementwise loop over a contiguous FP32 view whose
loop bound is the caller's active element count. Nothing depends on the
benchmark's `[0, 1)` input range.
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
THRESHOLD = 0x41A00000  # 20.0
# Declared fp32-exp-approx/v1: Horner coefficients, highest degree first.
EXP_COEFFICIENTS = (0x3AB60B61, 0x3C088889, 0x3D2AAAAB, 0x3E2AAAAB, 0x3F000000, 0x3F800000, 0x3F800000)
LOG2E, NEG_LN2, SHIFTER, NEG_SHIFTER = 0x3FB8AA3B, 0xBF317218, 0x4B400000, 0xCB400000
# Declared fp32-log1p-approx/v1: Q(f) = c0 + ... + c7 f^7, kernel f + f^2 Q(f).
LOG_KERNEL = (0xBEFFFFFB, 0x3EAAAB75, 0xBE800303, 0x3E4C6BFA, 0xBE298F6B, 0x3E18882B, 0xBE13457E, 0x3DB60889)
LN2 = 0x3F317218
SPLIT = 0x3F3504F3
# Boundary words: zeros, threshold neighbours, exponential under/overflow
# limits, subnormals, infinities, NaNs and the benchmark's [0, 1) range.
EDGE_WORDS = (0x00000000, 0x80000000, 0x3F800000, 0xBF800000,
              0x41A00000, 0x41A00001, 0x419FFFFF, 0xC1A00000,
              0x41A00002, 0x419FFFFE, 0x41A80000, 0x41980000,
              0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345,
              0xC2AE0000, 0xC2AE0001, 0xC2ADFFFF, 0xC2CE8ED0,
              0x42B17218, 0x42B17217, 0x42B20000, 0x42B00000,
              0x33800000, 0xB3800000, 0x33000000, 0xB3000000,
              0x3F7FFFFF, 0x3F000000, 0x3E800000, 0x3DCCCCCD,
              0x3F7FFFFE, 0x34000000, 0x3F19999A, 0x3F59999A,
              0xBF000000, 0xC0000000, 0xC0A00000, 0xC1200000,
              0xC1F00000, 0xC2000000, 0xC2800000, 0x40000000,
              0x40A00000, 0x41200000, 0x41F00000, 0x42000000,
              0x4B000000, 0xCB000000, 0x3EAAAAAB, 0xBEAAAAAB)

HEADER = '''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @softplus(%input: memref<{capacity}xf32>, %output: memref<{capacity}xf32>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %threshold = arith.constant 2.000000e+01 : f32
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<{capacity}xf32>
        %large = arith.cmpf ogt, %x, %threshold : f32
        %e = math.exp %x {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
        %l = math.log1p %e {{kcert.arithmetic = "fp32-log1p-approx/v1"}} : f32
        %y = arith.select %large, %x, %l : f32
        memref.store %y, %output[%i] : memref<{capacity}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''
# Instruction paths in the unchanged source: the element loop follows three
# constants, and the parallel rewrite inserts seven instructions before it.
SOURCE_LOOP = [3]
MAPPED_LOOP = [10]

_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


# Hardware source (#360 with #370/#373): fp32-exp-hw/v1, then a branch on the
# computed exponential E. E > 2^-5 takes the hardware logarithm of RN(1 + E);
# otherwise the strict cubic E (1 + E (-1/2 + E c3)) with c3 = RN(1/3). The
# selects evaluate both sides; neither can trap.
SMALL_LIMIT = 0x3D000000  # 2^-5
THIRD = 0x3EAAAAAB        # RN(1/3)
MINUS_HALF = 0xBF000000
UNIT = 0x3F800000
HW_HEADER = '''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @softplus(%input: memref<{capacity}xf32>, %output: memref<{capacity}xf32>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %threshold = arith.constant 2.000000e+01 : f32
      %limit = arith.constant 3.125000e-02 : f32
      %unit = arith.constant 1.000000e+00 : f32
      %minus_half = arith.constant -5.000000e-01 : f32
      %third = arith.constant 0.333333343 : f32
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<{capacity}xf32>
        %large = arith.cmpf ogt, %x, %threshold : f32
        %e = math.exp %x {{kcert.arithmetic = "fp32-exp-hw/v1"}} : f32
        %d = arith.addf %unit, %e : f32
        %l = math.log %d {{kcert.arithmetic = "fp32-log-hw/v1"}} : f32
        %q1 = arith.mulf %e, %third : f32
        %q2 = arith.addf %q1, %minus_half : f32
        %q3 = arith.mulf %e, %q2 : f32
        %q4 = arith.addf %unit, %q3 : f32
        %s = arith.mulf %e, %q4 : f32
        %moderate = arith.cmpf ogt, %e, %limit : f32
        %z = arith.select %moderate, %l, %s : f32
        %y = arith.select %large, %x, %z : f32
        memref.store %y, %output[%i] : memref<{capacity}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''
SOURCE_LOOP_HW = [7]
MAPPED_LOOP_HW = [14]
# Threshold band around E = 2^-5: x0 = 0xC05DCE9E (about ln 2^-5) gives the
# witness E = 2^-5 exactly; the offsets reach about +-24 exponential ulps, the
# declared allowance there, so device lanes can take either branch.
LIMIT_X = 0xC05DCE9E
LIMIT_BAND = tuple(LIMIT_X + d for d in (-24, -12, -6, -3, -1, 0, 1, 2, 4, 8, 14, 24))
_KEPT = tuple(w for w in EDGE_WORDS if w not in (
    0x41A80000, 0x41980000, 0x4B000000, 0xCB000000, 0x3EAAAAAB, 0xBEAAAAAB,
    0x40A00000, 0x41200000, 0x40000000, 0x3F19999A, 0x3F59999A, 0x3F7FFFFE))
# Interleave the band with the first kept words so every vector group mixes branches.
HW_EDGE_WORDS = tuple(v for pair in zip(_KEPT[:12], LIMIT_BAND) for v in pair) + _KEPT[12:]
assert len(HW_EDGE_WORDS) == SMALL and len(set(HW_EDGE_WORDS)) == SMALL


def source_text(capacity=SMALL, profile='approx'):
    return (HW_HEADER if profile == 'hw' else HEADER).format(capacity=capacity).encode()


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


def is_nan(word):
    return word & 0x7FFFFFFF > 0x7F800000


def software_exp(raw):
    """Independent trace of the declared `fp32-exp-approx/v1` graph."""
    if is_nan(raw):
        return 0x7FC00000
    if raw > 0xC2AE0000:          # x < -87, including -inf
        return 0
    if 0x42B17218 <= raw < 0x80000000:  # x >= 88.72283935546875, including +inf
        return 0x7F800000
    x = as_float(raw)
    with np.errstate(all='ignore'):
        shifter = fma(x, as_float(LOG2E), as_float(SHIFTER))
        k = shifter + as_float(NEG_SHIFTER)
        r = fma(k, as_float(NEG_LN2), x)
        p = as_float(EXP_COEFFICIENTS[0])
        for c in EXP_COEFFICIENTS[1:]:
            p = fma(p, r, as_float(c))
    return (bits(p) + ((bits(shifter) << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _signed(word):
    return word - (1 << 32) if word >= 1 << 31 else word


def software_log1p(raw):
    """Independent trace of the declared `fp32-log1p-approx/v1` graph."""
    if raw == 0x80000000:
        return raw
    if is_nan(raw) or raw > 0xBF800000:   # NaN or x < -1, including -inf
        return 0x7FC00000
    if raw == 0xBF800000:
        return 0xFF800000
    if raw == 0x7F800000:
        return 0x7F800000
    with np.errstate(all='ignore'):
        x = as_float(raw)
        u = bits(x + np.float32(1.0))
        exponent = _signed((u - SPLIT) & 0xFFFFFFFF) >> 23
        mantissa = (u - ((exponent << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF
        e = as_float((exponent + 0x4B400000) & 0xFFFFFFFF) + np.float32(-12582912.0)
        f = x if exponent == 0 else as_float(mantissa) + np.float32(-1.0)
        s = f * f
        q = as_float(LOG_KERNEL[-1])
        for c in reversed(LOG_KERNEL[:-1]):
            q = fma(q, f, as_float(c))
        p = fma(q, s, f)
        return bits(fma(e, as_float(LN2), p))


def reference_word(raw):
    """Source trace: `x > 20 ? x : log1p(exp(x))`, canonical arithmetic NaNs.

    A NaN input fails the comparison and the declared graphs return the
    canonical NaN; the native relation compares output NaNs by class only.
    """
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if not is_nan(raw) and as_float(raw) > as_float(THRESHOLD):
        return raw
    word = software_log1p(software_exp(raw))
    return 0x7FC00000 if is_nan(word) else word


def compact_caller(capacity, active, guard=GUARD):
    """A pattern-filled caller for large capacities, with external guards."""
    if not 0 <= active <= capacity:
        raise ValueError('active count must fit the capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = struct.pack('<4f', -1.0, 0.5, -0.125, 25.0)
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


FILES = {'approx': ('softplus.mlir', 'witness.json'), 'hw': ('softplus_hw.mlir', 'witness_hw.json')}


def fixture(capacity=SMALL, profile='approx'):
    """Source, contract and witness. The committed files are the small case."""
    source = source_text(capacity, profile)
    source_name, witness_name = FILES[profile]
    if capacity == SMALL:
        if (PACKAGE / source_name).read_bytes() != source:
            raise AssertionError(f'{source_name} differs from the generated source')
        witness = json.loads((PACKAGE / witness_name).read_text())
    else:
        witness = compact_caller(capacity, 0)
    return source, contract(capacity), witness


def loops(profile='approx'):
    """(source loop, mapped loop) instruction paths of the profile's source."""
    return (SOURCE_LOOP_HW, MAPPED_LOOP_HW) if profile == 'hw' else (SOURCE_LOOP, MAPPED_LOOP)


def expected_allocations(caller, profile='approx'):
    trace = hardware_reference_word if profile == 'hw' else reference_word
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                               *(trace(word) for word in words))
    return result


def _hw_fixtures():
    """The shared #370/#373 exact references, independent of the compiler."""
    from bench.common.fp32_fixtures import fp32_hw_approx_fixtures
    return fp32_hw_approx_fixtures


def add_rn(a, b):
    with np.errstate(all='ignore'):
        return bits(np.float32(as_float(a)) + np.float32(as_float(b)))


def small_side(e):
    """The strict cubic E (1 + E (-1/2 + E c3)) in source order."""
    h = _hw_fixtures()
    q2 = add_rn(h.mul_rn(e, THIRD), MINUS_HALF)
    return h.mul_rn(e, add_rn(UNIT, h.mul_rn(e, q2)))


def moderate(e):
    return not is_nan(e) and as_float(e) > as_float(SMALL_LIMIT)


def hardware_reference_word(raw):
    """Model of the hardware source: the source semantics with hw_ex2 and hw_lg2
    realized by the consistency witnesses (nearest FP32 2^t and log2 a), as in the
    extracted CPU model. NaN results are canonical."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if is_nan(raw):
        return 0x7FC00000
    if as_float(raw) > as_float(THRESHOLD):
        return raw
    h = _hw_fixtures()
    e = h.exp_reference(raw)
    word = h.log_reference(add_rn(UNIT, e)) if moderate(e) else small_side(e)
    return 0x7FC00000 if is_nan(word) else word


# Declared whole-expression policy of the hardware source (README): for finite x,
# |Y - y*| <= 2^-15 y* + 2^-120 with y* = ln(1 + e^x).
POLICY_RELATIVE_LOG2 = -15
POLICY_ABSOLUTE_LOG2 = -120


def policy_ratio(raw, result):
    """|Y - y*| / (2^-15 y* + 2^-120) for finite words, with an 80-digit y*."""
    import decimal
    h = _hw_fixtures()
    with decimal.localcontext() as context:
        context.prec = 80
        D = decimal.Decimal
        q = h.exact(raw)
        x = D(q.numerator) / D(q.denominator)
        star = x if x > 1000 else D(0) if x < -1000 else (1 + x.exp()).ln()
        r = h.exact(result)
        error = abs(D(r.numerator) / D(r.denominator) - star)
        return error / (D(2) ** POLICY_RELATIVE_LOG2 * star + D(2) ** POLICY_ABSOLUTE_LOG2)


def hardware_policy_holds(raw, result):
    """The declared policy: NaN gives a NaN, +inf gives +inf, -inf gives +0, and every
    finite x gives a finite Y with |Y - y*| <= 2^-15 y* + 2^-120."""
    if is_nan(raw):
        return is_nan(result)
    if raw == 0x7F800000:
        return result == 0x7F800000
    if raw == 0xFF800000:
        return result == 0
    if (result >> 23) & 0xFF == 0xFF:
        return False
    return policy_ratio(raw, result) <= 1


if __name__ == '__main__':
    (PACKAGE / 'softplus.mlir').write_bytes(source_text())
    (PACKAGE / 'contract.json').write_text(json.dumps(contract(), indent=2) + '\n')
    (PACKAGE / 'witness.json').write_text(json.dumps(small_witness()) + '\n')
    (PACKAGE / 'softplus_hw.mlir').write_bytes(source_text(profile='hw'))
    (PACKAGE / 'witness_hw.json').write_text(json.dumps(small_witness(words=list(HW_EDGE_WORDS))) + '\n')
