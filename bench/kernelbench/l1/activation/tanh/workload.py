"""Pinned Tanh fixtures, caller descriptors and independent strict FP32 traces.

Two source forms share one caller contract:

* ``exp`` (``source_exp.mlir``): ``tanh(x) = 1 - 2 / (exp(2x) + 1)`` with the
  declared software exponential ``fp32-exp-software/v2``.
* ``rational`` (``source_rational.mlir``): ``c = clamp(x, -C, C)``, then
  ``c * (P(c^2) / Q(c^2))`` with degree-6 and degree-3 polynomials evaluated by
  separately rounded multiplications and additions, and ``P(0) = Q(0)``.
* ``hw`` (``source_hw.mlir``, #333/#370): the ``exp`` expression with the
  declared hardware profiles ``fp32-exp-hw/v1`` and ``fp32-div-hw/v1``. Its
  meaning uses the fixed but unknown functions ``hw_ex2`` and ``hw_rcp``;
  ``reference_word`` computes the CPU model, which realizes them by the
  consistency witnesses, and ``hardware_policy_holds`` is the derived policy
  that every permitted result (and so the device) meets.

``reference_word`` re-derives each source's exact FP32 result from the raw
input word. The exponential is an independent transcription of the published
v2 algorithm using the C library's ``fmaf``; every other operation is one
nearest-even FP32 rounding of an exact rational value.
"""
from __future__ import annotations

import copy
import ctypes
from fractions import Fraction
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
PROFILE = 'fp32-exp-software/v2'
FORMS = {'exp': 'source_exp.mlir', 'rational': 'source_rational.mlir', 'hw': 'source_hw.mlir'}
HARDWARE_FORMS = ('hw',)
LOG2E = 0x3FB8AA3B          # log2(e) rounded to FP32, the fp32-exp-hw/v1 pre-multiplier

# Rational form constants (FP32 words): clamp C, numerator coefficients of
# x^0, x^2, ..., x^12 and denominator coefficients of x^0, ..., x^6. The
# numerator's constant term equals the denominator's, so c * (P/Q) is c for tiny c.
CLAMP = 0x40FCF84F      # 7.90531110763549805
NUMERATOR = (0x3BA059DD, 0x3A270DED, 0x3779434A, 0x335C0041, 0xAEBD37FF, 0x2A61337E, 0xA59F25C0)
DENOMINATOR = (0x3BA059DD, 0x3B14AA05, 0x38F895D6, 0x35A0D3D8)
# Rational variants: name -> (clamp word, numerator words, denominator words), lowest degree first.
RATIONAL = {'rational': (CLAMP, NUMERATOR, DENOMINATOR),
            'rational43': (0x41100000, (0x3F800000, 0x3E015372, 0x3B2B3996, 0x36DBCDDB, 0xB1AF177B),
                           (0x3F800000, 0x3EEB5406, 0x3CB84113, 0x3943250D)),
            'rational33': (0x41100000, (0x3F800000, 0x3DF74152, 0x3B081976, 0x364CF5E3),
                           (0x3F800000, 0x3EE877A9, 0x3CA4D776, 0x38FE51A5))}
GUARD_PATTERN = 0xD0

# Degree-ten Taylor coefficients of exp(r) as FP32 words (1, 1, 1/2, ..., 1/10!).
COEFFICIENTS = (0x3F800000, 0x3F800000, 0x3F000000, 0x3E2AAAAB, 0x3D2AAAAB,
                0x3C088889, 0x3AB60B61, 0x39500D01, 0x37D00D01, 0x3638EF1D, 0x3493F27E)
TINY = 0x35800000          # |t| <= 2^-20 gives exactly one
NEGATIVE_CLIP = 0x42D00000  # t <= -104 gives +0
POSITIVE_CLIP = 0x42B20000  # t >= 89 gives +inf

EDGE_WORDS = (0x00000000, 0x80000000, 0x3F800000, 0xBF800000,
              0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F800001, 0xBF800001,
              0x35000000, 0xB5000000, 0x35000001, 0xB5000001,  # 2x at the exp tiny guard
              0x34FFFFFF, 0x3A800000, 0xBA800000, 0x3DCCCCCD, 0xBDCCCCCD,
              0x3F000000, 0xBF000000, 0x40000000, 0xC0000000,
              0x41100000, 0xC1100000, 0x41200000, 0xC1200000,
              0x42300000, 0xC2300000, 0x42320000, 0xC2320000,  # 2x at the exp clipping thresholds
              0x4231FFFF, 0xC24FFFFF, 0x42500000, 0xC2500000,
              0x7F000000, 0xFF000000, 0x7F800000, 0xFF800000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345,
              0x3F7FFFFE, 0x3E800000, 0x3C23D70A, 0x38D1B717)

_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def as_float(word):
    return struct.unpack('<f', struct.pack('<I', word))[0]


def as_word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def is_nan(word):
    return word & 0x7FFFFFFF > 0x7F800000


def round_f32(value):
    """Nearest-even FP32 rounding of an exact rational; overflow to infinity."""
    if value == 0:
        return 0
    negative = value < 0
    magnitude = -value if negative else value
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if Fraction(2) ** exponent > magnitude:
        exponent -= 1
    exponent = max(exponent, -126)
    quantum = Fraction(2) ** (exponent - 23)
    scaled = magnitude / quantum
    integer = scaled.numerator // scaled.denominator
    remainder = scaled - integer
    if remainder > Fraction(1, 2) or (remainder == Fraction(1, 2) and integer & 1):
        integer += 1
    result = integer * quantum
    sign = 0x80000000 if negative else 0
    if result >= Fraction(2) ** 128:
        return sign | 0x7F800000
    return sign | as_word(float(result))


def exact(word):
    return Fraction(as_float(word))


def binary(op, a, b):
    """One strict FP32 operation on raw words; NaNs and infinities by IEEE 754."""
    x, y = as_float(a), as_float(b)
    special = any(map(lambda v: v != v or v in (float('inf'), float('-inf')), (x, y)))
    if special or (op == 'div' and y == 0):
        with_float = {'add': lambda: x + y, 'sub': lambda: x - y, 'mul': lambda: x * y,
                      'div': lambda: (x / y if y != 0 else
                                      (float('nan') if x == 0 or x != x else
                                       float('inf') * (1 if (x > 0) == (as_word(y) >> 31 == 0) else -1)))}[op]()
        return 0x7FC00000 if with_float != with_float else as_word(with_float)
    p, q = Fraction(x), Fraction(y)
    value = {'add': p + q, 'sub': p - q, 'mul': p * q, 'div': p / q if q else None}[op]
    if value == 0:
        # Exact-zero signs: x*y and x/y carry the xor; sums are +0 except (-0)+(-0).
        if op in ('mul', 'div'):
            return ((a ^ b) & 0x80000000)
        if op == 'add':
            return a & b & 0x80000000
        return a & ~b & 0x80000000
    return round_f32(value)


def exp_word(raw):
    """Independent transcription of the declared ``fp32-exp-software/v2`` engine."""
    magnitude = raw & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return 0x7FC00000
    if magnitude <= TINY:
        return 0x3F800000
    if raw >= 0x80000000 and magnitude >= NEGATIVE_CLIP:
        return 0
    if raw < 0x80000000 and magnitude >= POSITIVE_CLIP:
        return 0x7F800000
    r = binary('mul', magnitude, 0x3C000000)  # |t| * 2^-7, exact
    value = COEFFICIENTS[-1]
    for coefficient in reversed(COEFFICIENTS[:-1]):
        value = as_word(_libm.fmaf(as_float(r), as_float(value), as_float(coefficient)))
    for _ in range(6):
        value = binary('mul', value, value)
    if raw >= 0x80000000:
        value = binary('div', 0x3F800000, value)
    return binary('mul', value, value)


def ordered_greater(a, b):
    """``arith.cmpf ogt``: false when either operand is NaN."""
    if is_nan(a) or is_nan(b):
        return False
    return as_float(a) > as_float(b)


def rational_word(raw, form='rational'):
    """A rational source's FP32 result for one raw input word."""
    clamp, numerator, denominator = RATIONAL[form]
    value = binary('mul', raw, 0x3F800000)
    upper = clamp if ordered_greater(value, clamp) else value
    c = (clamp | 0x80000000) if ordered_greater(clamp | 0x80000000, upper) else upper
    c2 = binary('mul', c, c)
    p = binary('mul', numerator[-1], c2)
    for position, coefficient in enumerate(reversed(numerator[:-1])):
        if position:
            p = binary('mul', p, c2)
        p = binary('add', p, coefficient)
    q = binary('mul', denominator[-1], c2)
    for position, coefficient in enumerate(reversed(denominator[:-1])):
        if position:
            q = binary('mul', q, c2)
        q = binary('add', q, coefficient)
    return binary('mul', c, binary('div', p, q))


def _horner(name, words, lines):
    """Strict Horner evaluation in c2, highest degree first; returns the result SSA name."""
    top = len(words) - 1
    lines.append(f'        %{name}{top} = arith.mulf %{name}_k{top}, %c2 : f32')
    current = f'%{name}{top}'
    for degree in range(top - 1, -1, -1):
        if degree != top - 1:
            lines.append(f'        %{name}{degree}x = arith.mulf {current}, %c2 : f32')
            current = f'%{name}{degree}x'
        lines.append(f'        %{name}{degree} = arith.addf {current}, %{name}_k{degree} : f32')
        current = f'%{name}{degree}'
    return current


def rational_source_text(form='rational', capacity=64):
    """The complete rational source; ``source_rational.mlir`` is this text for the selected form."""
    clamp, numerator, denominator = RATIONAL[form]
    def hexword(word):
        return '0x%08X' % word
    constants = ['      %lower = arith.constant 0 : index', '      %step = arith.constant 1 : index',
                 '      %one = arith.constant 1.0 : f32',
                 f'      %clamp = arith.constant {hexword(clamp)} : f32',
                 f'      %negative_clamp = arith.constant {hexword(clamp | 0x80000000)} : f32']
    constants += [f'      %p_k{i} = arith.constant {hexword(w)} : f32' for i, w in enumerate(numerator)]
    constants += [f'      %q_k{i} = arith.constant {hexword(w)} : f32' for i, w in enumerate(denominator)]
    body = ['        %x = memref.load %input[%i] : memref<64xf32>',
            '        %value = arith.mulf %x, %one : f32',
            '        %above = arith.cmpf ogt, %value, %clamp : f32',
            '        %upper = arith.select %above, %clamp, %value : f32',
            '        %below = arith.cmpf ogt, %negative_clamp, %upper : f32',
            '        %c = arith.select %below, %negative_clamp, %upper : f32',
            '        %c2 = arith.mulf %c, %c : f32']
    p = _horner('p', numerator, body)
    q = _horner('q', denominator, body)
    body += [f'        %ratio = arith.divf {p}, {q} : f32', '        %y = arith.mulf %c, %ratio : f32',
             '        memref.store %y, %output[%i] : memref<64xf32>']
    text = '\n'.join(['module attributes {gpu.container_module} {', '  gpu.module @device {',
        '    gpu.func @tanh(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {']
        + constants + ['      scf.for %i = %lower to %n step %step {'] + body +
        ['      }', '      gpu.return', '    }', '  }', '}', ''])
    return text.replace('64xf32', f'{capacity}xf32').encode()


def loop_position(form):
    """Path of the element loop: the number of constants that precede it."""
    if form in ('exp', 'hw'):
        return 4
    return 5 + len(RATIONAL[form][1]) + len(RATIONAL[form][2])


def reference_word(raw, form='exp'):
    """The selected source's FP32 result for one raw input word."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if form in RATIONAL:
        return rational_word(raw, form)
    if form == 'hw':
        return hardware_word(raw)
    if form != 'exp':
        raise ValueError('unknown source form')
    twice = binary('mul', raw, 0x40000000)
    e = exp_word(twice)
    denominator = binary('add', e, 0x3F800000)
    quotient = binary('div', 0x40000000, denominator)
    return binary('sub', 0x3F800000, quotient)


def hardware_ex2_witness(t):
    """The consistency witness for ``hw_ex2`` (fp32_ex2_nearest, spec/target/HardwareArithmetic.v):
    the nearest-even FP32 value of 2^t on normal words, +1 on zeros and subnormals,
    +0 for -inf, +inf for +inf and the canonical NaN for NaNs."""
    import decimal
    exponent = (t >> 23) & 0xFF
    if exponent == 0xFF:
        return 0x7FC00000 if t & 0x7FFFFF else (0 if t >> 31 else 0x7F800000)
    if exponent == 0:
        return 0x3F800000
    q = exact(t)
    if q > 128:
        return 0x7F800000
    if q < -151:
        return 0
    if q.denominator == 1:
        return round_f32(Fraction(2) ** q.numerator)
    with decimal.localcontext() as context:
        context.prec = 80
        value = decimal.Decimal(2) ** (decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator))
    return round_f32(Fraction(value))


def hardware_reciprocal_witness(b):
    """The consistency witness for ``hw_rcp``: the correctly rounded FP32 1/b."""
    return binary('div', 0x3F800000, b)


def hardware_word(raw, ex2=hardware_ex2_witness, rcp=hardware_reciprocal_witness):
    """The ``hw`` source for given hardware instruction functions:
    ``1 - mul.rn(2, rcp(RN(ex2(mul.rn(mul.rn(x, 2), log2 e)) + 1)))``.
    With the default witnesses this is the extracted CPU model. NaNs are canonical."""
    twice = binary('mul', raw, 0x40000000)
    e = ex2(binary('mul', twice, LOG2E))
    denominator = binary('add', e, 0x3F800000)
    quotient = binary('mul', 0x40000000, rcp(denominator))
    result = binary('sub', 0x3F800000, quotient)
    return 0x7FC00000 if is_nan(result) else result


# Derived whole-expression policy of the ``hw`` source (README, "Hardware profiles"):
# |Y - tanh x| <= 2^-19 for every non-NaN x, with tanh(+-inf) = +-1; NaN gives a NaN.
HARDWARE_ABSOLUTE = Fraction(1, 1 << 19)
HARDWARE_BOUND = 2.0 ** -19


def hardware_policy_holds(raw, result):
    """Exact check of the derived policy of the ``hw`` source for one input and result word."""
    import decimal
    if is_nan(raw):
        return is_nan(result)
    if (result >> 23) & 0xFF == 0xFF:
        return False
    if raw & 0x7FFFFFFF == 0x7F800000:
        star = Fraction(-1 if raw >> 31 else 1)
        return abs(exact(result) - star) <= HARDWARE_ABSOLUTE
    x = exact(raw)
    with decimal.localcontext() as context:
        context.prec = 80
        D = decimal.Decimal
        magnitude = abs(D(x.numerator) / D(x.denominator))
        # |tanh x| = 1 - 2/(exp(2|x|) + 1); beyond 200 the gap is below 10^-170.
        star = D(1) if magnitude > 200 else 1 - 2 / ((2 * magnitude).exp() + 1)
        if x < 0:
            star = -star
        y = exact(result)
        return abs(D(y.numerator) / D(y.denominator) - star) <= D(1) / D(1 << 19)


def compact_caller(capacity, active, words=None):
    """Separate input/output allocations, each followed by a 32-byte guard."""
    if type(capacity) is not int or capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    if words is None:
        words = [EDGE_WORDS[i % len(EDGE_WORDS)] for i in range(capacity)]
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                            for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    contents = (struct.pack('<%dI' % capacity, *words), bytes([0xA5]) * (capacity * 4))
    for identity in (0, 1):
        base = 4096 + identity * (capacity * 4 + 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True, 'readable': identity == 0, 'writable': identity == 1,
            'bytes': list(contents[identity]) + [GUARD_PATTERN + identity] * 32})
    return caller


def source(capacity=64, form='exp'):
    if form in RATIONAL:
        return rational_source_text(form, capacity)
    text = (PACKAGE / FORMS[form]).read_bytes()
    return text.replace(b'64xf32', str(capacity).encode() + b'xf32')


def contract(capacity=64):
    result = json.loads((PACKAGE / 'contract.json').read_text())
    result['scalars'][0]['upper'] = capacity
    result['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    return result


def zero_witness(capacity):
    """A zero-active caller that names the complete capacity without materializing it."""
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                            for i in (0, 1)] + [{'integer': 0}], 'allocations': []}
    for identity in (0, 1):
        base = 4096 + identity * (capacity * 4 + 4096)
        data = {'kind': 'pattern', 'bytes': [0x00] if identity == 0 else [0xA5]}
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True, 'readable': identity == 0, 'writable': identity == 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': data},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [GUARD_PATTERN + identity]}}]}})
    return caller


def fixture(capacity=64, form='exp'):
    witness = (json.loads((PACKAGE / 'witness.json').read_text()) if capacity == 64
               else zero_witness(capacity))
    return source(capacity, form), contract(capacity), witness


def expected_allocations(caller, form='exp'):
    """Complete expected caller allocations: only the active output prefix changes."""
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<%dI' % active, bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = list(struct.pack('<%dI' % active, *(reference_word(w, form) for w in words)))
    return result


def compare_allocations(actual, expected, active):
    """Every byte exact, except that arithmetic NaN outputs compare by class."""
    if len(actual) != len(expected):
        raise AssertionError('allocation count changed')
    for index, (observed, wanted) in enumerate(zip(actual, expected)):
        observed, wanted = bytes(observed['bytes']), bytes(wanted['bytes'])
        if index == 1:
            for offset in range(0, active * 4, 4):
                a = struct.unpack_from('<I', observed, offset)[0]
                b = struct.unpack_from('<I', wanted, offset)[0]
                if a != b and not (is_nan(a) and is_nan(b)):
                    raise AssertionError(f'output differs at {offset // 4}: {a:08x} != {b:08x}')
            observed, wanted = observed[active * 4:], wanted[active * 4:]
        if observed != wanted:
            raise AssertionError(f'caller bytes changed in allocation {index}')
