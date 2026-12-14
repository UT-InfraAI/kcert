"""Independent integer-only IEEE binary32 RNE arithmetic for the pool oracle."""
import copy
import struct

SIGN = 0x80000000
INF = 0x7F800000
NAN = 0x7FC00000


def is_nan(raw):
    return raw & 0x7FFFFFFF > INF


def units(raw):
    """A finite FP32 value as an integer multiple of 2**-149."""
    exponent, fraction = (raw >> 23) & 255, raw & 0x7FFFFF
    value = fraction if exponent == 0 else ((1 << 23) | fraction) << (exponent - 1)
    return -value if raw & SIGN else value


def rounded(raw_units, *, negative_zero=False, denominator_shift=0):
    negative = raw_units < 0 or raw_units == 0 and negative_zero
    magnitude = abs(raw_units)
    shift = max(denominator_shift, magnitude.bit_length() - 24)
    significand, remainder = divmod(magnitude, 1 << shift)
    if shift and (remainder > 1 << (shift - 1) or
                  remainder == 1 << (shift - 1) and significand & 1):
        significand += 1
    if significand >= 1 << 24:
        significand >>= 1
        shift += 1
    sign = SIGN if negative else 0
    effective = shift - denominator_shift
    if effective == 0 and significand < 1 << 23:
        return sign | significand
    exponent = effective + 1
    if exponent >= 255:
        return sign | INF
    return sign | (exponent << 23) | (significand - (1 << 23))


def add(left, right):
    if is_nan(left) or is_nan(right):
        return NAN
    li, ri = left & 0x7FFFFFFF == INF, right & 0x7FFFFFFF == INF
    if li and ri and (left ^ right) & SIGN:
        return NAN
    if li or ri:
        return left if li else right
    return rounded(units(left) + units(right), negative_zero=bool(left & right & SIGN))


def eighth(raw):
    if is_nan(raw):
        return NAN
    if raw & 0x7FFFFFFF == INF:
        return raw
    return rounded(units(raw), negative_zero=bool(raw & SIGN), denominator_shift=3)


def pool_words(words, length, active):
    if length < 4 or len(words) % length or not 0 <= active <= len(words) // length:
        raise ValueError('invalid complete input capacity or active channel count')
    if any(type(raw) is not int or not 0 <= raw < 1 << 32 for raw in words):
        raise ValueError('expected unsigned FP32 encodings')
    result = []
    for channel in range(active):
        for position in range(length + 1):
            total = 0
            for lane in range(8):
                index = position + lane - 4
                value = words[channel * length + index] if 0 <= index < length else 0
                total = add(total, value)
            result.append(eighth(total))
    return result


def expected_allocations(caller, length):
    allocations = copy.deepcopy(caller['allocations'])
    size = allocations[0]['size'] - 32
    words = struct.unpack('<' + str(size // 4) + 'I', bytes(allocations[0]['bytes'][:size]))
    expected = pool_words(words, length, caller['arguments'][2]['integer'])
    allocations[1]['bytes'][:len(expected) * 4] = struct.pack('<' + str(len(expected)) + 'I', *expected)
    return allocations


def check_observation(actual, expected, active_outputs):
    """Arithmetic NaNs may vary only in active output cells; framing is exact."""
    if len(actual) != len(expected):
        raise AssertionError('allocation count changed')
    for observed, predicted in zip(actual, expected):
        if observed['identity'] != predicted['identity']:
            raise AssertionError('allocation identity changed')
        ob, ex = bytes(observed['bytes']), bytes(predicted['bytes'])
        if len(ob) != len(ex):
            raise AssertionError('allocation size changed')
        prefix = active_outputs * 4 if predicted['identity'] == 1 else 0
        if ob[prefix:] != ex[prefix:]:
            raise AssertionError('input/inactive output/allocation tail bytes changed')
        for offset in range(0, prefix, 4):
            wanted, got = struct.unpack_from('<I', ex, offset)[0], struct.unpack_from('<I', ob, offset)[0]
            if not (is_nan(wanted) and is_nan(got)) and wanted != got:
                raise AssertionError(f'active output mismatch at {offset // 4}: {wanted:08x} != {got:08x}')
