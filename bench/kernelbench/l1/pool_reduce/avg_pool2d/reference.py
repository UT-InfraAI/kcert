"""Integer-rational binary32 oracle, independent of compiler and Torch execution."""
import struct

from bench.kernelbench.l1.pool_reduce.avg_pool1d.reference import add, is_nan, units

SIGN = 0x80000000
INF = 0x7F800000
NAN = 0x7FC00000
DEFAULTS = dict(window=(11, 11), stride=(11, 11))


def rounded_ratio(numerator, denominator, *, negative_zero=False):
    """Round a rational number of 2**-149 units to binary32, ties to even."""
    if denominator <= 0:
        raise ValueError('positive denominator required')
    sign = SIGN if numerator < 0 or numerator == 0 and negative_zero else 0
    magnitude = abs(numerator)
    exponent = magnitude.bit_length() - denominator.bit_length()
    if exponent >= 0 and magnitude < denominator << exponent:
        exponent -= 1
    shift = max(0, exponent - 23)
    divisor = denominator << shift
    significand, remainder = divmod(magnitude, divisor)
    if 2 * remainder > divisor or 2 * remainder == divisor and significand & 1:
        significand += 1
    if significand >= 1 << 24:
        significand >>= 1
        shift += 1
    if shift == 0 and significand < 1 << 23:
        return sign | significand
    if shift + 1 >= 255:
        return sign | INF
    return sign | ((shift + 1) << 23) | (significand - (1 << 23))


def divide(left, right):
    """IEEE nearest-even division, including zeros, infinities and NaN class."""
    if any(type(x) is not int or not 0 <= x < 1 << 32 for x in (left, right)):
        raise ValueError('unsigned binary32 storage words required')
    if is_nan(left) or is_nan(right):
        return NAN
    la, ra = left & ~SIGN, right & ~SIGN
    sign = (left ^ right) & SIGN
    if la == ra == 0 or la == ra == INF:
        return NAN
    if la == INF or ra == 0:
        return sign | INF
    if la == 0 or ra == INF:
        return sign
    numerator, denominator = abs(units(left)) << 149, abs(units(right))
    return rounded_ratio(-numerator if sign else numerator, denominator)


def output_shape(spatial, **parameters):
    p = dict(DEFAULTS, **parameters)
    if len(spatial) != 2 or any(len(p[k]) != 2 for k in DEFAULTS):
        raise ValueError('two spatial axes required')
    if min(*spatial, *p['window'], *p['stride']) <= 0:
        raise ValueError('positive dimensions, windows and strides required')
    out = tuple((n-k)//s+1 for n, k, s in zip(spatial, p['window'], p['stride']))
    if min(out) <= 0:
        raise ValueError('complete window required on each axis')
    return out


def pool_bits(words, shape, active=None, *, sum_only=False, **parameters):
    channels, height, width = shape
    p = dict(DEFAULTS, **parameters)
    oh, ow = output_shape(shape[1:], **p)
    active = channels if active is None else active
    if not 0 <= active <= channels or len(words) != channels*height*width:
        raise ValueError('invalid active count or complete storage capacity')
    if any(type(w) is not int or not 0 <= w < 1 << 32 for w in words):
        raise ValueError('unsigned binary32 storage words required')
    divisor = struct.unpack('<I', struct.pack('<f', p['window'][0]*p['window'][1]))[0]
    result = []
    for channel in range(active):
        for y in range(oh):
            for x in range(ow):
                total = 0
                for ky in range(p['window'][0]):
                    for kx in range(p['window'][1]):
                        address = ((channel*height+y*p['stride'][0]+ky)*width
                                   + x*p['stride'][1]+kx)
                        total = add(total, words[address])
                result.append(total if sum_only else divide(total, divisor))
    return result


def expected_observation(caller, shape, **parameters):
    allocations = [dict(identity=a['identity'], bytes=list(a['bytes'])) for a in caller['allocations']]
    count = shape[0]*shape[1]*shape[2]
    words = struct.unpack('<'+str(count)+'I', bytes(allocations[0]['bytes'][:count*4]))
    values = pool_bits(words, shape, caller['arguments'][2]['integer'], **parameters)
    allocations[1]['bytes'][:len(values)*4] = struct.pack('<'+str(len(values))+'I', *values)
    return dict(allocations=allocations)


def check_observation(actual, expected, active_outputs):
    """Only active computed NaNs compare by class; every other byte is exact."""
    if len(actual['allocations']) != len(expected['allocations']):
        raise AssertionError('allocation count changed')
    for observed, predicted in zip(actual['allocations'], expected['allocations']):
        if observed['identity'] != predicted['identity']:
            raise AssertionError('allocation identity changed')
        got, wanted = bytes(observed['bytes']), bytes(predicted['bytes'])
        prefix = active_outputs*4 if predicted['identity'] == 1 else 0
        if len(got) != len(wanted) or got[prefix:] != wanted[prefix:]:
            raise AssertionError('input, inactive output, tail or unrelated allocation changed')
        for offset in range(0, prefix, 4):
            a, b = struct.unpack_from('<I', got, offset)[0], struct.unpack_from('<I', wanted, offset)[0]
            if a != b and not (is_nan(a) and is_nan(b)):
                raise AssertionError(f'output {offset//4}: {a:08x} != {b:08x}')
