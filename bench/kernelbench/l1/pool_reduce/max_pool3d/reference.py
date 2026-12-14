"""Independent storage-bit oracle using signed coordinates and integer ordering."""
import struct

NEGATIVE_INFINITY = 0xFF800000
DEFAULTS = dict(window=(3, 3, 3), stride=(2, 2, 2),
                padding=(1, 1, 1), dilation=(3, 3, 3))


def output_shape(spatial, **parameters):
    p = dict(DEFAULTS, **parameters)
    if len(spatial) != 3 or any(len(p[k]) != 3 for k in DEFAULTS):
        raise ValueError('three spatial axes required')
    if min(*spatial, *p['window'], *p['stride'], *p['dilation']) <= 0 or min(p['padding']) < 0:
        raise ValueError('positive dimensions and nonnegative padding required')
    shape = tuple((n + 2*b - d*(k-1) - 1)//s + 1 for n, k, s, b, d in
                  zip(spatial, p['window'], p['stride'], p['padding'], p['dilation']))
    if min(shape) <= 0:
        raise ValueError('each axis needs at least one output')
    return shape


def is_nan(word):
    return word & 0x7F800000 == 0x7F800000 and word & 0x007FFFFF != 0


def order_key(word):
    # Ordered comparisons treat both zero signs as equal.
    if word & 0x7FFFFFFF == 0:
        word = 0
    return (~word & 0xFFFFFFFF) if word & 0x80000000 else word ^ 0x80000000


def pool_bits(words, shape, active=None, **parameters):
    """Visit mathematical D/H/W coordinates; never use the source's wrapped loads."""
    channels, depth, height, width = shape
    p = dict(DEFAULTS, **parameters)
    out = output_shape(shape[1:], **p)
    active = channels if active is None else active
    if not 0 <= active <= channels or len(words) != channels*depth*height*width:
        raise ValueError('invalid active count or storage capacity')
    if any(type(w) is not int or not 0 <= w < 1 << 32 for w in words):
        raise ValueError('unsigned FP32 storage words required')
    result = []
    for channel in range(active):
        for od in range(out[0]):
            for oh in range(out[1]):
                for ow in range(out[2]):
                    acc = NEGATIVE_INFINITY
                    for kd in range(p['window'][0]):
                        z = od*p['stride'][0] - p['padding'][0] + kd*p['dilation'][0]
                        for kh in range(p['window'][1]):
                            y = oh*p['stride'][1] - p['padding'][1] + kh*p['dilation'][1]
                            for kw in range(p['window'][2]):
                                x = ow*p['stride'][2] - p['padding'][2] + kw*p['dilation'][2]
                                if not (0 <= z < depth and 0 <= y < height and 0 <= x < width):
                                    continue
                                word = words[((channel*depth+z)*height+y)*width+x]
                                if is_nan(word) or not is_nan(acc) and order_key(word) > order_key(acc):
                                    acc = word
                    result.append(acc)
    return result


def expected_observation(caller, shape, **parameters):
    allocations = [{'identity': e['identity'], 'bytes': list(e['bytes'])}
                   for e in caller['allocations']]
    count = shape[0]*shape[1]*shape[2]*shape[3]
    words = list(struct.unpack('<'+str(count)+'I', bytes(allocations[0]['bytes'][:count*4])))
    values = pool_bits(words, shape, caller['arguments'][2]['integer'], **parameters)
    allocations[1]['bytes'][:len(values)*4] = list(struct.pack('<'+str(len(values))+'I', *values))
    return {'allocations': allocations}
