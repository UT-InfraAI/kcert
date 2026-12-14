"""Integer-rational binary32 oracle with signed coordinates; no compiler or Torch execution."""
import struct

from bench.kernelbench.l1.pool_reduce.avg_pool1d.reference import add, is_nan
from bench.kernelbench.l1.pool_reduce.avg_pool2d.reference import divide

DEFAULTS = dict(window=(3, 3, 3), stride=(2, 2, 2), padding=(1, 1, 1))


def output_shape(spatial, **parameters):
    p = dict(DEFAULTS, **parameters)
    if len(spatial) != 3 or any(len(p[k]) != 3 for k in DEFAULTS):
        raise ValueError('three spatial axes required')
    if min(*spatial, *p['window'], *p['stride']) <= 0 or min(p['padding']) < 0:
        raise ValueError('positive dimensions and nonnegative padding required')
    if any(2*b > k for k, b in zip(p['window'], p['padding'])):
        raise ValueError('padding may be at most half the window')
    shape = tuple((n + 2*b - k)//s + 1 for n, k, s, b in
                  zip(spatial, p['window'], p['stride'], p['padding']))
    if min(shape) <= 0:
        raise ValueError('each axis needs at least one output')
    return shape


def divisor(**parameters):
    """count_include_pad=True, floor mode: every window lies inside the padded volume."""
    p = dict(DEFAULTS, **parameters)
    count = p['window'][0]*p['window'][1]*p['window'][2]
    return struct.unpack('<I', struct.pack('<f', count))[0]


def pool_bits(words, shape, active=None, *, sum_only=False, **parameters):
    """PyTorch CUDA order: valid depth, then height, then width samples from a +0 carry."""
    channels, depth, height, width = shape
    p = dict(DEFAULTS, **parameters)
    out = output_shape(shape[1:], **p)
    active = channels if active is None else active
    if not 0 <= active <= channels or len(words) != channels*depth*height*width:
        raise ValueError('invalid active count or storage capacity')
    if any(type(w) is not int or not 0 <= w < 1 << 32 for w in words):
        raise ValueError('unsigned FP32 storage words required')
    denominator = divisor(**p)
    result = []
    for channel in range(active):
        for od in range(out[0]):
            for oh in range(out[1]):
                for ow in range(out[2]):
                    total = 0
                    for kd in range(p['window'][0]):
                        z = od*p['stride'][0] - p['padding'][0] + kd
                        for kh in range(p['window'][1]):
                            y = oh*p['stride'][1] - p['padding'][1] + kh
                            for kw in range(p['window'][2]):
                                x = ow*p['stride'][2] - p['padding'][2] + kw
                                if 0 <= z < depth and 0 <= y < height and 0 <= x < width:
                                    total = add(total, words[((channel*depth+z)*height+y)*width+x])
                    result.append(total if sum_only else divide(total, denominator))
    return result


def expected_observation(caller, shape, **parameters):
    allocations = [dict(identity=a['identity'], bytes=list(a['bytes'])) for a in caller['allocations']]
    count = shape[0]*shape[1]*shape[2]*shape[3]
    words = struct.unpack('<'+str(count)+'I', bytes(allocations[0]['bytes'][:count*4]))
    values = pool_bits(list(words), shape, caller['arguments'][2]['integer'], **parameters)
    allocations[1]['bytes'][:len(values)*4] = list(struct.pack('<'+str(len(values))+'I', *values))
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
