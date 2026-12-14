"""Independent strict CPU trace and complete-caller checks for staged Softmax."""
from __future__ import annotations

import ctypes
import math
import struct

from bench.kernelbench.l1.norm.softmax.staged import GUARD, caller, capacities, dimensions

COEFFICIENTS = (1065353216, 1065353216, 1056964608, 1042983595, 1026206379,
                1007192201, 985008993, 961547521, 936381697, 909700893, 882111102)
_fma = ctypes.CDLL('libm.so.6').fmaf
_fma.argtypes = [ctypes.c_float]*3
_fma.restype = ctypes.c_float


def as_float(raw):
    return struct.unpack('<f', struct.pack('<I', raw))[0]


def bits(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def fp32(value):
    try:
        return as_float(bits(value))
    except OverflowError:
        return math.copysign(math.inf, value)


def divide(x, y):
    if math.isnan(x) or math.isnan(y) or (x == 0 and y == 0):
        return as_float(0x7fc00000)
    if y == 0:
        return math.copysign(math.inf, x*y)
    return fp32(x/y)


def exp(value):
    """Actual-bit coefficient Horner/fmaf/squaring trace of declared v2 unary."""
    raw = bits(value)
    magnitude = raw & 0x7fffffff
    if magnitude > 0x7f800000:
        return as_float(0x7fc00000)
    if magnitude <= 0x35800000:
        return 1.0
    if raw >= 0x80000000 and magnitude >= 0x42d00000:
        return 0.0
    if raw < 0x80000000 and magnitude >= 0x42b20000:
        return math.inf
    reduced = fp32(as_float(magnitude) * as_float(0x3c000000))
    polynomial = as_float(COEFFICIENTS[-1])
    for coefficient in reversed(COEFFICIENTS[:-1]):
        polynomial = _fma(reduced, polynomial, as_float(coefficient))
    for _ in range(6):
        polynomial = fp32(polynomial*polynomial)
    if raw >= 0x80000000:
        polynomial = divide(1.0, polynomial)
    return fp32(polynomial*polynomial)


def maximum(values):
    result = -math.inf
    for value in values:
        if math.isnan(value) or value > result:
            result = value
    return result


def evaluate(shape, values):
    """Return all six buffers; scalar loops are deliberately independent of MLIR."""
    rows, width, chunk, lanes, chunks, groups, _ = dimensions(shape)
    if len(values) != rows*width:
        raise ValueError('complete original input required')
    xs = list(map(fp32, values))
    partial_max = [maximum(xs[g*chunk+lane:(g+1)*chunk:lanes])
                   for g in range(groups) for lane in range(lanes)]
    row_max = [maximum(partial_max[r*chunks*lanes:(r+1)*chunks*lanes]) for r in range(rows)]
    maxima = [value for value in row_max for _ in range(chunks)]
    terms = [exp(fp32(value + fp32(-1.0*maxima[i//chunk]))) for i, value in enumerate(xs)]
    partial_sum = []
    for g in range(groups):
        for lane in range(lanes):
            total = 0.0
            for value in terms[g*chunk+lane:(g+1)*chunk:lanes]:
                total = fp32(total+value)
            partial_sum.append(total)
    inverses = []
    for r in range(rows):
        total = 0.0
        for value in partial_sum[r*chunks*lanes:(r+1)*chunks*lanes]:
            total = fp32(total+value)
        inverses.extend([divide(1.0, total)]*chunks)
    output = [fp32(value*inverses[i//chunk]) for i, value in enumerate(terms)]
    return (xs, partial_max, maxima, partial_sum, inverses, output)


def complete_caller(shape, values):
    result = caller(capacities(shape))
    xs = struct.pack('<'+str(len(values))+'f', *values)
    for i, allocation in enumerate(result['allocations']):
        size = allocation['size']-GUARD
        allocation.pop('buffer')
        allocation['bytes'] = list(xs if i == 0 else bytes([0xa5])*size) + [0xd0+i]*GUARD
    return result


def expected_allocations(shape, values):
    return {'allocations': [{'identity': i,
            'bytes': list(struct.pack('<'+str(len(data))+'f', *data))+[0xd0+i]*GUARD}
            for i, data in enumerate(evaluate(shape, values))]}


def compare_allocations(actual, expected):
    """Exact initialized bytes, allowing NaN class only at arithmetic outputs."""
    assert len(actual['allocations']) == len(expected['allocations'])
    for got, wanted in zip(actual['allocations'], expected['allocations']):
        assert got['identity'] == wanted['identity']
        got, wanted, identity = bytes(got['bytes']), bytes(wanted['bytes']), got['identity']
        assert len(got) == len(wanted)
        assert got[-GUARD:] == wanted[-GUARD:], ('guard', identity)
        if identity <= 2:
            assert got == wanted, ('exact transport/max', identity)
        else:
            for index, (x, y) in enumerate(zip(struct.iter_unpack('<I', got[:-GUARD]),
                                               struct.iter_unpack('<I', wanted[:-GUARD]))):
                assert x == y or ((x[0] & 0x7fffffff) > 0x7f800000 and
                                  (y[0] & 0x7fffffff) > 0x7f800000), (identity, index, x, y)


def native_comparator(expected):
    def compare(read, frozen):
        observed = {'allocations': [{'identity': entry['identity'],
                     'bytes': list(read(entry['identity'], 0, entry['size']))}
                    for entry in frozen['allocations']]}
        compare_allocations(observed, expected)
        return {'passed': True, 'complete_input_workspace_output_and_guard_bytes': True,
                'arithmetic_outputs': 'exact finite bits or NaN class; no allclose'}
    return compare
