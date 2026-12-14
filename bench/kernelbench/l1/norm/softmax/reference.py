"""Independent high-precision small-row Softmax diagnostic oracle.

This is neither admitted source nor a numerical certificate. Decimal exp and an
80-digit sum avoid mirroring the proposed source's FP32 reduction order. Full
6-GiB validation is not claimed by these small-row checks.
"""
from decimal import Decimal, localcontext
import math
import struct


def reference_row(words):
    if not words:
        raise ValueError('positive row width required')
    values = []
    for word in words:
        if type(word) is not int or not 0 <= word < 1 << 32:
            raise ValueError('unsigned FP32 storage words required')
        values.append(struct.unpack('<f', struct.pack('<I', word))[0])
    if any(math.isnan(value) or value == float('inf') for value in values) or all(value == -float('inf') for value in values):
        return [0x7FC00000]*len(words)
    maximum = max(values)
    with localcontext() as context:
        context.prec = 80
        terms = [Decimal(0) if value == -float('inf') else
                 (Decimal.from_float(value)-Decimal.from_float(maximum)).exp() for value in values]
        denominator = sum(terms, Decimal(0))
        return [struct.unpack('<I', struct.pack('<f', float(term/denominator)))[0] for term in terms]
