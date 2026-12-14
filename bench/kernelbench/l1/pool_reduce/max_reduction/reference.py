"""Independent storage-bit oracle for an ordered strided FP32 max fold."""
import math
import struct


def max_bits(bits, batches, rows=4, columns=4, pitch=16):
    """Keep the first maximum or NaN, including its original storage bits."""
    result = []
    for batch in range(batches):
        for column in range(columns):
            acc = bits[batch*pitch + column]
            for row in range(1, rows):
                x = bits[batch*pitch + row*columns + column]
                a_value, x_value = struct.unpack("<2f", struct.pack("<2I", acc, x))
                if not math.isnan(a_value) and (math.isnan(x_value) or x_value > a_value):
                    acc = x
            result.append(acc)
    return result
