"""Independent storage-bit oracle for dilated, negative-infinity padded pooling."""
import struct

NEGATIVE_INFINITY = 0xff800000


def is_nan(bits):
    return bits & 0x7f800000 == 0x7f800000 and bits & 0x007fffff != 0


def output_length(length, window=8, stride=1, padding=4, dilation=3):
    return (length + 2 * padding - dilation * (window - 1) - 1) // stride + 1


def pool_bits(bits, channels, length, window=8, stride=1, padding=4, dilation=3):
    """Retain the first maximum on ties and the last encountered NaN's bits."""
    result = []
    for channel in range(channels):
        for output in range(output_length(length, window, stride, padding, dilation)):
            acc = NEGATIVE_INFINITY
            for lane in range(window):
                index = output * stride - padding + lane * dilation
                x = bits[channel * length + index] if 0 <= index < length else NEGATIVE_INFINITY
                a_value, x_value = struct.unpack('<2f', struct.pack('<2I', acc, x))
                if is_nan(x) or not is_nan(acc) and x_value > a_value:
                    acc = x
            result.append(acc)
    return result
