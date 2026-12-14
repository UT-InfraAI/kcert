"""Direct two-axis, row-major storage-bit oracle for padded FP32 pooling."""
import struct

NEGATIVE_INFINITY = 0xff800000


def output_shape(height, width, window=(4, 4), stride=(1, 1), padding=(1, 1), dilation=(1, 1)):
    return tuple((size + 2*pad - dil*(kernel-1) - 1)//step + 1
                 for size, kernel, step, pad, dil in zip((height, width), window, stride, padding, dilation))


def is_nan(bits):
    return bits & 0x7f800000 == 0x7f800000 and bits & 0x007fffff != 0


def pool_bits(bits, channels, height, width, window=(4, 4), stride=(1, 1), padding=(1, 1), dilation=(1, 1)):
    """Use mathematical signed coordinates, first equal maximum, last NaN."""
    rows, columns = output_shape(height, width, window, stride, padding, dilation)
    result = []
    for channel in range(channels):
        for row in range(rows):
            for column in range(columns):
                acc = NEGATIVE_INFINITY
                for lane_row in range(window[0]):
                    for lane_column in range(window[1]):
                        y = row*stride[0] - padding[0] + lane_row*dilation[0]
                        x = column*stride[1] - padding[1] + lane_column*dilation[1]
                        value = (bits[(channel*height + y)*width + x]
                                 if 0 <= y < height and 0 <= x < width else NEGATIVE_INFINITY)
                        a, b = struct.unpack('<2f', struct.pack('<2I', acc, value))
                        if is_nan(value) or not is_nan(acc) and b > a:
                            acc = value
                result.append(acc)
    return result
