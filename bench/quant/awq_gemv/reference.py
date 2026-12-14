"""Exact storage-bit reference for the ordered AWQ GEMV source.

Integer ratios supply exact finite arithmetic before each nearest-even rounding.
NaN encodings here are reference choices; native arithmetic uses the target relation.
"""
from fractions import Fraction

FORMATS = {"f16": (10, 5, 15), "f32": (23, 8, 127)}


def decode(bits, fmt):
    fraction_bits, exponent_bits, bias = FORMATS[fmt]
    width = 1 + fraction_bits + exponent_bits
    if type(bits) is not int or not 0 <= bits < 2**width:
        raise ValueError("invalid floating storage bits")
    negative = bool(bits >> (width-1))
    exponent = (bits >> fraction_bits) & (2**exponent_bits-1)
    fraction = bits & (2**fraction_bits-1)
    if exponent == 2**exponent_bits-1:
        return ("nan" if fraction else "inf", None, negative)
    significand = fraction + (2**fraction_bits if exponent else 0)
    power = (exponent if exponent else 1) - bias - fraction_bits
    value = Fraction(significand * 2**max(power, 0), 2**max(-power, 0))
    return "finite", -value if negative else value, negative


def special(fmt, kind, negative=False):
    fraction_bits, exponent_bits, _ = FORMATS[fmt]
    sign = int(negative) << (fraction_bits + exponent_bits)
    return sign | ((2**exponent_bits-1) << fraction_bits) | (2**(fraction_bits-1) if kind == "nan" else 0)


def round_bits(value, fmt, *, negative_zero=False):
    """Round an exact rational once, including ties, subnormals, and overflow."""
    value = Fraction(value)
    fraction_bits, exponent_bits, bias = FORMATS[fmt]
    negative = value < 0 or (value == 0 and negative_zero)
    sign = int(negative) << (fraction_bits+exponent_bits)
    if not value:
        return sign
    value = abs(value)
    n, d = value.numerator, value.denominator
    exponent = n.bit_length() - d.bit_length()
    if (n < d * 2**exponent if exponent >= 0 else n * 2**(-exponent) < d):
        exponent -= 1
    unit_power = max(exponent, 1-bias) - fraction_bits
    if unit_power >= 0:
        d *= 2**unit_power
    else:
        n *= 2**(-unit_power)
    significand, remainder = divmod(n, d)
    if 2*remainder > d or (2*remainder == d and significand % 2):
        significand += 1
    if significand >= 2**(fraction_bits+1):
        significand //= 2
        unit_power += 1
    stored_exponent = 0 if significand < 2**fraction_bits else unit_power+fraction_bits+bias
    if stored_exponent >= 2**exponent_bits-1:
        return special(fmt, "inf", negative)
    fraction = significand - (2**fraction_bits if stored_exponent else 0)
    return sign | (stored_exponent << fraction_bits) | fraction


def convert(bits, source, destination):
    kind, value, negative = decode(bits, source)
    if kind != "finite":
        return special(destination, kind, negative if kind == "inf" else False)
    return round_bits(value, destination, negative_zero=negative)


def multiply(left, right, fmt):
    a, x, sx = decode(left, fmt)
    b, y, sy = decode(right, fmt)
    if "nan" in (a, b) or (a == "inf" and b == "finite" and y == 0) or (b == "inf" and a == "finite" and x == 0):
        return special(fmt, "nan")
    if "inf" in (a, b):
        return special(fmt, "inf", sx != sy)
    return round_bits(x*y, fmt, negative_zero=sx != sy)


def add(left, right, fmt):
    a, x, sx = decode(left, fmt)
    b, y, sy = decode(right, fmt)
    if "nan" in (a, b) or (a == b == "inf" and sx != sy):
        return special(fmt, "nan")
    if a == "inf":
        return special(fmt, "inf", sx)
    if b == "inf":
        return special(fmt, "inf", sy)
    return round_bits(x+y, fmt, negative_zero=x == y == 0 and sx and sy)


def unpack(word):
    if type(word) is not int or not 0 <= word < 2**32:
        raise ValueError("invalid packed word")
    digits = [int(digit, 16) for digit in format(word, "08x")[::-1]]
    return [digits[i] for i in (0, 4, 1, 5, 2, 6, 3, 7)]


def gemv(qweight, qzeros, scales, activations, *, rows, columns=16, group_size=128,
         storage="f16", result="f16", selected_columns=None):
    """Decode weights, multiply, and add in increasing row order."""
    if any(type(value) is not int for value in (rows, columns, group_size)) or columns <= 0 or columns % 8 or group_size <= 0 or not 0 <= rows <= len(activations):
        raise ValueError("invalid GEMV dimensions")
    packed_columns = columns//8
    groups = (len(activations)+group_size-1)//group_size
    if len(qweight) != len(activations)*packed_columns or len(qzeros) != groups*packed_columns or len(scales) != groups*columns:
        raise ValueError("incomplete packed matrix or scale storage")
    output = []
    for column in range(columns) if selected_columns is None else selected_columns:
        if type(column) is not int or not 0 <= column < columns:
            raise ValueError("invalid selected output column")
        accumulator = 0
        for row in range(rows):
            group = row//group_size
            lane, pack = column % 8, column//8
            weight = unpack(qweight[row*packed_columns+pack])[lane]
            zero = unpack(qzeros[group*packed_columns+pack])[lane]
            difference = round_bits(weight-zero, storage)
            dequantized = multiply(difference, scales[group*columns+column], storage)
            term = multiply(convert(activations[row], storage, "f32"), convert(dequantized, storage, "f32"), "f32")
            accumulator = add(accumulator, term, "f32")
        output.append(convert(accumulator, "f32", result))
    return output
