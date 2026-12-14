"""Storage-bit cases for selection order and exceptional FP32 values."""
import struct


def value_cases(witness):
    cases = {
        "finite": list(struct.unpack("<32I", bytes(witness["allocations"][0]["bytes"][:128]))),
        "signed-zero-ties": [0x80000000, 0, 0x80000000, 0,
                             0, 0x80000000, 0, 0x80000000] * 4,
        "negative-equal": [0xbf800000, 0xc0000000, 0xc0400000, 0xc0800000] * 8,
        "infinities-subnormals": [0x7f800000, 0xff800000, 1, 0x80000001,
                                 0xff800000, 0x7f800000, 2, 0x80000002,
                                 0, 0x80000000, 0, 0,
                                 0x3f800000, 0xbf800000, 3, 0x80000003] * 2,
    }
    # Each column has its unique minimum at a different row, including row 0.
    cases["unique-minimum-every-position"] = [
        0xc0800000 if row == column else 0x3f800000
        for _batch in range(2) for row in range(4) for column in range(4)]
    for first_nan in range(4):
        values = [0x3f800000] * 32
        for batch in range(2):
            for column in range(4):
                values[batch * 16 + first_nan * 4 + column] = 0x7fc00123 + column
                if first_nan < 3:
                    values[batch * 16 + 12 + column] = 0xffc00456 + column
        cases[f"first-quiet-nan-row-{first_nan}"] = values
    cases["signaling-nan-payloads"] = [
        1, 0x7fa00123, 0xff800000, 0x3f800000,
        0x7fa00456, 0x7fc00789, 0x7fa00321, 0xffa00987,
        0x7fc00456, 0xffa00321, 0x7fc00765, 0x7fc00543,
        0xff800000, 0, 0x80000001, 0xbf800000] * 2
    return cases
