"""Argmin fixtures and an independent integer-only FP32 ordering oracle."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import random
import re
import struct

PACKAGE = Path(__file__).resolve().parent
SMALL = (2, 4, 5)
FULL = (128, 4096, 4095)
OUTER_SITE = [7]
EDGE_WORDS = (
    0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
    0x00800000, 0x80800000, 0x3F800000, 0xBF800000,
    0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
    0x7FC12345, 0xFFC23456, 0x7FA12345, 0xFFA23456,
)


def checked_shape(shape):
    shape = tuple(shape)
    if len(shape) != 3 or any(type(n) is not int or n < 1 for n in shape):
        raise ValueError("expected three positive integer dimensions")
    if shape[0] * shape[1] * shape[2] * 4 >= 1 << 63:
        raise ValueError("input byte capacity must fit the signed index domain")
    return shape


def argmin_bits(words, shape=SMALL, active=None):
    """Pick the first NaN, else the first minimum using integer order keys.

    This uses a column-wise minimum over encoding keys rather than the source's
    paired sequential select recurrence. Both zero signs have the same key.
    """
    batches, rows, columns = checked_shape(shape)
    active = batches if active is None else active
    if type(active) is not int or not 0 <= active <= batches:
        raise ValueError("active batches outside source capacity")
    if len(words) != batches * rows * columns:
        raise ValueError("word count differs from the complete input capacity")
    if any(type(word) is not int or not 0 <= word < 1 << 32 for word in words):
        raise ValueError("expected unsigned FP32 storage words")

    def key(word):
        if (word & 0x7FFFFFFF) == 0:
            word = 0
        return (~word & 0xFFFFFFFF) if word & 0x80000000 else word | 0x80000000

    result = []
    for batch in range(active):
        for column in range(columns):
            values = words[batch * rows * columns + column:(batch + 1) * rows * columns:columns]
            nans = [i for i, word in enumerate(values) if (word & 0x7FFFFFFF) > 0x7F800000]
            # `min` returns the first of equal keys, so ties keep the earliest row.
            result.append(nans[0] if nans else min(range(rows), key=lambda i: key(values[i])))
    return result


def value_cases(shape=SMALL):
    batches, rows, columns = checked_shape(shape)
    count = batches * rows * columns
    if count > 100000:
        raise ValueError("edge-case enumeration is for small fixtures; use a compact full-capacity fixture")

    def column_values(values):
        return [values[(r + c) % len(values)]
                for _ in range(batches) for r in range(rows) for c in range(columns)]

    cases = {
        "equal": [0x3F800000] * count,
        "positive": column_values([0x3F800000, 0x40000000, 0x40400000, 0x3F000000]),
        "positive-infinity": [0x7F800000] * count,
        "signed-zero-ties": column_values([0, 0x80000000]),
        "infinities": column_values([0x7F800000, 0xFF800000, 0xFF800000]),
        "subnormals": column_values([1, 0x80000001, 0x007FFFFF, 0x807FFFFF]),
        "edge-encodings": column_values(EDGE_WORDS),
        "all-nans": column_values([0x7FC12345, 0xFFA23456, 0x7FA12345, 0xFFC23456]),
    }
    for row in range(rows):
        for label, word in (("minimum", 0xC0000000), ("quiet-nan", 0xFFC12345),
                            ("signaling-nan", 0x7FA12345)):
            values = [0x3F800000] * count
            for batch in range(batches):
                for column in range(columns):
                    values[(batch * rows + row) * columns + column] = word
            cases[f"{label}-row-{row}"] = values
    repeated = [0x3F800000] * count
    for batch in range(batches):
        for row in {min(1, rows - 1), rows - 1}:
            for column in range(columns):
                repeated[(batch * rows + row) * columns + column] = 0xC0000000
    cases["repeated-minima"] = repeated
    multiple_nans = list(cases["quiet-nan-row-0"])
    for batch in range(batches):
        for column in range(columns):
            multiple_nans[((batch + 1) * rows - 1) * columns + column] = 0xFFA23456
    cases["first-of-multiple-nans"] = multiple_nans
    rng = random.Random(554)
    cases["random-storage"] = [rng.getrandbits(32) for _ in range(count)]
    return cases


def caller(words, shape=SMALL, active=None):
    batches, rows, columns = checked_shape(shape)
    active = batches if active is None else active
    # Validate caller data through the reference's independent input checks.
    argmin_bits(words, shape, active)
    data = [list(struct.pack(f"<{len(words)}I", *words)) + [0xD0] * 32,
            [0xA5] * (batches * columns * 8) + [0xD1] * 32,
            list(range(32))]
    allocations = []
    base = 4096
    for identity, values in enumerate(data):
        allocations.append({"identity": identity, "base": base, "virtual_base": base,
                            "size": len(values), "live": True,
                            "readable": identity != 1, "writable": identity == 1,
                            "bytes": values})
        base = ((base + len(values) + 4095) // 4096 + 1) * 4096
    return {"arguments": [{"allocation": 0}, {"allocation": 1}, {"integer": active}],
            "allocations": allocations}


def expected_observation(caller_data, shape=SMALL):
    batches, rows, columns = checked_shape(shape)
    allocations = copy.deepcopy(caller_data["allocations"])
    by_id = {entry["identity"]: entry for entry in allocations}
    input_arg, output_arg, count_arg = caller_data["arguments"]
    data = by_id[input_arg["allocation"]]["bytes"]
    start = input_arg.get("offset", 0)
    words = list(struct.unpack(f"<{batches * rows * columns}I",
                              bytes(data[start:start + batches * rows * columns * 4])))
    indices = argmin_bits(words, shape, count_arg["integer"])
    result = list(struct.pack(f"<{len(indices)}q", *indices))
    start = output_arg.get("offset", 0)
    by_id[output_arg["allocation"]]["bytes"][start:start + len(result)] = result
    return {"allocations": [{"identity": entry["identity"], "bytes": entry["bytes"]}
                            for entry in allocations]}


def fixture(shape=SMALL, *, compact=False):
    batches, rows, columns = checked_shape(shape)
    source = (PACKAGE / "source.mlir").read_bytes()
    replacements = {
        b"40xf32": f"{batches * rows * columns}xf32".encode(),
        b"10xi64": f"{batches * columns}xi64".encode(),
        b"%rows = arith.constant 4 : index": f"%rows = arith.constant {rows} : index".encode(),
        b"%columns = arith.constant 5 : index": f"%columns = arith.constant {columns} : index".encode(),
        b"%batch_pitch = arith.constant 20 : index": f"%batch_pitch = arith.constant {rows * columns} : index".encode(),
    }
    # A single replacement pass prevents substituted dimensions being replaced again.
    source = re.sub(b"|".join(re.escape(old) for old in replacements),
                    lambda match: replacements[match.group()], source)
    contract = json.loads((PACKAGE / "contract.json").read_text())
    contract["scalars"][0]["upper"] = batches
    contract["buffers"][0]["initialized"][0]["length"] = ["constant", batches * rows * columns * 4]
    if not compact:
        witness = caller(value_cases(shape)["edge-encodings"], shape)
        return source, contract, witness

    allocations, windows = [], []
    base = 4096
    for identity, size, pattern in ((0, batches * rows * columns * 4, [0, 0, 128, 63]),
                                    (1, batches * columns * 8, [0xA5])):
        allocations.append({"identity": identity, "base": base, "virtual_base": base,
            "size": size + 32, "live": True, "readable": identity == 0, "writable": identity == 1,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": pattern}},
                {"size": 32, "buffer": {"kind": "pattern", "bytes": [0xD0 + identity]}}]}})
        windows.extend([{"identity": identity, "start": 0, "count": min(64, size)},
                        {"identity": identity, "start": size, "count": 32}])
        base = ((base + size + 4095) // 4096 + 1) * 4096
    witness = {"arguments": [{"allocation": 0}, {"allocation": 1}, {"integer": 0}],
               "allocations": allocations, "windows": windows}
    return source, contract, witness
