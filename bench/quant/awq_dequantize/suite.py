"""Independent finite-data reference for the prepared AWQ dequantization case."""
from __future__ import annotations

import json
import math
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
K, N, GROUP_SIZE = 256, 8, 128
LOGICAL_TO_NIBBLE = (0, 4, 1, 5, 2, 6, 3, 7)
ROWS = (0, 1, 127, 128, 129, 256)


def pack_lanes(values):
    """Pack eight unsigned values in the pinned AWQ layout."""
    if len(values) != 8 or any(type(value) is not int or not 0 <= value <= 15 for value in values):
        raise ValueError("expected eight unsigned four-bit integers")
    return sum(value * 16**position for value, position in zip(values, LOGICAL_TO_NIBBLE))


def unpack_lanes(word):
    """Read hexadecimal digits, then restore logical column order."""
    if type(word) is not int or not 0 <= word < 2**32:
        raise ValueError("expected one unsigned 32-bit storage word")
    physical = [int(digit, 16) for digit in format(word, "08x")[::-1]]
    return [physical[position] for position in LOGICAL_TO_NIBBLE]


def dequantize(qweight, qzeros, scales, *, group_size=GROUP_SIZE, fmt="f16"):
    """Return row-major storage bytes for finite scales in this eight-column case.

    The small exact integer and the scale product fit the host's binary64
    significand. struct performs the final nearest-even storage rounding.
    Arithmetic NaN encodings require the target result relation separately.
    """
    code = {"f16": "e", "f32": "f"}[fmt]
    if type(group_size) is not int or group_size <= 0 or len(qweight) > len(qzeros)*group_size:
        raise ValueError("incomplete quantization groups")
    if len(scales) != len(qzeros)*8 or any(not math.isfinite(scale) for scale in scales):
        raise ValueError("expected finite scales for each zero-point group")
    result = bytearray()
    for row, word in enumerate(qweight):
        group = row // group_size
        weights, zeros = unpack_lanes(word), unpack_lanes(qzeros[group])
        for column, (weight, zero) in enumerate(zip(weights, zeros)):
            # Interpret scales in their declared storage format first.
            scale = struct.unpack("<"+code, struct.pack("<"+code, scales[group*8+column]))[0]
            value = (weight-zero)*scale
            try:
                result.extend(struct.pack("<"+code, value))
            except OverflowError:
                result.extend(struct.pack("<"+code, math.copysign(math.inf, value)))
    return bytes(result)


def fixture_values():
    weights = [[(row*3+column*5) % 16 for column in range(N)] for row in range(K)]
    zeros = [[0, 1, 2, 3, 12, 13, 14, 15], [15, 14, 13, 12, 3, 2, 1, 0]]
    scales = [2.0**(-1-((group+column) % 4)) for group in range(2) for column in range(N)]
    return weights, zeros, scales


def make_contract(fmt="f16"):
    width = {"f16": 2, "f32": 4}[fmt]
    sizes, alignments = (4*K, 8, 16*width, K*N*width), (4, 4, width, width)
    return {"schema": "kcert.source-contract/v1", "scalars": [{"argument": 4, "lower": 0, "upper": K}],
            "buffers": [{"argument": i, "alignment": alignment, "readable": i < 3, "writable": i == 3,
                         "initialized": ([{"start": ["view_offset", i], "length": ["constant", size]}] if i < 3 else [])}
                        for i, (size, alignment) in enumerate(zip(sizes, alignments))],
            "separations": [[0, 3], [1, 3], [2, 3]]}


def make_caller(rows=129, fmt="f16"):
    if type(rows) is not int or not 0 <= rows <= K:
        raise ValueError("rows outside the source contract")
    code = {"f16": "e", "f32": "f"}[fmt]
    width = struct.calcsize(code)
    weights, zeros, scales = fixture_values()
    payloads = [b"".join(struct.pack("<I", pack_lanes(row)) for row in weights),
                b"".join(struct.pack("<I", pack_lanes(row)) for row in zeros),
                b"".join(struct.pack("<"+code, value) for value in scales), bytes([0xA5])*(K*N*width)]
    allocations = [{"identity": i, "base": 1048576*(i+1), "virtual_base": 1048576*(i+1),
                    "size": len(payload)+16, "live": True, "readable": True, "writable": i == 3,
                    "bytes": list(payload+bytes([0xD0+i])*16)} for i, payload in enumerate(payloads)]
    return {"arguments": [{"allocation": i} for i in range(4)]+[{"integer": rows}], "allocations": allocations}


def load(fmt="f16"):
    directory = PACKAGE if fmt == "f16" else PACKAGE/"fp32"
    return ((directory/"source.mlir").read_bytes(), json.loads((directory/"contract.json").read_text()),
            json.loads((directory/"witness.json").read_text()))


def expected_observation(caller, fmt="f16"):
    """Preserve inputs, inactive output, and all allocation guard bytes."""
    entries = {entry["identity"]: entry for entry in caller["allocations"]}
    ids = [caller["arguments"][i]["allocation"] for i in range(4)]
    rows = caller["arguments"][4]["integer"]
    code = {"f16": "e", "f32": "f"}[fmt]
    weights = list(struct.unpack("<"+str(K)+"I", bytes(entries[ids[0]]["bytes"][:4*K])))
    zeros = list(struct.unpack("<2I", bytes(entries[ids[1]]["bytes"][:8])))
    scales = list(struct.unpack("<16"+code, bytes(entries[ids[2]]["bytes"][:16*struct.calcsize(code)])))
    expected = {identity: bytearray(entry["bytes"]) for identity, entry in entries.items()}
    active = dequantize(weights[:rows], zeros, scales, fmt=fmt)
    expected[ids[3]][:len(active)] = active
    return {"allocations": [{"identity": entry["identity"], "bytes": list(expected[entry["identity"]])}
                            for entry in caller["allocations"]]}
