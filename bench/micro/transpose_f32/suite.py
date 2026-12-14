"""Caller fixtures and an independent exact-storage transpose oracle."""
from __future__ import annotations

import json
from pathlib import Path
from runtime.launch.caller_buffers import allocation_chunks

PACKAGE = Path(__file__).resolve().parent
MAX_DIMENSION = 16
SHAPES = ((0, 0), (0, 5), (5, 0), (1, 1), (1, 16), (16, 1),
          (2, 3), (3, 2), (3, 5), (5, 3), (16, 16))


def load():
    return ((PACKAGE / "source.mlir").read_bytes(),
            json.loads((PACKAGE / "contract.json").read_text()),
            json.loads((PACKAGE / "witness.json").read_text()))


def caller_for(height, width):
    if not (0 <= height <= MAX_DIMENSION and 0 <= width <= MAX_DIMENSION):
        raise ValueError("shape outside the transpose package contract")
    caller = load()[2]
    caller["arguments"][2]["integer"] = height
    caller["arguments"][3]["integer"] = width
    return caller


def dense_bytes(entry):
    if "bytes" in entry:
        return bytes(entry["bytes"])
    return b"".join(data for _, data in allocation_chunks(entry))


def expected_observation(caller):
    # Columns are obtained by transposing rows of four-byte words. No float
    # conversion can change signaling NaNs, payloads, or signed zeros.
    height = caller["arguments"][2]["integer"]
    width = caller["arguments"][3]["integer"]
    entries = {entry["identity"]: entry for entry in caller["allocations"]}
    input_id, output_id = (caller["arguments"][i]["allocation"] for i in (0, 1))
    input_bytes = dense_bytes(entries[input_id])
    words = [input_bytes[i:i+4] for i in range(0, 4*height*width, 4)]
    rows = [words[i*width:(i+1)*width] for i in range(height)]
    transposed = b"".join(word for column in zip(*rows) for word in column)
    expected = {identity: bytearray(dense_bytes(entry)) for identity, entry in entries.items()}
    expected[output_id][:len(transposed)] = transposed
    return {"allocations": [{"identity": entry["identity"], "bytes": list(expected[entry["identity"]])}
                            for entry in caller["allocations"]]}


def apply_plan(compiler):
    for proposal in json.loads((PACKAGE / "plan.json").read_text())["passes"]:
        compiler.apply(compiler.propose(proposal["name"], proposal["sites"]))
