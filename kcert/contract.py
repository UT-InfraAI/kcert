"""Program contract loader (kcert.program-contract/v1) and minimal witness synthesizer."""
from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

from kcert.diagnostics import Rejected

ELEM_BYTES = {
    "i8": 1,
    "f8E4M3FN": 1,
    "f8E5M2": 1,
    "i16": 2,
    "f16": 2,
    "bf16": 2,
    "i32": 4,
    "f32": 4,
    "i64": 8,
}


def load_json_or_dict(obj: dict[str, Any] | Path | str) -> dict[str, Any]:
    if isinstance(obj, dict):
        return copy.deepcopy(obj)
    path = Path(obj)
    return json.loads(path.read_text(encoding="utf-8"))


def normalize_program_contract(
    contract: dict[str, Any] | Path | str,
    public_params: list[dict[str, Any]],
) -> dict[str, Any]:
    """Normalize a kcert.program-contract/v1 (or legacy source-contract/v1|v2) dict.

    Expands ``role`` shorthands:
      - ``"input"`` -> ``readable=True, writable=False``, defaulting omitted
        ``initialized`` to full static capacity of the memref parameter.
      - ``"output"`` -> ``readable=False, writable=True, initialized=[]``.
      - ``"state"`` -> ``readable=True, writable=True``, defaulting omitted
        ``initialized`` to full static capacity of the memref parameter.
    """
    raw = load_json_or_dict(contract)
    schema = raw.get("schema", "kcert.program-contract/v1")
    if schema not in (
        "kcert.program-contract/v1",
        "kcert.source-contract/v1",
        "kcert.source-contract/v2",
    ):
        raise Rejected(
            f"Unsupported contract schema: {schema!r}",
            code="invalid_contract",
            diagnostic={"code": "invalid_contract", "detail": f"Unsupported schema {schema!r}"},
        )

    param_by_index = {p["param"]: p for p in public_params}
    norm_buffers: list[dict[str, Any]] = []
    for entry in raw.get("buffers", []):
        arg = int(entry["argument"])
        pinfo = param_by_index.get(arg)
        role = entry.get("role")
        if role is not None:
            if role == "input":
                readable = entry.get("readable", True)
                writable = entry.get("writable", False)
                default_full_init = True
            elif role == "output":
                readable = entry.get("readable", False)
                writable = entry.get("writable", True)
                default_full_init = False
            elif role == "state":
                readable = entry.get("readable", True)
                writable = entry.get("writable", True)
                default_full_init = True
            else:
                raise Rejected(
                    f"Unknown buffer role: {role!r}",
                    code="invalid_contract",
                    diagnostic={"code": "invalid_contract", "detail": f"Unknown role {role!r}"},
                )
        else:
            readable = bool(entry.get("readable", False))
            writable = bool(entry.get("writable", False))
            default_full_init = readable

        if "initialized" in entry:
            initialized = copy.deepcopy(entry["initialized"])
        elif default_full_init and pinfo is not None and pinfo["kind"] == "memref":
            byte_len = int(pinfo["extent"]) * ELEM_BYTES[pinfo["elem"]]
            initialized = [
                {
                    "start": ["view_offset", arg],
                    "length": ["constant", byte_len],
                }
            ]
        else:
            initialized = []

        alignment = int(entry.get("alignment", 256 if pinfo is not None else 4))
        norm_buffers.append(
            {
                "argument": arg,
                "alignment": alignment,
                "readable": bool(readable),
                "writable": bool(writable),
                "initialized": initialized,
            }
        )

    norm_scalars = [
        {
            "argument": int(s["argument"]),
            "lower": int(s["lower"]),
            "upper": int(s["upper"]),
        }
        for s in raw.get("scalars", [])
    ]
    norm_seps = [[int(a), int(b)] for a, b in raw.get("separations", [])]
    norm_values = copy.deepcopy(raw.get("values", []))

    return {
        "schema": "kcert.program-contract/v1",
        "buffers": norm_buffers,
        "scalars": norm_scalars,
        "separations": norm_seps,
        "values": norm_values,
    }


def synthesize_witness(
    program_ir: dict[str, Any],
    contract: dict[str, Any],
) -> dict[str, Any]:
    """Synthesize a minimal valid witness satisfying bounds, alignments, separations,
    and value premises (0.0f / zero bytes satisfy finite-magnitude & no-subnormal)."""
    public_params = program_ir["public_params"]
    scalar_map = {s["argument"]: s["lower"] for s in contract.get("scalars", [])}
    buf_map = {b["argument"]: b for b in contract.get("buffers", [])}

    allocations: list[dict[str, Any]] = []
    arguments: list[dict[str, Any]] = []
    next_alloc = 0
    step = 1 << 36
    next_base = step

    def add_alloc(size_bytes: int, readable: bool, writable: bool, align: int) -> int:
        nonlocal next_alloc, next_base
        aid = next_alloc
        next_alloc += 1
        actual_size = max(32, int(size_bytes))
        base = next_base
        if align > 0 and base % align != 0:
            base = ((base + align - 1) // align) * align
        next_base = base + max(step, ((actual_size + 4095) // 4096) * 4096)
        alloc: dict[str, Any] = {
            "identity": aid,
            "base": base,
            "virtual_base": base,
            "size": actual_size,
            "live": True,
            "readable": bool(readable),
            "writable": bool(writable),
        }
        if actual_size <= 1024:
            alloc["bytes"] = [0] * actual_size
        else:
            alloc["buffer"] = {"kind": "pattern", "bytes": [0]}
        allocations.append(alloc)
        return aid

    for p in public_params:
        idx = p["param"]
        if p["kind"] == "memref":
            byte_len = int(p["extent"]) * ELEM_BYTES[p["elem"]]
            breq = buf_map.get(idx, {})
            aid = add_alloc(
                byte_len,
                readable=bool(breq.get("readable", True)) or True,
                writable=bool(breq.get("writable", True)) or True,
                align=int(breq.get("alignment", 256)),
            )
            arguments.append(
                {
                    "allocation": aid,
                    "offset": 0,
                    "extent": int(p["extent"]),
                    "stride": 1,
                }
            )
        elif p["kind"] == "float":
            arguments.append({"float_bits": 0})
        else:
            val = int(scalar_map.get(idx, 0))
            arguments.append({"integer": val})

    # Append internal scratch allocations so the program caller has fresh persistent scratch.
    for buf in program_ir.get("buffers", []):
        if buf["kind"] == "internal":
            byte_len = int(buf["extent"]) * ELEM_BYTES[buf["elem"]]
            aid = add_alloc(byte_len, readable=True, writable=True, align=256)
            arguments.append(
                {
                    "allocation": aid,
                    "offset": 0,
                    "extent": int(buf["extent"]),
                    "stride": 1,
                }
            )

    return {"arguments": arguments, "allocations": allocations}
