"""Optional CUDA launch wrapper & CPU-inspectable launch planner for KCert builds.

Consumes `kcert/build.py`'s `manifest.json` (`kcert.build-receipt/v1`):
  - `load_build_manifest(build_dir_or_manifest)`: loads and validates receipt + stage descriptors.
  - `prepare_launch_plan(build_dir_or_manifest, ...)`: builds a CPU-inspectable `LaunchPlan`
    binding caller buffers, scalars, subview byte offsets, internal scratch `memref.alloc`s,
    and TMA `tensor_maps` descriptors without importing or requiring CUDA.
  - `CompiledPipeline`: lazily compiles emitted `.mlir` artifacts to PTX/cubin using KCert's
    pinned NVVM backend (`runtime.backend.mlir_nvvm`) and launches stages via the CUDA driver
    (or PyTorch CUDA tensors) with a persistent 256B-aligned scratch arena.
"""
from __future__ import annotations

import ctypes
from dataclasses import asdict, dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from typing import Any, Mapping

from kcert.contract import ELEM_BYTES
from kcert.diagnostics import Rejected
from kcert.program import resolve_buffer_info
from kcert.recipe import BUILD_RECEIPT_SCHEMA_VERSION, check_schema_version

_VALID_ABI = frozenset({"pointer", "index64", "tensormap", "i8", "i16", "i32", "i64", "f32", "f16", "bf16"})
_INTERNAL_ALIGN = 256


def _float_to_bits(abi: str, value: Any) -> int:
    """Convert a Python float (or scalar value) into raw IEEE 754 bits for f32/f16/bf16."""
    fval = float(value)
    if abi == "f32":
        return struct.unpack("<I", struct.pack("<f", fval))[0]
    if abi == "f16":
        return struct.unpack("<H", struct.pack("<e", fval))[0]
    if abi == "bf16":
        u32 = struct.unpack("<I", struct.pack("<f", fval))[0]
        if (u32 & 0x7FFFFFFF) > 0x7F800000:
            return ((u32 >> 16) | 0x0040) & 0xFFFF
        rounding_bias = 0x7FFF + ((u32 >> 16) & 1)
        return ((u32 + rounding_bias) >> 16) & 0xFFFF
    raise ValueError(f"Unsupported floating-point ABI {abi!r}")


def _float_to_c_arg(abi: str, value: Any) -> Any:
    if abi == "f32":
        return ctypes.c_float(float(value))
    if abi in ("f16", "bf16"):
        return ctypes.c_uint16(_float_to_bits(abi, value))
    raise ValueError(f"Unsupported floating-point ABI {abi!r}")


@dataclass(frozen=True)
class PublicParamSpec:
    param: int
    kind: str                       # "memref" | "index"
    name: str
    elem: str | None = None
    extent: int | None = None

    @property
    def nbytes(self) -> int | None:
        if self.kind != "memref" or self.elem is None or self.extent is None:
            return None
        return int(self.extent) * ELEM_BYTES[self.elem]


@dataclass(frozen=True)
class BufferContractSpec:
    argument: int
    alignment: int
    readable: bool
    writable: bool


@dataclass(frozen=True)
class ScalarContractSpec:
    argument: int
    lower: int
    upper: int


@dataclass(frozen=True)
class CallerContractSpec:
    """Caller contract recorded in the build receipt; empty for receipts written before #1644."""

    buffers: tuple[BufferContractSpec, ...] = ()
    scalars: tuple[ScalarContractSpec, ...] = ()
    separations: tuple[tuple[int, int], ...] = ()
    values: tuple[dict[str, Any], ...] = ()

    def summary(self) -> dict[str, Any]:
        return {
            "buffers": [asdict(b) for b in self.buffers],
            "scalars": [asdict(s) for s in self.scalars],
            "separations": [list(pair) for pair in self.separations],
            "values": [dict(v) for v in self.values],
        }


@dataclass(frozen=True)
class InternalBufferSpec:
    buffer_index: int
    alloc_id: int
    name: str
    elem: str
    extent: int
    nbytes: int
    alignment: int = _INTERNAL_ALIGN
    arena_offset: int = 0


@dataclass(frozen=True)
class BoundArgument:
    abi: str                        # "pointer" | "index64" | "tensormap" | "i8"|"i16"|"i32"|"i64"
    kind: str                       # "public_buffer" | "internal_buffer" | "subview" | "scalar" | "const" | "scaled" | "tensormap"
    value: Any                      # resolved int ptr / scalar / None (dry run) / descriptor dict
    name: str | None = None
    param: int | None = None
    alloc_id: int | None = None
    offset_bytes: int = 0
    stride: int | None = None
    view_nbytes: int | None = None


@dataclass(frozen=True)
class StageLaunchPlan:
    stage_id: str
    symbol: str
    kind: str                       # "stage_launch" | "native_launch" | "serial"
    state: str                      # "lowered" | "serial"
    policy: str
    stage_identity: str
    artifact_path: Path
    grid: tuple[int, int, int]
    block: tuple[int, int, int]
    dynamic_smem: int
    argument_abi: tuple[str, ...]
    bound_arguments: tuple[BoundArgument, ...]
    tensor_maps: dict[str, Any] | None = None
    tensor_map_passing: str | None = None
    subgraph_binding: dict[str, Any] | None = None
    bindings: tuple[dict[str, Any], ...] = ()
    cooperative: bool = False


@dataclass(frozen=True)
class LaunchPlan:
    build_dir: Path
    manifest_path: Path
    target: str
    problem_identity: str
    candidate_identity: str
    public_params: tuple[PublicParamSpec, ...]
    internal_buffers: tuple[InternalBufferSpec, ...]
    stages: tuple[StageLaunchPlan, ...]
    total_internal_bytes: int
    contract: CallerContractSpec = CallerContractSpec()

    def summary(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "problem_identity": self.problem_identity,
            "candidate_identity": self.candidate_identity,
            "public_params": [
                {"param": p.param, "kind": p.kind, "name": p.name, "elem": p.elem, "extent": p.extent}
                for p in self.public_params
            ],
            "internal_buffers": [
                {
                    "alloc_id": b.alloc_id,
                    "name": b.name,
                    "elem": b.elem,
                    "extent": b.extent,
                    "nbytes": b.nbytes,
                    "arena_offset": b.arena_offset,
                }
                for b in self.internal_buffers
            ],
            "total_internal_bytes": self.total_internal_bytes,
            "contract": self.contract.summary(),
            "stages": [
                {
                    "id": s.stage_id,
                    "symbol": s.symbol,
                    "kind": s.kind,
                    "state": s.state,
                    "policy": s.policy,
                    "grid": list(s.grid),
                    "block": list(s.block),
                    "dynamic_smem": s.dynamic_smem,
                    "cooperative": s.cooperative,
                    "argument_abi": list(s.argument_abi),
                    "tensor_map_count": len(s.tensor_maps.get("maps", [])) if isinstance(s.tensor_maps, dict) else 0,
                }
                for s in self.stages
            ],
        }


def _resolve_manifest_path(build_dir_or_manifest: Path | str) -> Path:
    path = Path(build_dir_or_manifest).resolve()
    if path.is_dir():
        return path / "manifest.json"
    return path


def _parse_caller_contract(raw: Any) -> CallerContractSpec:
    def require(ok: bool, detail: str) -> None:
        if not ok:
            raise Rejected(
                f"Invalid build manifest contract: {detail}",
                code="invalid_manifest",
                diagnostic={"code": "invalid_manifest", "detail": detail},
            )

    def is_int(value: Any) -> bool:
        return isinstance(value, int) and not isinstance(value, bool)

    def is_argument(value: Any) -> bool:
        return is_int(value) and value >= 0

    require(isinstance(raw, dict), "contract must be an object")
    for key in ("buffers", "scalars", "separations", "values"):
        require(isinstance(raw.get(key), list), f"contract.{key} must be a list")
    for key in ("buffers", "scalars", "values"):
        for i, entry in enumerate(raw[key]):
            require(
                isinstance(entry, dict) and is_argument(entry.get("argument")),
                f"contract.{key}[{i}] must be an object with a non-negative integer argument",
            )
    for i, b in enumerate(raw["buffers"]):
        require(
            is_int(b.get("alignment")) and b["alignment"] >= 0,
            f"contract.buffers[{i}].alignment must be a non-negative integer",
        )
        require(
            isinstance(b.get("readable"), bool) and isinstance(b.get("writable"), bool),
            f"contract.buffers[{i}] readable and writable must be booleans",
        )
    for i, s in enumerate(raw["scalars"]):
        require(
            is_int(s.get("lower")) and is_int(s.get("upper")) and s["lower"] <= s["upper"],
            f"contract.scalars[{i}] must have integer bounds with lower <= upper",
        )
    for i, pair in enumerate(raw["separations"]):
        require(
            isinstance(pair, list) and len(pair) == 2 and all(is_argument(a) for a in pair),
            f"contract.separations[{i}] must be a pair of argument indices",
        )
    return CallerContractSpec(
        buffers=tuple(
            BufferContractSpec(b["argument"], b["alignment"], b["readable"], b["writable"]) for b in raw["buffers"]
        ),
        scalars=tuple(ScalarContractSpec(s["argument"], s["lower"], s["upper"]) for s in raw["scalars"]),
        separations=tuple((a, b) for a, b in raw["separations"]),
        values=tuple(dict(v) for v in raw["values"]),
    )


def load_build_manifest(build_dir_or_manifest: Path | str) -> dict[str, Any]:
    """Load and validate a `kcert.build-receipt/v1` manifest.json produced by `Session.build()`."""
    manifest_path = _resolve_manifest_path(build_dir_or_manifest)
    if not manifest_path.is_file():
        raise Rejected(
            f"Build manifest not found: {manifest_path}",
            code="invalid_manifest",
            diagnostic={"code": "invalid_manifest", "path": str(manifest_path)},
        )
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except Exception as exc:
        raise Rejected(
            f"Failed to parse build manifest {manifest_path}: {exc}",
            code="invalid_manifest",
            diagnostic={"code": "invalid_manifest", "detail": str(exc)},
        ) from exc

    if not isinstance(data, dict) or data.get("schema") != "kcert.build-receipt/v1":
        raise Rejected(
            f"Invalid build manifest schema: {data.get('schema') if isinstance(data, dict) else type(data).__name__}",
            code="invalid_manifest",
            diagnostic={"code": "invalid_manifest", "detail": "Expected schema kcert.build-receipt/v1"},
        )
    check_schema_version(
        data, supported=BUILD_RECEIPT_SCHEMA_VERSION, code="invalid_manifest", kind="build receipt"
    )

    if "contract" in data:
        _parse_caller_contract(data["contract"])

    stages = data.get("stages")
    if not isinstance(stages, list):
        raise Rejected(
            "Build manifest missing stages list",
            code="invalid_manifest",
            diagnostic={"code": "invalid_manifest", "detail": "stages must be a list"},
        )

    for idx, st in enumerate(stages):
        if not isinstance(st, dict):
            raise Rejected(f"Manifest stage {idx} must be a JSON object", code="invalid_manifest")
        for req_key in ("id", "symbol", "state", "artifact"):
            if req_key not in st:
                raise Rejected(
                    f"Manifest stage {idx} missing required field {req_key!r}",
                    code="invalid_manifest",
                    diagnostic={"code": "invalid_manifest", "stage_index": idx, "missing": req_key},
                )
        art_path = Path(st["artifact"])
        if not art_path.is_absolute():
            art_path = (manifest_path.parent / art_path).resolve()
        if not art_path.is_file():
            raise Rejected(
                f"Manifest stage {st['id']!r} artifact not found: {art_path}",
                code="invalid_manifest",
                diagnostic={"code": "invalid_manifest", "stage": st["id"], "artifact": str(art_path)},
            )
        launch = st.get("launch")
        if launch is not None:
            if not isinstance(launch, dict):
                raise Rejected(f"Stage {st['id']!r} launch must be an object or null", code="invalid_manifest")
            for dim_key in ("grid", "block"):
                dims = launch.get(dim_key)
                if not isinstance(dims, list) or len(dims) != 3 or any(not isinstance(v, int) or v <= 0 for v in dims):
                    raise Rejected(
                        f"Stage {st['id']!r} launch.{dim_key} must be 3 positive integers",
                        code="invalid_manifest",
                    )
            smem = launch.get("dynamic_smem", 0)
            if not isinstance(smem, int) or smem < 0:
                raise Rejected(f"Stage {st['id']!r} dynamic_smem must be a non-negative integer", code="invalid_manifest")
            if smem == 0:
                # Older builds omitted dynamic arenas on native subgraphs and regular stages.
                from kcert.build import resolve_launch_shared_memory

                try:
                    launch["dynamic_smem"] = resolve_launch_shared_memory(launch, art_path.read_bytes(), data.get("target"))
                except ValueError as exc:
                    raise Rejected(f"Stage {st['id']!r}: {exc}", code="invalid_manifest") from exc
        abi = st.get("argument_abi")
        if abi is not None:
            if not isinstance(abi, list) or any(a not in _VALID_ABI for a in abi):
                raise Rejected(
                    f"Stage {st['id']!r} has invalid argument_abi: {abi!r}",
                    code="invalid_manifest",
                )
        if launch is not None and ("cooperative" in launch or abi == ["pointer"] * 8):
            from runtime.backend.mlir_nvvm import GRID_COUNTER_ARGUMENT, source_cooperative_launch

            emission = art_path.read_bytes()
            # Older receipts omit the field. Recover it only for the full grid-barrier ABI.
            if "cooperative" in launch or GRID_COUNTER_ARGUMENT in emission:
                description = {**st, "target_profile": data.get("target"), "cooperative": launch.get("cooperative", True)}
                try:
                    launch["cooperative"] = source_cooperative_launch(description, emission)
                except ValueError as exc:
                    raise Rejected(f"Stage {st['id']!r}: {exc}", code="invalid_manifest") from exc
    return data


def _align_up(offset: int, align: int) -> int:
    if align <= 1:
        return offset
    return ((offset + align - 1) // align) * align


def _lookup_key(mapping: Mapping[str | int, Any] | None, index: int | None, name: str | None) -> Any:
    if mapping is None:
        return None
    if name is not None and name in mapping:
        return mapping[name]
    if index is not None and index in mapping:
        return mapping[index]
    return None


def _extract_device_ptr(value: Any) -> int | None:
    if value is None:
        return None
    if isinstance(value, int):
        return value
    if hasattr(value, "data_ptr") and callable(value.data_ptr):
        return int(value.data_ptr())
    raise TypeError(f"Expected integer device pointer or tensor with .data_ptr(), got {type(value).__name__}")


def _extract_buffer_nbytes(value: Any) -> int | None:
    """Byte size of a tensor/array object, or None for a raw pointer."""
    if isinstance(value, int):
        return None
    nbytes = getattr(value, "nbytes", None)
    if nbytes is not None and not callable(nbytes):
        return int(nbytes)
    if callable(getattr(value, "numel", None)) and callable(getattr(value, "element_size", None)):
        return int(value.numel()) * int(value.element_size())
    return None


def _contract_violation(reason: str, **detail: Any) -> Rejected:
    code = "caller_contract_violation"
    return Rejected(reason, code=code, diagnostic={"code": code, **detail})


def check_caller_contract(
    plan: LaunchPlan,
    buffers: Mapping[str | int, Any] | None,
    scalars: Mapping[str | int, int | float] | None,
    *,
    scratch_range: tuple[int, int] | None = None,
) -> None:
    """Check the bound inputs against the structural caller contract, without reading any buffer.

    Covers null and misaligned pointers, tensor size and contiguity, declared separations,
    overlap with the internal scratch arena `scratch_range` (`[start, end)`), and scalar bounds.
    Unbound parameters are skipped. The size of a raw `int` pointer's allocation is unknown, so
    its contract extent is used. Raises `Rejected(code="caller_contract_violation")`.
    """
    names = {p.param: p.name for p in plan.public_params}
    intervals: dict[int, tuple[int, int]] = {}
    for p in plan.public_params:
        if p.kind != "memref":
            continue
        value = _lookup_key(buffers, p.param, p.name)
        if value is None:
            continue
        ptr = _extract_device_ptr(value)
        assert ptr is not None
        where = {"param": p.param, "name": p.name}
        required = p.nbytes or 0
        actual = _extract_buffer_nbytes(value)
        if actual is not None and actual < required:
            raise _contract_violation(
                f"Buffer {p.name!r} has {actual} bytes; the contract requires {required}",
                **where, actual_nbytes=actual, required_nbytes=required,
            )
        if required > 0 and ptr <= 0:
            raise _contract_violation(f"Buffer {p.name!r} has null device pointer {ptr:#x}", **where, ptr=ptr)
        is_contiguous = getattr(value, "is_contiguous", None)
        if callable(is_contiguous) and not is_contiguous():
            raise _contract_violation(
                f"Buffer {p.name!r} is not contiguous; kernels take one base pointer with unit stride", **where
            )
        for b in plan.contract.buffers:
            if b.argument == p.param and b.alignment > 1 and ptr % b.alignment != 0:
                raise _contract_violation(
                    f"Buffer {p.name!r} at {ptr:#x} is not {b.alignment}-byte aligned",
                    **where, ptr=ptr, required_alignment=b.alignment,
                )
        span = max(actual or 0, required)
        if span > 0:
            intervals[p.param] = (ptr, ptr + span)

    for a, b in plan.contract.separations:
        if a not in intervals or b not in intervals:
            continue
        (start_a, end_a), (start_b, end_b) = intervals[a], intervals[b]
        if start_a < end_b and start_b < end_a:
            raise _contract_violation(
                f"Buffers {names[a]!r} [{start_a:#x}, {end_a:#x}) and {names[b]!r} [{start_b:#x}, {end_b:#x}) "
                "overlap; the contract requires them to be separate",
                params=[a, b], names=[names[a], names[b]], ranges=[[start_a, end_a], [start_b, end_b]],
            )
    if scratch_range is not None and scratch_range[0] < scratch_range[1]:
        lo, hi = scratch_range
        for param, (start, end) in intervals.items():
            if start < hi and lo < end:
                raise _contract_violation(
                    f"Buffer {names[param]!r} [{start:#x}, {end:#x}) overlaps the internal scratch arena "
                    f"[{lo:#x}, {hi:#x})",
                    param=param, name=names[param], range=[start, end], scratch_range=[lo, hi],
                )

    for sc in plan.contract.scalars:
        name = names.get(sc.argument)
        val = _lookup_key(scalars, sc.argument, name)
        if val is None:
            continue
        label = name if name is not None else sc.argument
        where = {"param": sc.argument, "name": name, "lower": sc.lower, "upper": sc.upper}
        if isinstance(val, bool) or not isinstance(val, int):
            raise _contract_violation(
                f"Scalar {label!r} must be an int, got {type(val).__name__}", **where, value=repr(val)
            )
        if not sc.lower <= val <= sc.upper:
            raise _contract_violation(
                f"Scalar {label!r} = {val} is outside the contract bounds [{sc.lower}, {sc.upper}]", **where, value=val
            )


def _buffer_words(value: Any, bits: int) -> Any:
    """Flat signed-integer view of the bytes of a torch tensor (on its own device) or NumPy-like array."""
    torch = sys.modules.get("torch")
    if torch is not None and isinstance(value, torch.Tensor):
        return value.detach().reshape(-1).view(torch.int32 if bits == 32 else torch.int16)
    if callable(getattr(value, "ravel", None)) and callable(getattr(value, "view", None)):
        return value.ravel().view(f"int{bits}")
    raise TypeError(f"cannot read the elements of a {type(value).__name__}")


def _magnitude_limit(power: int, fmt: str) -> int:
    """Magnitude bits of 2**power. Bits below it mean finite and |x| < 2**power; the maximum power gives infinity."""
    fraction, bias = (23, 127) if fmt == "f32" else (10, 15)
    if power > -bias:
        return (power + bias) << fraction
    return 1 << (power + bias - 1 + fraction)


# (kind, format) -> inclusive magnitude_below_power range accepted by extract/public/public_source.ml
_VALUE_PREMISES: dict[tuple[Any, Any], tuple[int, int] | None] = {
    ("finite-magnitude", "f32"): (-149, 128),
    ("finite-magnitude", "f16"): (-24, 16),
    ("no-subnormal", "f32"): None,
    ("split-normal", "f32"): None,
    ("tf32-flagged", "f32"): None,
}


def check_value_premises(plan: LaunchPlan, buffers: Mapping[str | int, Any]) -> None:
    """Scan every buffer that carries a value premise; torch tensors are scanned on their own device.

    The tests use the raw words, as the kernels read them, so they do not depend on the array's
    dtype or on a flush-to-zero mode. Raises `Rejected` with code `value_premise_violation` when a word is
    outside its premise, and `value_premise_unchecked` when a premise cannot be checked (raw pointer,
    unbound buffer, unknown premise).
    """
    by_param = {p.param: p for p in plan.public_params}
    for clause in plan.contract.values:
        kind, fmt, arg = clause.get("kind"), clause.get("format"), clause["argument"]
        p = by_param.get(arg)
        name = p.name if p is not None else None

        def rejected(code: str, detail: str) -> Rejected:
            return Rejected(
                f"Value premise {kind!r} on buffer {name if name is not None else arg!r}: {detail}",
                code=code,
                diagnostic={"code": code, "param": arg, "name": name, "premise": dict(clause), "detail": detail},
            )

        unchecked = "value_premise_unchecked"
        if (kind, fmt) not in _VALUE_PREMISES:
            raise rejected(unchecked, f"unknown premise kind or format {fmt!r}")
        parameter = {"finite-magnitude": "magnitude_below_power", "tf32-flagged": "flag_index"}.get(kind)
        number = clause.get(parameter) if parameter is not None else 0
        power_range = _VALUE_PREMISES[kind, fmt]
        if (
            isinstance(number, bool)
            or not isinstance(number, int)
            or (power_range is not None and not power_range[0] <= number <= power_range[1])
            or (power_range is None and number < 0)
        ):
            raise rejected(unchecked, f"invalid {parameter} {number!r}")
        if p is None or p.kind != "memref" or p.extent is None:
            raise rejected(unchecked, "the argument is not a public buffer")
        value = _lookup_key(buffers, p.param, p.name)
        if value is None:
            raise rejected(unchecked, "the buffer is not bound")
        if isinstance(value, int):
            raise rejected(unchecked, "a raw device pointer cannot be inspected; pass a tensor")
        try:
            words = _buffer_words(value, 32 if fmt == "f32" else 16)
        except (TypeError, ValueError, RuntimeError) as exc:
            raise rejected(unchecked, str(exc)) from exc
        if len(words) < p.extent:
            raise rejected(unchecked, f"the buffer has {len(words)} elements; the contract covers {p.extent}")
        words = words[: p.extent]

        magnitude = words & (0x7FFFFFFF if fmt == "f32" else 0x7FFF)
        if kind == "finite-magnitude":
            ok = magnitude < _magnitude_limit(number, fmt)
            expected = f"finite with |x| < 2^{number}"
        elif kind == "no-subnormal":
            ok = (magnitude == 0) | (magnitude >= 0x00800000)
            expected = "zero or not subnormal"
        elif kind == "split-normal":
            ok = (magnitude == 0) | ((magnitude >= 0x0C000000) & (magnitude < 0x7F800000))
            expected = "zero or finite with |x| >= 2^-103"
        else:
            # A flag element outside the view does not load, so the premise states nothing.
            if number >= p.extent or int(words[number]) != 0x3F800000:
                continue
            # flag_premise_wordb (spec/problem/ValuePremise.v): TF32 fixed point, |x| < 2^56, not subnormal.
            ok = (
                ((words & 0x1FFF) == 0)
                & (magnitude < _magnitude_limit(56, fmt))
                & ((magnitude == 0) | (magnitude >= 0x00800000))
            )
            expected = "a TF32 word, zero or normal, with |x| < 2^56 (the flag is set)"
        if not bool(ok.all()):
            raise rejected("value_premise_violation", f"{int((~ok).sum())} of {p.extent} elements are not {expected}")


def prepare_launch_plan(
    build_dir_or_manifest: Path | str,
    *,
    buffers: Mapping[str | int, Any] | None = None,
    scalars: Mapping[str | int, int | float] | None = None,
    internal_base_addrs: Mapping[int, int] | None = None,
    allow_serial: bool = False,
) -> LaunchPlan:
    """Inspect a built KCert manifest on CPU and construct a resolved `LaunchPlan`.

    Validates all launch descriptors, computes the persistent 256B-aligned scratch
    arena layout for referenced internal `memref.alloc`s, resolves subview byte
    offsets, evaluates `PScaledArg`s when scalars are supplied, and records TMA
    `tensor_maps` bindings without requiring CUDA. Supplied buffers and scalars are
    checked with `check_caller_contract`; unbound ones are not.
    """
    manifest_path = _resolve_manifest_path(build_dir_or_manifest)
    manifest = load_build_manifest(manifest_path)

    raw_stages = manifest["stages"]
    if not allow_serial:
        serial_ids = [st["id"] for st in raw_stages if st.get("state") == "serial" or st.get("launch") is None]
        if serial_ids:
            raise Rejected(
                f"Cannot prepare launch plan with unlowered serial stages: {', '.join(serial_ids)}",
                code="unlowered_stages",
                diagnostic={"code": "unlowered_stages", "stages": serial_ids},
            )

    raw_pub_params = manifest.get("public_params", [])
    raw_buffers = manifest.get("buffers", [])
    pub_specs = tuple(
        PublicParamSpec(
            param=int(p["param"]),
            kind=str(p["kind"]),
            name=str(p["name"]),
            elem=p.get("elem"),
            extent=int(p["extent"]) if p.get("extent") is not None else None,
        )
        for p in raw_pub_params
    )
    pub_by_param = {p.param: p for p in pub_specs}

    # Determine which internal buffers are referenced by at least one stage
    referenced_buf_ids: set[int] = set()
    for st in raw_stages:
        for arg in st.get("args", []):
            if arg.get("kind") == "buffer":
                cur = int(arg["buf"])
                while cur < len(raw_buffers) and cur not in referenced_buf_ids:
                    referenced_buf_ids.add(cur)
                    b = raw_buffers[cur]
                    if b.get("kind") == "subview":
                        cur = int(b["base"])
                    else:
                        break

    # Layout referenced internal allocations in a single 256B-aligned persistent arena
    internal_specs: list[InternalBufferSpec] = []
    arena_cursor = 0
    for bi, b in enumerate(raw_buffers):
        if b.get("kind") != "internal":
            continue
        if raw_stages and any("args" in s for s in raw_stages) and bi not in referenced_buf_ids:
            continue
        elem = str(b["elem"])
        ext = int(b["extent"])
        nbytes = max(32, ext * ELEM_BYTES[elem])
        arena_cursor = _align_up(arena_cursor, _INTERNAL_ALIGN)
        internal_specs.append(
            InternalBufferSpec(
                buffer_index=bi,
                alloc_id=int(b["alloc_id"]),
                name=str(b["name"]),
                elem=elem,
                extent=ext,
                nbytes=nbytes,
                alignment=_INTERNAL_ALIGN,
                arena_offset=arena_cursor,
            )
        )
        arena_cursor += nbytes
    total_internal_bytes = _align_up(arena_cursor, _INTERNAL_ALIGN) if internal_specs else 0
    internal_by_alloc_id = {ib.alloc_id: ib for ib in internal_specs}

    stage_plans: list[StageLaunchPlan] = []
    for st in raw_stages:
        art_path = Path(st["artifact"])
        if not art_path.is_absolute():
            art_path = (manifest_path.parent / art_path).resolve()
        launch = st.get("launch")
        if launch is not None:
            grid = (int(launch["grid"][0]), int(launch["grid"][1]), int(launch["grid"][2]))
            block = (int(launch["block"][0]), int(launch["block"][1]), int(launch["block"][2]))
            smem = int(launch.get("dynamic_smem", 0))
        else:
            grid = (1, 1, 1)
            block = (1, 1, 1)
            smem = 0

        kind = str(st.get("kind") or ("stage_launch" if st["state"] == "lowered" else "serial"))
        tensor_maps = st.get("tensor_maps")
        st_args = st.get("args")
        st_bindings = tuple(st.get("bindings", []))
        raw_abi = st.get("argument_abi")
        if raw_abi is not None:
            abi = tuple(str(a) for a in raw_abi)
        elif st_args is not None:
            def _default_arg_abi(a: dict[str, Any]) -> str:
                if a.get("kind") == "buffer":
                    return "pointer"
                if a.get("kind") == "float":
                    pspec = pub_by_param.get(int(a["param"]))
                    return pspec.elem if (pspec is not None and pspec.elem) else "f32"
                return "index64"

            abi = tuple(_default_arg_abi(a) for a in st_args)
        else:
            abi = ()

        non_tm_abi = [a for a in abi if a != "tensormap"]
        tm_count = sum(1 for a in abi if a == "tensormap")
        if tm_count > 0:
            if not isinstance(tensor_maps, dict) or len(tensor_maps.get("maps", [])) != tm_count:
                raise Rejected(
                    f"Stage {st['id']!r} argument_abi expects {tm_count} tensormaps, "
                    f"but manifest tensor_maps has {len(tensor_maps.get('maps', [])) if isinstance(tensor_maps, dict) else 0}",
                    code="invalid_manifest",
                )

        bound: list[BoundArgument] = []
        if st_args is not None and raw_buffers:
            for idx_a, arg in enumerate(st_args):
                abi_tok = non_tm_abi[idx_a] if idx_a < len(non_tm_abi) else (
                    "pointer" if arg.get("kind") == "buffer" else "index64"
                )
                if arg.get("kind") == "buffer":
                    bi = int(arg["buf"])
                    b_raw = raw_buffers[bi]
                    rb = resolve_buffer_info(raw_buffers, bi)
                    off_bytes = int(rb["offset"]) * ELEM_BYTES[rb["elem"]]
                    view_nbytes = int(rb["len"]) * ELEM_BYTES[rb["elem"]]
                    is_sv = b_raw.get("kind") == "subview"
                    if rb["is_internal"]:
                        aid = int(rb["alloc_id"])
                        ib = internal_by_alloc_id.get(aid)
                        base_ptr = internal_base_addrs.get(aid) if internal_base_addrs is not None else None
                        eff_ptr = (base_ptr + off_bytes) if base_ptr is not None else None
                        bound.append(
                            BoundArgument(
                                abi=abi_tok,
                                kind="subview" if is_sv else "internal_buffer",
                                value=eff_ptr,
                                name=ib.name if ib is not None else b_raw.get("name"),
                                alloc_id=aid,
                                offset_bytes=off_bytes,
                                view_nbytes=view_nbytes,
                            )
                        )
                    else:
                        pidx = int(rb["param"])
                        pspec = pub_by_param.get(pidx)
                        pname = pspec.name if pspec is not None else b_raw.get("name")
                        base_ptr = _extract_device_ptr(_lookup_key(buffers, pidx, pname))
                        eff_ptr = (base_ptr + off_bytes) if base_ptr is not None else None
                        bound.append(
                            BoundArgument(
                                abi=abi_tok,
                                kind="subview" if is_sv else "public_buffer",
                                value=eff_ptr,
                                name=pname,
                                param=pidx,
                                offset_bytes=off_bytes,
                                view_nbytes=view_nbytes,
                            )
                        )
                elif arg.get("kind") == "float":
                    pidx = int(arg["param"])
                    pspec = pub_by_param.get(pidx)
                    pname = pspec.name if pspec is not None else None
                    sval = _lookup_key(scalars, pidx, pname)
                    bound.append(
                        BoundArgument(
                            abi=abi_tok,
                            kind="float_scalar",
                            value=float(sval) if sval is not None else None,
                            name=pname,
                            param=pidx,
                        )
                    )
                else:
                    ik = arg.get("index_kind")
                    if ik == "const":
                        bound.append(
                            BoundArgument(abi=abi_tok, kind="const", value=int(arg["value"]))
                        )
                    elif ik == "arg":
                        pidx = int(arg["param"])
                        pspec = pub_by_param.get(pidx)
                        pname = pspec.name if pspec is not None else None
                        sval = _lookup_key(scalars, pidx, pname)
                        bound.append(
                            BoundArgument(
                                abi=abi_tok,
                                kind="scalar",
                                value=int(sval) if sval is not None else None,
                                name=pname,
                                param=pidx,
                            )
                        )
                    elif ik == "scaled":
                        pidx = int(arg["param"])
                        stride = int(arg["stride"])
                        pspec = pub_by_param.get(pidx)
                        pname = pspec.name if pspec is not None else None
                        sval = _lookup_key(scalars, pidx, pname)
                        bound.append(
                            BoundArgument(
                                abi=abi_tok,
                                kind="scaled",
                                value=(int(sval) * stride) if sval is not None else None,
                                name=pname,
                                param=pidx,
                                stride=stride,
                            )
                        )
        elif st_bindings:
            # Fallback for legacy native_launch manifests that only carry `bindings`
            for idx_b, bnd in enumerate(st_bindings):
                abi_tok = non_tm_abi[idx_b] if idx_b < len(non_tm_abi) else "index64"
                if "index" in bnd:
                    bound.append(BoundArgument(abi=abi_tok, kind="const", value=int(bnd["index"])))
                elif "argument" in bnd:
                    arg_i = int(bnd["argument"])
                    if abi_tok == "pointer":
                        ptr = _extract_device_ptr(_lookup_key(buffers, arg_i, None))
                        bound.append(BoundArgument(abi=abi_tok, kind="public_buffer", value=ptr, param=arg_i))
                    else:
                        sval = _lookup_key(scalars, arg_i, None)
                        bound.append(
                            BoundArgument(
                                abi=abi_tok,
                                kind="scalar",
                                value=int(sval) if sval is not None else None,
                                param=arg_i,
                            )
                        )

        if tm_count > 0 and isinstance(tensor_maps, dict):
            for tm_desc in tensor_maps.get("maps", []):
                bound.append(
                    BoundArgument(
                        abi="tensormap",
                        kind="tensormap",
                        value=dict(tm_desc),
                        name=str(tm_desc.get("operand", "tma")),
                    )
                )

        stage_plans.append(
            StageLaunchPlan(
                stage_id=str(st["id"]),
                symbol=str(st["symbol"]),
                kind=kind,
                state=str(st["state"]),
                policy=str(st.get("policy", "exact")),
                stage_identity=str(st.get("stage_identity", "")),
                artifact_path=art_path,
                grid=grid,
                block=block,
                dynamic_smem=smem,
                argument_abi=abi,
                bound_arguments=tuple(bound),
                tensor_maps=tensor_maps,
                tensor_map_passing=st.get("tensor_map_passing"),
                subgraph_binding=st.get("subgraph_binding"),
                bindings=st_bindings,
                cooperative=bool(launch and launch.get("cooperative")),
            )
        )

    plan = LaunchPlan(
        build_dir=manifest_path.parent,
        manifest_path=manifest_path,
        target=str(manifest.get("target", "h100@v0")),
        problem_identity=str(manifest.get("problem_identity", "")),
        candidate_identity=str(manifest.get("candidate_identity", "")),
        public_params=pub_specs,
        internal_buffers=tuple(internal_specs),
        stages=tuple(stage_plans),
        total_internal_bytes=total_internal_bytes,
        contract=_parse_caller_contract(manifest["contract"]) if "contract" in manifest else CallerContractSpec(),
    )
    if buffers is not None or scalars is not None:
        check_caller_contract(plan, buffers, scalars)
    return plan


def compile_stage_mlir_to_cubin(
    stage_plan: StageLaunchPlan,
    out_dir: Path | str,
    *,
    target: str = "h100@v0",
    optimization_recipe: str = "baseline",
    pins_path: Path | str | None = None,
) -> Path:
    """Compile one emitted stage `.mlir` artifact to `.ptx` and `.cubin` using KCert's pinned NVVM toolchain.

    Lazily imports `runtime.backend.mlir_nvvm`, `runtime.profiles`, and `runtime.toolchain`.
    """
    from runtime import profiles
    from runtime.backend import mlir_nvvm
    from runtime import toolchain
    from runtime.toolchain import PINS

    pins_file = Path(pins_path).resolve() if pins_path is not None else PINS
    pins = json.loads(pins_file.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, target)
    tools, _, toolchain_record = toolchain.backend_toolchain(
        resolved, lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("mlir_opt", "ptxas"))
    mlir_opt, ptxas = tools["mlir_opt"], tools["ptxas"]

    dest = Path(out_dir).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    cubin_path = dest / f"{stage_plan.stage_id}.cubin"
    # The tools this cubin trusted (#1626): path, source, version, sha256 and tested/untested.
    (dest / f"{stage_plan.stage_id}.toolchain.json").write_text(
        json.dumps({"schema": "kcert.stage-toolchain/v1", "target": target, "pins_sha256":
                    hashlib.sha256(pins_file.read_bytes()).hexdigest(), **toolchain_record}, indent=2) + "\n",
        encoding="utf-8")
    nvvm_path = dest / f"{stage_plan.stage_id}.nvvm.mlir"
    asm_path = dest / f"{stage_plan.stage_id}.asm.mlir"
    ptx_path = dest / f"{stage_plan.stage_id}.ptx"

    pipeline = mlir_nvvm.lowering_pipeline(optimization_recipe, target)
    flags = mlir_nvvm.ptxas_flags(target)
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    subprocess.run(
        [str(mlir_opt), str(stage_plan.artifact_path), f"--pass-pipeline={pipeline}", "-o", str(nvvm_path)],
        check=True,
        capture_output=True,
        env=env,
    )
    if stage_plan.dynamic_smem > 49152:
        mlir_nvvm.externalize_dynamic_shared_memory(nvvm_path)
    if stage_plan.tensor_maps and any(a == "tensormap" for a in stage_plan.argument_abi):
        # Grid-constant TMA descriptors for H100 WGMMA TMA-RNE kernels when indicated
        if stage_plan.tensor_map_passing == "grid-constant":
            mlir_nvvm.grid_constant_tensor_maps(nvvm_path, stage_plan.symbol, list(stage_plan.argument_abi))
    subprocess.run(
        [
            str(mlir_opt),
            str(nvvm_path),
            f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
            "-o",
            str(asm_path),
        ],
        check=True,
        capture_output=True,
        env=env,
    )
    ptx = mlir_nvvm.extract_ptx(asm_path.read_text(encoding="utf-8"))
    ptx_path.write_bytes(ptx)
    subprocess.run(
        [str(ptxas), *flags, str(ptx_path), "-o", str(cubin_path)],
        check=True,
        capture_output=True,
        env=env,
    )
    return cubin_path


@dataclass(frozen=True)
class _PreparedStage:
    stage_id: str
    fn: ctypes.c_void_p
    grid: tuple[int, int, int]
    block: tuple[int, int, int]
    dynamic_smem: int
    c_args: tuple[Any, ...]
    param_ptrs: Any
    cooperative_binding: dict[str, Any] | None


class PreparedLaunch:
    """Pre-bound pipeline launch handle with packed CUDA arguments and resident TMA descriptors.

    Parameters
    ----------
    pipeline : CompiledPipeline
        Loaded pipeline owning the compiled stage cubins and scratch arena.
    stages : tuple[_PreparedStage, ...]
        Ordered pre-bound stage descriptors.
    cuda_graph : bool, default False
        When True (and no stage uses cooperative grid launch), lazily captures the entire
        stage sequence into a CUDA Graph on a non-blocking capture stream on the first
        `launch()` call and replays it via `cuGraphLaunch` on every call thereafter.
        Requires static buffer addresses (guaranteed by `PreparedLaunch`). Eliminates
        per-stage CPU launch overhead on multi-stage pipelines without altering kernel
        semantics or formal verification.
    """

    def __init__(
        self,
        pipeline: CompiledPipeline,
        stages: tuple[_PreparedStage, ...],
        *,
        cuda_graph: bool = False,
    ) -> None:
        self._pipeline = pipeline
        self._stages = stages
        self._cuda_graph = bool(cuda_graph) and all(st.cooperative_binding is None for st in stages)
        self._graph_exec: ctypes.c_void_p | None = None

    def _launch_stages(self, cuda: Any, check_cuda: Any, stream_ptr: Any) -> None:
        for st in self._stages:
            if st.cooperative_binding is not None:
                from runtime.launch.cooperative import launch_with_private_counter

                launch_with_private_counter(cuda, st.fn, st.cooperative_binding, st.param_ptrs, stream_ptr)
                continue
            check_cuda(
                cuda.cuLaunchKernel(
                    st.fn,
                    st.grid[0],
                    st.grid[1],
                    st.grid[2],
                    st.block[0],
                    st.block[1],
                    st.block[2],
                    st.dynamic_smem,
                    stream_ptr,
                    st.param_ptrs,
                    None,
                ),
                f"launch stage {st.stage_id}",
            )

    def _ensure_graph(self, cuda: Any, check_cuda: Any) -> ctypes.c_void_p:
        if self._graph_exec is not None:
            return self._graph_exec
        cap_stream = ctypes.c_void_p()
        graph = ctypes.c_void_p()
        graph_exec = ctypes.c_void_p()
        cuda.cuStreamCreate.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint]
        cuda.cuStreamCreate.restype = ctypes.c_int
        cuda.cuStreamDestroy_v2.argtypes = [ctypes.c_void_p]
        cuda.cuStreamDestroy_v2.restype = ctypes.c_int
        cuda.cuStreamBeginCapture_v2.argtypes = [ctypes.c_void_p, ctypes.c_int]
        cuda.cuStreamBeginCapture_v2.restype = ctypes.c_int
        cuda.cuStreamEndCapture.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
        cuda.cuStreamEndCapture.restype = ctypes.c_int
        cuda.cuGraphDestroy.argtypes = [ctypes.c_void_p]
        cuda.cuGraphDestroy.restype = ctypes.c_int
        cuda.cuGraphLaunch.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        cuda.cuGraphLaunch.restype = ctypes.c_int
        cuda.cuGraphExecDestroy.argtypes = [ctypes.c_void_p]
        cuda.cuGraphExecDestroy.restype = ctypes.c_int
        check_cuda(cuda.cuStreamCreate(ctypes.byref(cap_stream), 1), "create capture stream")  # CU_STREAM_NON_BLOCKING
        capturing = False
        try:
            # CU_STREAM_CAPTURE_MODE_THREAD_LOCAL = 1
            check_cuda(cuda.cuStreamBeginCapture_v2(cap_stream, 1), "begin CUDA graph capture")
            capturing = True
            self._launch_stages(cuda, check_cuda, cap_stream)
            capturing = False
            check_cuda(cuda.cuStreamEndCapture(cap_stream, ctypes.byref(graph)), "end CUDA graph capture")
            try:
                cuda.cuGraphInstantiateWithFlags.argtypes = [
                    ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_uint64,
                ]
                cuda.cuGraphInstantiateWithFlags.restype = ctypes.c_int
                check_cuda(
                    cuda.cuGraphInstantiateWithFlags(ctypes.byref(graph_exec), graph, 0),
                    "instantiate CUDA graph",
                )
            except AttributeError:
                cuda.cuGraphInstantiate_v2.argtypes = [
                    ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p,
                    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t,
                ]
                cuda.cuGraphInstantiate_v2.restype = ctypes.c_int
                check_cuda(
                    cuda.cuGraphInstantiate_v2(ctypes.byref(graph_exec), graph, None, None, 0),
                    "instantiate CUDA graph",
                )
        finally:
            if capturing and cap_stream.value:
                cuda.cuStreamEndCapture(cap_stream, ctypes.byref(graph))
            if graph.value:
                cuda.cuGraphDestroy(graph)
            if cap_stream.value:
                cuda.cuStreamDestroy_v2(cap_stream)
        self._graph_exec = graph_exec
        return graph_exec

    def close(self) -> None:
        if self._graph_exec is not None and self._graph_exec.value:
            try:
                cuda, _, _ = self._pipeline._require_cuda()
                cuda.cuGraphExecDestroy(self._graph_exec)
            except Exception:
                pass
            self._graph_exec = None

    def __del__(self) -> None:
        self.close()

    def launch(self, *, stream: Any = None) -> None:
        """Launch all pre-bound stages in order on `stream` without re-reading the manifest."""
        if not self._pipeline._loaded:
            raise RuntimeError("CompiledPipeline is not loaded (or has been closed)")
        cuda, check_cuda, _ = self._pipeline._require_cuda()
        stream_ptr = ctypes.c_void_p(int(stream)) if isinstance(stream, int) else stream
        if self._cuda_graph:
            graph_exec = self._ensure_graph(cuda, check_cuda)
            check_cuda(cuda.cuGraphLaunch(graph_exec, stream_ptr), "launch CUDA graph")
            return
        self._launch_stages(cuda, check_cuda, stream_ptr)


class CompiledPipeline:
    """Compiled KCert pipeline backed by `manifest.json`, persistent scratch arena, and CUDA driver launches.

    Can be inspected on CPU via `from_build(..., compile_cubins=False)` or compiled/launched on GPU.
    """

    def __init__(
        self,
        plan: LaunchPlan,
        *,
        cubins: dict[str, Path] | None = None,
    ) -> None:
        self.plan = plan
        self.cubins: dict[str, Path] = dict(cubins or {})
        self._modules: dict[str, ctypes.c_void_p] = {}
        self._functions: dict[str, ctypes.c_void_p] = {}
        self._scratch_ptr: int = 0
        self._internal_addrs: dict[int, int] = {}
        self._owned_tma_ptrs: list[int] = []
        self._owned_primary_dev: int | None = None
        self._loaded = False

    @classmethod
    def from_build(
        cls,
        build_dir_or_manifest: Path | str,
        *,
        cubin_dir: Path | str | None = None,
        optimization_recipe: str = "baseline",
        pins_path: Path | str | None = None,
        allow_serial: bool = False,
        compile_cubins: bool = True,
    ) -> CompiledPipeline:
        plan = prepare_launch_plan(build_dir_or_manifest, allow_serial=allow_serial)
        cubins: dict[str, Path] = {}
        if compile_cubins:
            out = Path(cubin_dir).resolve() if cubin_dir is not None else (plan.build_dir / "cubins")
            for st in plan.stages:
                cubins[st.stage_id] = compile_stage_mlir_to_cubin(
                    st,
                    out,
                    target=plan.target,
                    optimization_recipe=optimization_recipe,
                    pins_path=pins_path,
                )
        return cls(plan, cubins=cubins)

    def _require_cuda(self):
        from runtime.launch.launch_wrapper import check_cuda, configure_dynamic_shared_memory, cuda

        if cuda is None:
            raise RuntimeError("CUDA driver unavailable")
        return cuda, check_cuda, configure_dynamic_shared_memory

    def _ensure_cuda_context(self, cuda: Any, check_cuda: Any) -> None:
        """Ensure a CUDA context is current on this thread, retaining device 0's primary context if needed."""
        ctx = ctypes.c_void_p()
        cuda.cuCtxGetCurrent.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
        cuda.cuCtxGetCurrent.restype = ctypes.c_int
        rc = cuda.cuCtxGetCurrent(ctypes.byref(ctx))
        if rc == 0 and ctx.value:
            return
        if rc == 3:  # CUDA_ERROR_NOT_INITIALIZED
            cuda.cuInit.argtypes = [ctypes.c_uint]
            cuda.cuInit.restype = ctypes.c_int
            check_cuda(cuda.cuInit(0), "initialize CUDA driver")
            rc = cuda.cuCtxGetCurrent(ctypes.byref(ctx))
            if rc == 0 and ctx.value:
                return
        elif rc != 0:
            check_cuda(rc, "query current CUDA context")
        dev = ctypes.c_int()
        cuda.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
        cuda.cuDeviceGet.restype = ctypes.c_int
        check_cuda(cuda.cuDeviceGet(ctypes.byref(dev), 0), "get CUDA device 0")
        cuda.cuDevicePrimaryCtxRetain.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_int]
        cuda.cuDevicePrimaryCtxRetain.restype = ctypes.c_int
        check_cuda(cuda.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev.value), "retain CUDA primary context")
        cuda.cuCtxSetCurrent.argtypes = [ctypes.c_void_p]
        cuda.cuCtxSetCurrent.restype = ctypes.c_int
        check_cuda(cuda.cuCtxSetCurrent(ctx), "set CUDA primary context")
        self._owned_primary_dev = int(dev.value)

    def load(self) -> None:
        """Load compiled cubins into the current CUDA context and allocate persistent scratch arena once."""
        if self._loaded:
            return
        cuda, check_cuda, configure_dynamic_shared_memory = self._require_cuda()
        if not self.cubins:
            raise RuntimeError("No cubins compiled; call CompiledPipeline.from_build(..., compile_cubins=True)")
        self._ensure_cuda_context(cuda, check_cuda)
        cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
        cuda.cuModuleLoadData.restype = ctypes.c_int
        cuda.cuModuleGetFunction.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]
        cuda.cuModuleGetFunction.restype = ctypes.c_int

        for st in self.plan.stages:
            cubin_bytes = self.cubins[st.stage_id].read_bytes()
            mod = ctypes.c_void_p()
            fn = ctypes.c_void_p()
            check_cuda(cuda.cuModuleLoadData(ctypes.byref(mod), cubin_bytes), f"load cubin {st.stage_id}")
            check_cuda(
                cuda.cuModuleGetFunction(ctypes.byref(fn), mod, st.symbol.encode("ascii")),
                f"get entry {st.symbol}",
            )
            if st.dynamic_smem > 0:
                configure_dynamic_shared_memory(fn, st.dynamic_smem)
            self._modules[st.stage_id] = mod
            self._functions[st.stage_id] = fn

        if self.plan.total_internal_bytes > 0:
            ptr = ctypes.c_uint64()
            check_cuda(
                cuda.cuMemAlloc_v2(ctypes.byref(ptr), self.plan.total_internal_bytes),
                "allocate persistent internal scratch arena",
            )
            self._scratch_ptr = int(ptr.value)
            # Zero-initialize once at setup (no per-call cudaMemset; sound under persistent scratch semantics)
            if hasattr(cuda, "cuMemsetD8_v2"):
                cuda.cuMemsetD8_v2.argtypes = [ctypes.c_uint64, ctypes.c_ubyte, ctypes.c_size_t]
                cuda.cuMemsetD8_v2.restype = ctypes.c_int
                check_cuda(
                    cuda.cuMemsetD8_v2(self._scratch_ptr, 0, self.plan.total_internal_bytes),
                    "initialize persistent internal scratch arena",
                )
            self._internal_addrs = {
                ib.alloc_id: self._scratch_ptr + ib.arena_offset for ib in self.plan.internal_buffers
            }
        self._loaded = True

    def _bind_stage_arguments(
        self,
        stage: StageLaunchPlan,
        *,
        buffers: Mapping[str | int, Any],
        scalars: Mapping[str | int, int | float] | None = None,
    ) -> tuple[BoundArgument, ...]:
        """Resolve runtime buffer pointers and scalars against the cached stage launch plan."""
        bound: list[BoundArgument] = []
        for ba in stage.bound_arguments:
            if ba.kind == "internal_buffer" or (ba.kind == "subview" and ba.alloc_id is not None):
                base_ptr = self._internal_addrs.get(ba.alloc_id) if ba.alloc_id is not None else None
                eff_ptr = (base_ptr + ba.offset_bytes) if base_ptr is not None else None
                bound.append(replace(ba, value=eff_ptr))
            elif ba.kind == "public_buffer" or (ba.kind == "subview" and ba.param is not None):
                base_ptr = _extract_device_ptr(_lookup_key(buffers, ba.param, ba.name))
                eff_ptr = (base_ptr + ba.offset_bytes) if base_ptr is not None else None
                bound.append(replace(ba, value=eff_ptr))
            elif ba.kind == "scalar":
                sval = _lookup_key(scalars, ba.param, ba.name)
                bound.append(
                    BoundArgument(
                        abi=ba.abi,
                        kind=ba.kind,
                        value=int(sval) if sval is not None else None,
                        name=ba.name,
                        param=ba.param,
                    )
                )
            elif ba.kind == "float_scalar":
                sval = _lookup_key(scalars, ba.param, ba.name)
                bound.append(
                    BoundArgument(
                        abi=ba.abi,
                        kind=ba.kind,
                        value=float(sval) if sval is not None else None,
                        name=ba.name,
                        param=ba.param,
                    )
                )
            elif ba.kind == "scaled":
                sval = _lookup_key(scalars, ba.param, ba.name)
                bound.append(
                    BoundArgument(
                        abi=ba.abi,
                        kind=ba.kind,
                        value=(int(sval) * int(ba.stride or 1)) if sval is not None else None,
                        name=ba.name,
                        param=ba.param,
                        stride=ba.stride,
                    )
                )
            else:
                bound.append(ba)
        return tuple(bound)

    def prepare(
        self,
        buffers: Mapping[str | int, Any],
        scalars: Mapping[str | int, int | float] | None = None,
        *,
        cuda_graph: bool = False,
        check_values: bool = False,
    ) -> PreparedLaunch:
        """Bind runtime buffers/scalars once in memory and pack CUDA launch arguments.

        Set `cuda_graph=True` to capture and replay the bound stage sequence as a CUDA Graph
        (recommended for multi-stage pipelines with static buffer addresses; automatically
        falls back to sequential launches if any stage requires cooperative launch).

        Always runs `check_caller_contract`. Value premises are the caller's obligation unless
        `check_values=True`, which scans the premised tensors once, here: later in-place writes
        before `PreparedLaunch.launch()` are not checked.
        """
        self.load()
        scratch_range = (
            (self._scratch_ptr, self._scratch_ptr + self.plan.total_internal_bytes) if self._scratch_ptr else None
        )
        check_caller_contract(self.plan, buffers, scalars, scratch_range=scratch_range)
        if check_values:
            check_value_premises(self.plan, buffers)
        cuda, check_cuda, _ = self._require_cuda()
        pub_by_param = {p.param: p for p in self.plan.public_params}
        int_by_aid = {ib.alloc_id: ib for ib in self.plan.internal_buffers}
        prepared_stages: list[_PreparedStage] = []

        for st in self.plan.stages:
            fn = self._functions[st.stage_id]
            bound_args = self._bind_stage_arguments(st, buffers=buffers, scalars=scalars)
            c_args: list[Any] = []
            non_tm_args = [ba for ba in bound_args if ba.abi != "tensormap"]
            tm_args = [ba for ba in bound_args if ba.abi == "tensormap"]
            for ba in non_tm_args:
                if ba.value is None:
                    raise ValueError(f"Unbound argument {ba.name or ba.param!r} in stage {st.stage_id!r}")
                if ba.abi in ("pointer", "index64", "i64"):
                    c_args.append(ctypes.c_uint64(int(ba.value)))
                elif ba.abi == "i32":
                    c_args.append(ctypes.c_uint32(int(ba.value)))
                elif ba.abi == "i16":
                    c_args.append(ctypes.c_uint16(int(ba.value)))
                elif ba.abi == "i8":
                    c_args.append(ctypes.c_uint8(int(ba.value)))
                elif ba.abi in ("f32", "f16", "bf16"):
                    c_args.append(_float_to_c_arg(ba.abi, ba.value))
                else:
                    raise ValueError(f"Unsupported argument ABI {ba.abi!r}")

            arg_addresses = [ctypes.addressof(value) for value in c_args]
            if tm_args and isinstance(st.tensor_maps, dict):
                from runtime.launch.tensor_map import encode as encode_tensor_map, tensor_map_parameters

                stage_caller_args: list[dict[str, Any]] = []
                stage_allocs: list[dict[str, Any]] = []
                addr_map: dict[int, int] = {}
                for a_idx, ba in enumerate(non_tm_args):
                    if ba.abi == "pointer":
                        addr = int(ba.value)
                        if ba.alloc_id is not None and ba.alloc_id in int_by_aid:
                            sz = int(int_by_aid[ba.alloc_id].nbytes)
                        elif ba.param is not None and ba.param in pub_by_param and pub_by_param[ba.param].nbytes:
                            sz = int(pub_by_param[ba.param].nbytes or 0)
                        else:
                            sz = 0
                        if not 0 <= ba.offset_bytes <= sz:
                            raise ValueError(f"Tensor map view offset outside its allocation in stage {st.stage_id!r}")
                        sz -= ba.offset_bytes
                        if ba.view_nbytes is not None:
                            sz = min(sz, ba.view_nbytes)
                        stage_allocs.append({"identity": a_idx, "base": addr, "virtual_base": addr, "size": sz})
                        addr_map[a_idx] = addr
                        stage_caller_args.append({"allocation": a_idx, "offset": 0, "stride": 1})
                    elif ba.abi in ("f32", "f16", "bf16"):
                        stage_caller_args.append({"float_bits": _float_to_bits(ba.abi, ba.value)})
                    else:
                        stage_caller_args.append({"integer": int(ba.value)})
                desc = {
                    "entry_point": st.symbol,
                    "argument_abi": list(st.argument_abi),
                    "block_dim": list(st.block),
                    "grid_dim": list(st.grid),
                    "dynamic_smem_bytes": st.dynamic_smem,
                    "smem_optin": st.dynamic_smem > 0,
                    "tensor_maps": st.tensor_maps,
                    "tensor_map_passing": st.tensor_map_passing,
                }
                stage_caller = {"arguments": stage_caller_args, "allocations": stage_allocs}
                for tm_params in tensor_map_parameters(desc, stage_caller, addr_map):
                    encoded = encode_tensor_map(cuda, tm_params)
                    if st.tensor_map_passing == "grid-constant":
                        cell = ctypes.create_string_buffer(len(encoded) + 63)
                        address = (ctypes.addressof(cell) + 63) & ~63
                        ctypes.memmove(address, encoded, len(encoded))
                    else:
                        cell = ctypes.c_uint64()
                        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(cell), len(encoded)), "allocate tensor map")
                        self._owned_tma_ptrs.append(int(cell.value))
                        host = ctypes.create_string_buffer(encoded)
                        check_cuda(cuda.cuMemcpyHtoD_v2(cell.value, host, len(encoded)), "copy tensor map")
                        address = ctypes.addressof(cell)
                    c_args.append(cell)
                    arg_addresses.append(address)

            c_args_tuple = tuple(c_args)
            cooperative_binding = None
            if st.cooperative:
                from runtime.launch.cooperative import check_driver_grid, device_multiprocessors

                cooperative_binding = {"grid_dim": st.grid, "block_dim": st.block,
                                       "dynamic_smem_bytes": st.dynamic_smem}
                check_driver_grid(cuda, fn, cooperative_binding, device_multiprocessors(cuda))
            param_ptrs = (ctypes.c_void_p * len(arg_addresses))(*arg_addresses)
            prepared_stages.append(
                _PreparedStage(
                    stage_id=st.stage_id,
                    fn=fn,
                    grid=st.grid,
                    block=st.block,
                    dynamic_smem=st.dynamic_smem,
                    c_args=c_args_tuple,
                    param_ptrs=param_ptrs,
                    cooperative_binding=cooperative_binding,
                )
            )
        return PreparedLaunch(self, tuple(prepared_stages), cuda_graph=cuda_graph)

    def launch(
        self,
        buffers: Mapping[str | int, Any],
        scalars: Mapping[str | int, int | float] | None = None,
        *,
        stream: Any = None,
        check_values: bool = False,
    ) -> None:
        """Launch all pipeline stages in order on `stream` (CUDA driver stream handle or None)."""
        self.prepare(buffers, scalars, check_values=check_values).launch(stream=stream)

    def close(self) -> None:
        if not self._loaded and not self._scratch_ptr and not self._modules:
            return
        try:
            cuda, _, _ = self._require_cuda()
        except RuntimeError:
            return
        cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
        cuda.cuModuleUnload.restype = ctypes.c_int
        for mod in self._modules.values():
            if mod.value:
                cuda.cuModuleUnload(mod)
        self._modules.clear()
        self._functions.clear()
        if self._scratch_ptr:
            cuda.cuMemFree_v2(self._scratch_ptr)
            self._scratch_ptr = 0
            self._internal_addrs.clear()
        for ptr in self._owned_tma_ptrs:
            cuda.cuMemFree_v2(ptr)
        self._owned_tma_ptrs.clear()
        self._loaded = False
        if self._owned_primary_dev is not None:
            dev = self._owned_primary_dev
            self._owned_primary_dev = None
            try:
                cuda.cuDevicePrimaryCtxRelease_v2.argtypes = [ctypes.c_int]
                cuda.cuDevicePrimaryCtxRelease_v2.restype = ctypes.c_int
                cuda.cuDevicePrimaryCtxRelease_v2(dev)
            except AttributeError:
                cuda.cuDevicePrimaryCtxRelease.argtypes = [ctypes.c_int]
                cuda.cuDevicePrimaryCtxRelease.restype = ctypes.c_int
                cuda.cuDevicePrimaryCtxRelease(dev)

    def __enter__(self) -> CompiledPipeline:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


__all__ = [
    "BoundArgument",
    "BufferContractSpec",
    "CallerContractSpec",
    "CompiledPipeline",
    "InternalBufferSpec",
    "LaunchPlan",
    "PreparedLaunch",
    "PublicParamSpec",
    "ScalarContractSpec",
    "StageLaunchPlan",
    "check_caller_contract",
    "check_value_premises",
    "compile_stage_mlir_to_cubin",
    "load_build_manifest",
    "prepare_launch_plan",
]
