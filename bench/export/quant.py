"""Quantization kernel and multi-stage pipeline exporters to `kcert.program/v1`.

Reuses `runtime.export.program_builder` (`ProgramBuilder`, `ExportedProgram`,
`StageScheduleHint`) and supports:
- Packed integer (`i8`/`i16`/`i32`/`i64`) + `f16`/`f32` memrefs and LUT buffers
- Both `kcert.source-contract/v1` and `kcert.source-contract/v2` (`values` premises,
  `initialized` clauses, `separations`, alignments, `readable`/`writable`/`state`
  roles, and numerical policies such as `exact`, `fp16-rounded-dot/v1`,
  `fp32-rounded-dot/v1`, `a100-tf32-mma/v1`)
- Literal and dynamic scalar bounds (preserving `[lower, upper]` when required by
  `loop.vectorize` or when `preserve_literal_bounds=True`)
- Multi-stage quantization pipelines (e.g. GPTQ `pass1` -> `reduce`, or
  dequantize -> GEMM/GEMV) with internal `memref.alloc()` scratch promotion
- Convenience loaders for all benchmark and study quantization families
  (`awq_dequantize`, `awq_gemv`, `bitnet_ternary`, `torque_awq`, `torque_gptq`,
  `torque_nf4`, and `study/torque-nf4-*`).
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field, replace
import gzip
import json
from pathlib import Path
import re
from typing import Any, Callable, Mapping, Sequence

from runtime.export.program_builder import (
    ExportedProgram,
    ProgramBuilder,
    parse_stage_memref_type,
    sanitize_ident,
    unwrap_stage_source,
)

_ROOT = Path(__file__).resolve().parents[2]

_ELEM_BYTES: dict[str, int] = {
    "i8": 1,
    "i16": 2,
    "f16": 2,
    "i32": 4,
    "f32": 4,
    "i64": 8,
}

_GPU_FUNC_HEADER_RE = re.compile(
    r"\b(?:gpu|func)\.func\s+@[A-Za-z0-9_.$-]+\s*\((?:[^()]*|\([^()]*\))*\)\s*(?:kernel\s*)?(?:attributes\s*\{([^{}]*)\}\s*)?\{"
)
_KNOWN_DIM_ATTR_RE = re.compile(
    r"\b(known_(?:grid|block)_size\s*=\s*array<i32:\s*[^>]+>)"
)

_QUANT_PROBLEMS: tuple[str, ...] = (
    "awq_dequantize",
    "awq_gemv",
    "bitnet_ternary",
    "torque_awq",
    "torque_gptq",
    "torque_nf4",
    "torque_nf4_lookup",
    "torque_nf4_captures",
    "torque_nf4_fp32",
    "torque_nf4_source",
)


@dataclass(frozen=True)
class QuantStageSpec:
    """Declarative specification for one stage in a multi-stage quantization pipeline."""

    stage_id: str
    source: bytes | str | Path
    contract: Mapping[str, Any] | str | Path
    bindings: Sequence[Any]
    policy: str = "exact"
    steps: Sequence[Any] = ()
    skip_if_zero: str | None = None
    marker: bytes | None = None
    notes: Mapping[str, Any] = field(default_factory=dict)
    symbol_hint: str | None = None


def list_quant_problems() -> tuple[str, ...]:
    """Return the supported quantization problem identifiers for `export_quant_problem`."""
    return _QUANT_PROBLEMS


def _read_bytes_maybe_gz(path: Path) -> bytes:
    raw = path.read_bytes()
    if path.suffix == ".gz" or raw[:2] == b"\x1f\x8b":
        return gzip.decompress(raw)
    return raw


def _load_source_text(source: bytes | str | Path) -> str:
    if isinstance(source, Path):
        return _read_bytes_maybe_gz(source).decode("ascii")
    if isinstance(source, (bytes, bytearray)):
        if bytes(source[:2]) == b"\x1f\x8b":
            return gzip.decompress(bytes(source)).decode("ascii")
        return bytes(source).decode("ascii")
    return str(source)


def _load_contract_dict(contract: Mapping[str, Any] | str | Path) -> dict[str, Any]:
    if isinstance(contract, Mapping):
        return copy.deepcopy(dict(contract))
    path = Path(contract)
    return json.loads(_read_bytes_maybe_gz(path).decode("utf-8"))


def _normalize_steps(
    steps: Sequence[Any],
) -> tuple[tuple[str, list[int], list[int], list[str]], ...]:
    out: list[tuple[str, list[int], list[int], list[str]]] = []
    for step in steps:
        if isinstance(step, Mapping):
            name = str(step["name"])
            sites = [int(x) for x in step.get("sites", [])]
            ints = [int(x) for x in step.get("integers", [])]
            strs = [str(x) for x in step.get("strings", [])]
            out.append((name, sites, ints, strs))
        elif isinstance(step, (tuple, list)):
            if len(step) == 2:
                name, sites = step
                ints, strs = [], []
            elif len(step) == 3:
                name, sites, ints = step
                strs = []
            elif len(step) == 4:
                name, sites, ints, strs = step
            else:
                raise ValueError(f"Expected 2-, 3-, or 4-tuple for schedule step, got {step!r}")
            out.append(
                (
                    str(name),
                    [int(x) for x in sites],
                    [int(x) for x in ints],
                    [str(x) for x in strs],
                )
            )
        else:
            raise ValueError(f"Unsupported schedule step {step!r}")
    return tuple(out)


def _infer_buffer_role(bct: Mapping[str, Any] | None) -> tuple[str, bool, bool]:
    """Return `(role, readable, writable)` from a contract buffer clause."""
    if not bct:
        return "state", True, True
    role = bct.get("role")
    if role is not None:
        if role == "input":
            return "input", bool(bct.get("readable", True)), bool(bct.get("writable", False))
        if role == "output":
            return "output", bool(bct.get("readable", False)), bool(bct.get("writable", True))
        if role == "state":
            return "state", bool(bct.get("readable", True)), bool(bct.get("writable", True))
        raise ValueError(f"Unsupported buffer role {role!r}")
    readable = bool(bct.get("readable", False))
    writable = bool(bct.get("writable", False))
    if readable and writable:
        return "state", True, True
    if writable and not readable:
        return "output", False, True
    return "input", readable, writable


def _extract_launch_attrs(source_text: str) -> str | None:
    """Extract `known_grid_size` / `known_block_size` declaration attributes from a
    `gpu.func` or `func.func` header so `kcert.program` preserves them on serial stages.

    Workaround for `runtime/export/program_builder.py` (`unwrap_stage_source`) stripping
    function-level `attributes { ... }` headers even though `kcert/program.py` reads
    `known_block_size` and `known_grid_size` from `func.func` attributes.
    """
    m = _GPU_FUNC_HEADER_RE.search(source_text)
    if not m or not m.group(1):
        return None
    attrs = _KNOWN_DIM_ATTR_RE.findall(m.group(1))
    if not attrs:
        return None
    return ", ".join(attrs)


def _inject_func_launch_attrs(mlir_text: str, sym_to_attrs: Mapping[str, str]) -> str:
    if not sym_to_attrs:
        return mlir_text
    lines = mlir_text.splitlines()
    out: list[str] = []
    for line in lines:
        m = re.match(r"^(\s*func\.func\s+@([A-Za-z0-9_.$-]+)\(.*\))\s*\{\s*$", line)
        if m and m.group(2) in sym_to_attrs:
            out.append(f"{m.group(1)} attributes {{{sym_to_attrs[m.group(2)]}}} {{")
        else:
            out.append(line)
    return "\n".join(out) + ("\n" if mlir_text.endswith("\n") else "")


def _default_ssa_hint(raw_param: str, fallback: str) -> str:
    cleaned = raw_param.lstrip("%").strip()
    return cleaned if cleaned else fallback


def _merge_allowed_policies(
    base_policies: tuple[str, ...],
    extra_policies: Sequence[str] | None,
) -> tuple[str, ...]:
    merged = set(base_policies) | {"exact"}
    if extra_policies:
        merged.update(str(p) for p in extra_policies)
    return tuple(sorted(merged))


def _infer_contract_from_source(
    source_text: str,
    *,
    scalar_uppers: Mapping[int, int] | None = None,
    alignments: Mapping[int, int] | None = None,
    output_indices: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Build a standard `kcert.source-contract/v1` from a stage's MLIR signature.

    Used for archived study sources (e.g. `bench/quant/torque_nf4/fixtures/lookup/book-*.mlir.gz`
    or `bench/quant/torque_nf4/fixtures/captures/*-source.mlir.gz`) that do not carry an
    adjacent `contract.json` file.
    """
    unwrapped = unwrap_stage_source(source_text)
    mem_positions: list[tuple[int, int, str]] = []
    scalar_positions: list[int] = []
    for pos, (_, pty) in enumerate(unwrapped.params):
        mem = parse_stage_memref_type(pty)
        if mem is not None:
            mem_positions.append((pos, mem[0], mem[1]))
        elif pty.strip() == "index":
            scalar_positions.append(pos)
        else:
            raise ValueError(f"Unsupported parameter type {pty!r} at position {pos}")

    if output_indices is None:
        out_set = {mem_positions[-1][0]} if mem_positions else set()
    else:
        out_set = {int(i) for i in output_indices}

    align_map = {int(k): int(v) for k, v in (alignments or {}).items()}
    upper_map = {int(k): int(v) for k, v in (scalar_uppers or {}).items()}

    buffers: list[dict[str, Any]] = []
    for pos, ext, elem in mem_positions:
        elem_bytes = _ELEM_BYTES[elem]
        size_bytes = ext * elem_bytes
        is_out = pos in out_set
        align = align_map.get(pos, elem_bytes)
        buffers.append(
            {
                "argument": pos,
                "alignment": align,
                "readable": not is_out,
                "writable": is_out,
                "initialized": (
                    [{"start": ["view_offset", pos], "length": ["constant", size_bytes]}]
                    if not is_out
                    else []
                ),
            }
        )

    scalars: list[dict[str, Any]] = []
    for pos in scalar_positions:
        upper = upper_map.get(pos, 1)
        scalars.append({"argument": pos, "lower": 0, "upper": upper})

    seps: list[list[int]] = []
    for i, (pos_a, _, _) in enumerate(mem_positions):
        for pos_b, _, _ in mem_positions[i + 1 :]:
            if pos_a in out_set or pos_b in out_set:
                seps.append([pos_a, pos_b])

    return {
        "schema": "kcert.source-contract/v1",
        "scalars": scalars,
        "buffers": buffers,
        "separations": seps,
    }


# ---------------------------------------------------------------------------
# Single-stage quantization kernel exporter
# ---------------------------------------------------------------------------

def export_quant_kernel(
    source: bytes | str | Path,
    contract: Mapping[str, Any] | str | Path,
    *,
    name: str = "quant_kernel",
    policy: str = "exact",
    allowed_policies: Sequence[str] | None = None,
    steps: Sequence[Any] = (),
    auto_label: bool = True,
    stage_id: str | None = None,
    symbol_hint: str | None = None,
    notes: Mapping[str, Any] | None = None,
) -> ExportedProgram:
    """Export a single-stage quantization `gpu.func` / `func.func` + v1/v2 contract
    to `kcert.program/v1`.

    Preserves packed integer (`i8`/`i16`/`i32`/`i64`) and floating (`f16`/`f32`)
    memrefs, LUT buffers, exact parameter ordering, alignments, `readable`/`writable`,
    `initialized` clauses, `scalars`, `separations`, `state` roles, `values` premises,
    and function-level `known_grid_size`/`known_block_size` launch attributes.
    """
    source_text = _load_source_text(source)
    ct = _load_contract_dict(contract)
    unwrapped = unwrap_stage_source(source_text)

    buf_ct_by_arg = {int(b["argument"]): b for b in ct.get("buffers", [])}
    sc_ct_by_arg = {int(s["argument"]): s for s in ct.get("scalars", [])}

    builder = ProgramBuilder(name, auto_label=auto_label)
    stage_args: list[tuple[Any, ...]] = []
    pub_buf_positions: set[int] = set()

    for pos, (pname, pty) in enumerate(unwrapped.params):
        hint = _default_ssa_hint(pname, f"arg_{pos}")
        mem = parse_stage_memref_type(pty)
        if mem is not None:
            ext, elem = mem
            bct = buf_ct_by_arg.get(pos)
            role, readable, writable = _infer_buffer_role(bct)
            default_align = _ELEM_BYTES.get(elem, 4)
            align = int(bct.get("alignment", default_align)) if bct is not None else default_align
            bkey = f"arg_{pos}_{hint}"
            pub_pos = builder.add_public_buffer(
                bkey,
                ext,
                elem,
                role=role,
                alignment=align,
                ssa_hint=hint,
                meta={"readable": readable, "writable": writable},
            )
            if pub_pos != pos:
                raise RuntimeError(f"Expected public parameter position {pos}, got {pub_pos}")
            pub_buf_positions.add(pos)
            stage_args.append(("buffer", bkey))
        elif pty.strip() == "index":
            sct = sc_ct_by_arg.get(pos)
            if sct is None:
                raise ValueError(f"Missing scalar contract entry for index parameter {pos} ({pname})")
            lo = int(sct["lower"])
            hi = int(sct["upper"])
            skey = f"arg_{pos}_{hint}"
            pub_pos = builder.add_public_scalar(
                skey,
                lo,
                hi,
                default=hi,
                ssa_hint=hint,
            )
            if pub_pos != pos:
                raise RuntimeError(f"Expected public parameter position {pos}, got {pub_pos}")
            stage_args.append(("scalar", skey))
        else:
            raise ValueError(f"Unsupported quantization parameter type {pty!r} at position {pos} ({pname})")

    for pair in ct.get("separations", []):
        a_idx, b_idx = int(pair[0]), int(pair[1])
        if a_idx in pub_buf_positions and b_idx in pub_buf_positions:
            builder.add_separation(a_idx, b_idx)

    for vclause in ct.get("values", []):
        varg = int(vclause["argument"])
        if varg in pub_buf_positions:
            builder.add_value_premise(dict(vclause))

    eff_stage_id = stage_id or sanitize_ident(unwrapped.orig_symbol, default="stage", allow_dot_dash=True)
    builder.add_stage(
        eff_stage_id,
        source_text,
        stage_args,
        policy=str(policy),
        steps=_normalize_steps(steps),
        notes=dict(notes or {}),
        symbol_hint=symbol_hint or unwrapped.orig_symbol,
    )

    exported = builder.build()

    # Preserve exact buffer permissions, `initialized` clauses, and explicit separations.
    preserved_contract = copy.deepcopy(exported.contract)
    preserved_buffers: list[dict[str, Any]] = []
    for pb in preserved_contract["buffers"]:
        pos = int(pb["argument"])
        entry = dict(pb)
        bct = buf_ct_by_arg.get(pos)
        if bct is not None:
            _, readable, writable = _infer_buffer_role(bct)
            entry["readable"] = readable
            entry["writable"] = writable
            if "initialized" in bct:
                entry["initialized"] = copy.deepcopy(bct["initialized"])
        preserved_buffers.append(entry)
    preserved_contract["buffers"] = preserved_buffers

    if "separations" in ct:
        norm_seps = sorted(
            {
                (min(int(pair[0]), int(pair[1])), max(int(pair[0]), int(pair[1])))
                for pair in ct.get("separations", [])
                if int(pair[0]) != int(pair[1])
            }
        )
        preserved_contract["separations"] = [[a, b] for a, b in norm_seps]

    patched_mlir = exported.mlir
    launch_attrs = _extract_launch_attrs(source_text)
    if launch_attrs and exported.stage_hints:
        patched_mlir = _inject_func_launch_attrs(
            patched_mlir, {exported.stage_hints[0].symbol: launch_attrs}
        )

    eff_policies = _merge_allowed_policies(exported.allowed_policies, allowed_policies)
    return replace(
        exported,
        mlir=patched_mlir,
        contract=preserved_contract,
        allowed_policies=eff_policies,
    )


# ---------------------------------------------------------------------------
# Multi-stage quantization pipeline exporter
# ---------------------------------------------------------------------------

def _coerce_stage_spec(raw: Any, index: int) -> QuantStageSpec:
    if isinstance(raw, QuantStageSpec):
        return raw
    if isinstance(raw, Mapping):
        sid = raw.get("stage_id") or raw.get("name") or raw.get("id") or f"stage_{index}"
        return QuantStageSpec(
            stage_id=str(sid),
            source=raw["source"],
            contract=raw["contract"],
            bindings=raw["bindings"],
            policy=str(raw.get("policy", "exact")),
            steps=raw.get("steps", ()),
            skip_if_zero=raw.get("skip_if_zero"),
            marker=raw.get("marker"),
            notes=raw.get("notes", {}),
            symbol_hint=raw.get("symbol_hint"),
        )
    raise TypeError(f"Expected QuantStageSpec or mapping for stage {index}, got {type(raw).__name__}")


def _parse_stage_binding(
    binding: Any,
    param_ty: str,
    mem_info: tuple[int, str] | None,
) -> tuple[Any, ...]:
    """Normalize a stage argument binding into a canonical tuple.

    Supported formats:
      - ``"buf_name"`` -> ``("buffer", "buf_name", None)``
      - ``{"argument": i}`` -> shared-slot buffer or scalar
      - ``{"index": v}`` -> literal index constant
      - ``("buffer", name)``
      - ``("subview", name, offset, length)``
      - ``("scalar", name)`` / ``("scalar", name, lower, upper)``
      - ``("scaled", name, stride)``
      - ``("const", value)`` / ``("index", value)``
    """
    if isinstance(binding, str):
        if mem_info is None:
            raise ValueError(f"String buffer binding {binding!r} bound to non-memref parameter {param_ty!r}")
        return ("buffer", binding, None)
    if isinstance(binding, Mapping):
        if "index" in binding:
            return ("const", int(binding["index"]))
        if "argument" in binding:
            slot = int(binding["argument"])
            key = f"arg_{slot}"
            if mem_info is not None:
                return ("buffer", key, slot)
            if param_ty.strip() == "index":
                return ("scalar", key, slot, None)
            raise ValueError(f"Shared slot binding {binding!r} bound to unsupported type {param_ty!r}")
        raise ValueError(f"Unsupported mapping binding {binding!r}")
    if isinstance(binding, tuple):
        if not binding:
            raise ValueError("Empty tuple binding")
        kind = binding[0]
        if kind == "buffer":
            return ("buffer", str(binding[1]), None)
        if kind == "subview":
            _, bname, off, length = binding
            return ("subview", str(bname), int(off), int(length))
        if kind in ("const", "index"):
            return ("const", int(binding[1]))
        if kind == "scalar":
            if len(binding) == 2:
                return ("scalar", str(binding[1]), None, None)
            if len(binding) == 4:
                return ("scalar", str(binding[1]), None, (int(binding[2]), int(binding[3])))
            raise ValueError(f"Malformed scalar binding {binding!r}")
        if kind == "scaled":
            return ("scaled", str(binding[1]), int(binding[2]))
        raise ValueError(f"Unsupported tuple binding kind {kind!r} in {binding!r}")
    raise ValueError(f"Unsupported stage binding {binding!r}")


def _select_scaled_parent(
    scalar_name: str,
    lower: int,
    upper: int,
    candidates: list[tuple[str, int, int]],
) -> tuple[str, int] | None:
    if lower != 0 or upper <= 0:
        return None
    if not (scalar_name == "count" or scalar_name.endswith("_count")):
        return None
    ordered = sorted(
        candidates,
        key=lambda item: (0 if item[0] in ("rows", "gemm_rows") else 1, item[0]),
    )
    for pname, plo, pup in ordered:
        if pname == scalar_name or plo != 0 or pup <= 0:
            continue
        if pname not in ("rows", "gemm_rows") and not pname.endswith("_rows"):
            continue
        if upper % pup == 0:
            stride = upper // pup
            if stride > 1:
                return pname, stride
    return None


def export_quant_pipeline(
    stages: Sequence[QuantStageSpec | Mapping[str, Any]],
    *,
    name: str = "quant_pipeline",
    allowed_policies: Sequence[str] | None = None,
    auto_label: bool = True,
    preserve_internal_buffers: bool = False,
    preserve_premised_buffers: bool = True,
    preserve_literal_bounds: bool = False,
    public_inputs: Sequence[str] | None = None,
    public_outputs: Sequence[str] | None = None,
    public_state: Sequence[str] | None = None,
    buffer_extents: Mapping[str, tuple[int, str]] | None = None,
    fold_constants: bool = False,
    collapse_scaled: bool = False,
    consistent: Callable[[dict[str, int]], bool] | None = None,
) -> ExportedProgram:
    """Export a multi-stage quantization pipeline to `kcert.program/v1`.

    Handles:
    - Multi-stage packed-weight pipelines (e.g. GPTQ `pass1` -> `reduce`,
      AWQ/NF4 dequantize -> GEMM/GEMV) with named or `SourcePipeline`-style
      `{"argument": i}` / `{"index": v}` bindings
    - Internal `memref.alloc()` promotion for pure producer->consumer scratch
      buffers (overridable via `preserve_internal_buffers`, `public_outputs`,
      `public_state`, or `preserve_premised_buffers` for v2 `values` premises)
    - Literal scalar `[lower, upper]` bound preservation whenever
      `preserve_literal_bounds=True` OR a stage schedule includes `loop.vectorize`
      and its contract has `lower < upper`
    - Preservation of per-stage `known_grid_size`/`known_block_size` launch
      attributes and union of `allowed_policies`.
    """
    specs = [_coerce_stage_spec(st, idx) for idx, st in enumerate(stages)]
    if not specs:
        raise ValueError("export_quant_pipeline requires at least one stage")

    stage_sources: list[str] = []
    stage_contracts: list[dict[str, Any]] = []
    stage_unwrapped: list[Any] = []
    stage_steps: list[tuple[tuple[str, list[int], list[int], list[str]], ...]] = []
    stage_launch_attrs: list[str | None] = []
    parsed_bindings_all: list[list[tuple[Any, ...]]] = []

    buf_order: list[str] = []
    seen_bufs: set[str] = set()
    buf_shape: dict[str, tuple[int, str]] = {
        str(k): (int(v[0]), str(v[1])) for k, v in (buffer_extents or {}).items()
    }
    buf_align: dict[str, int] = {}
    buf_slot: dict[str, int | None] = {}
    buf_ssa_hint: dict[str, str] = {}
    ever_read: set[str] = set()
    ever_written: set[str] = set()
    read_before_write: set[str] = set()
    last_read_stage: dict[str, int] = {}
    last_write_stage: dict[str, int] = {}
    premised_buffers: set[str] = set()

    scalar_order: list[str] = []
    seen_scalars: set[str] = set()
    scalar_slot: dict[str, int | None] = {}
    scalar_ssa_hint: dict[str, str] = {}
    scalar_lowers: dict[str, list[int]] = {}
    scalar_uppers: dict[str, list[int]] = {}
    literal_scalar_map: dict[tuple[int, int], tuple[str, int, int, int]] = {}
    used_scalar_keys: set[str] = set()

    # Pass 1: parse sources, contracts, bindings, buffer def-use, scalar bounds
    for st_idx, spec in enumerate(specs):
        src_text = _load_source_text(spec.source)
        ct = _load_contract_dict(spec.contract)
        unwrapped = unwrap_stage_source(src_text)
        norm_steps = _normalize_steps(spec.steps)
        if len(spec.bindings) != len(unwrapped.params):
            raise ValueError(
                f"Stage {spec.stage_id!r} binding arity mismatch: got {len(spec.bindings)} "
                f"for {len(unwrapped.params)} params"
            )

        stage_sources.append(src_text)
        stage_contracts.append(ct)
        stage_unwrapped.append(unwrapped)
        stage_steps.append(norm_steps)
        stage_launch_attrs.append(_extract_launch_attrs(src_text))

        buf_ct_by_arg = {int(b["argument"]): b for b in ct.get("buffers", [])}
        sc_ct_by_arg = {int(s["argument"]): s for s in ct.get("scalars", [])}
        has_vectorize = any(step[0] == "loop.vectorize" for step in norm_steps)

        parsed_bindings: list[tuple[Any, ...]] = []
        for pos, (raw_bind, (pname, pty)) in enumerate(zip(spec.bindings, unwrapped.params)):
            mem = parse_stage_memref_type(pty)
            pb = _parse_stage_binding(raw_bind, pty, mem)
            parsed_bindings.append(pb)

            kind = pb[0]
            if kind in ("buffer", "subview"):
                bkey = pb[1]
                slot = pb[2] if kind == "buffer" else None
                if bkey not in seen_bufs:
                    seen_bufs.add(bkey)
                    buf_order.append(bkey)
                    buf_slot[bkey] = slot
                    buf_ssa_hint[bkey] = _default_ssa_hint(pname, bkey) if slot is not None else bkey
                elif slot is not None and buf_slot.get(bkey) is None:
                    buf_slot[bkey] = slot

                if mem is not None:
                    ext, elem = mem
                    if kind == "subview":
                        req_ext = int(pb[2]) + int(pb[3])
                        if bkey in buf_shape:
                            prev_ext, prev_elem = buf_shape[bkey]
                            if prev_elem != elem:
                                raise ValueError(
                                    f"Buffer {bkey!r} dtype conflict: {prev_elem!r} vs {elem!r}"
                                )
                            buf_shape[bkey] = (max(prev_ext, req_ext), elem)
                        else:
                            buf_shape[bkey] = (req_ext, elem)
                    elif bkey not in buf_shape:
                        buf_shape[bkey] = (ext, elem)
                    else:
                        prev_ext, prev_elem = buf_shape[bkey]
                        if prev_elem != elem:
                            raise ValueError(
                                f"Buffer {bkey!r} dtype conflict: {prev_elem!r} vs {elem!r}"
                            )
                        buf_shape[bkey] = (max(prev_ext, ext), elem)

                bct = buf_ct_by_arg.get(pos)
                _, is_r, is_w = _infer_buffer_role(bct)
                default_align = _ELEM_BYTES.get(mem[1], 4) if mem is not None else 4
                req_align = int(bct.get("alignment", default_align)) if bct is not None else default_align
                buf_align[bkey] = max(buf_align.get(bkey, default_align), req_align)
                if is_r:
                    if bkey not in ever_written:
                        read_before_write.add(bkey)
                    ever_read.add(bkey)
                    last_read_stage[bkey] = st_idx
                if is_w:
                    ever_written.add(bkey)
                    last_write_stage[bkey] = st_idx

            elif kind == "scalar":
                _, skey, slot, explicit_bounds = pb
                if skey not in seen_scalars:
                    seen_scalars.add(skey)
                    scalar_order.append(skey)
                    used_scalar_keys.add(skey)
                    scalar_slot[skey] = slot
                    scalar_ssa_hint[skey] = _default_ssa_hint(pname, skey) if slot is not None else skey
                elif slot is not None and scalar_slot.get(skey) is None:
                    scalar_slot[skey] = slot
                if explicit_bounds is not None:
                    lo, hi = explicit_bounds
                else:
                    sct = sc_ct_by_arg.get(pos)
                    if sct is None:
                        raise ValueError(
                            f"Missing scalar contract entry for stage {spec.stage_id!r} arg {pos}"
                        )
                    lo, hi = int(sct["lower"]), int(sct["upper"])
                scalar_lowers.setdefault(skey, []).append(lo)
                scalar_uppers.setdefault(skey, []).append(hi)

            elif kind == "scaled":
                _, parent_key, _stride = pb
                if parent_key not in seen_scalars:
                    seen_scalars.add(parent_key)
                    scalar_order.append(parent_key)
                    used_scalar_keys.add(parent_key)
                    scalar_slot[parent_key] = None
                    scalar_ssa_hint[parent_key] = parent_key

            elif kind == "const":
                val = int(pb[1])
                sct = sc_ct_by_arg.get(pos)
                if (
                    sct is not None
                    and int(sct["lower"]) < int(sct["upper"])
                    and (preserve_literal_bounds or has_vectorize)
                ):
                    base_key = f"{spec.stage_id}_arg{pos}"
                    key = base_key
                    suffix = 0
                    while key in used_scalar_keys:
                        key = f"{base_key}_{suffix}"
                        suffix += 1
                    used_scalar_keys.add(key)
                    literal_scalar_map[(st_idx, pos)] = (
                        key,
                        int(sct["lower"]),
                        int(sct["upper"]),
                        val,
                    )

        parsed_bindings_all.append(parsed_bindings)

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if 0 <= varg < len(parsed_bindings):
                b = parsed_bindings[varg]
                if b[0] in ("buffer", "subview"):
                    premised_buffers.add(b[1])

    # Order shared-slot public buffers/scalars by slot index when all slots are present
    if buf_order and all(buf_slot.get(k) is not None for k in buf_order):
        buf_order.sort(key=lambda k: int(buf_slot[k]))  # type: ignore[arg-type]
    if scalar_order and all(scalar_slot.get(k) is not None for k in scalar_order):
        scalar_order.sort(key=lambda k: int(scalar_slot[k]))  # type: ignore[arg-type]

    # Pass 2: scalar bounds intersection, optional constant folding & scaled collapse
    scalar_bounds: dict[str, tuple[int, int]] = {}
    for skey in scalar_order:
        los = scalar_lowers.get(skey)
        his = scalar_uppers.get(skey)
        if los and his:
            scalar_bounds[skey] = (max(los), min(his))
        else:
            scalar_bounds[skey] = (0, 1)

    folded_const: dict[str, int] = {}
    scaled_map: dict[str, tuple[str, int]] = {}
    public_scalar_list: list[tuple[str, int, int]] = []
    remaining_scalars: list[tuple[str, int, int]] = []

    for skey in scalar_order:
        lo, hi = scalar_bounds[skey]
        if fold_constants and lo == hi:
            folded_const[skey] = lo
        else:
            remaining_scalars.append((skey, lo, hi))

    for skey, lo, hi in remaining_scalars:
        if collapse_scaled:
            scaled = _select_scaled_parent(skey, lo, hi, remaining_scalars)
            if scaled is not None:
                scaled_map[skey] = scaled
                continue
        public_scalar_list.append((skey, lo, hi))

    # Pass 3: classify buffers as public input/output/state vs internal memref.alloc
    override_in = set(public_inputs or ())
    override_out = set(public_outputs or ())
    override_state = set(public_state or ())

    builder = ProgramBuilder(name, auto_label=auto_label)
    pub_buf_pos: dict[str, int] = {}

    for bkey in buf_order:
        if bkey not in buf_shape:
            raise ValueError(f"Could not infer extent/dtype for buffer {bkey!r}")
        ext, elem = buf_shape[bkey]
        align = max(buf_align.get(bkey, _ELEM_BYTES.get(elem, 4)), _ELEM_BYTES.get(elem, 1))
        hint = buf_ssa_hint.get(bkey, bkey)

        if bkey in override_state:
            role = "state"
        elif bkey in override_in:
            role = "input"
        elif bkey in override_out:
            role = "output"
        elif bkey not in ever_read and bkey not in ever_written:
            role = "internal"
        elif bkey not in ever_written:
            role = "input"
        elif bkey in read_before_write:
            role = "state"
        elif last_read_stage.get(bkey, -1) <= last_write_stage.get(bkey, -1):
            role = "output"
        elif preserve_internal_buffers or (preserve_premised_buffers and bkey in premised_buffers):
            role = "state"
        else:
            role = "internal"

        if role == "internal":
            builder.add_internal_buffer(bkey, ext, elem, ssa_hint=hint)
        else:
            pos = builder.add_public_buffer(bkey, ext, elem, role=role, alignment=align, ssa_hint=hint)
            pub_buf_pos[bkey] = pos

    for skey, lo, hi in public_scalar_list:
        builder.add_public_scalar(
            skey,
            lo,
            hi,
            default=hi,
            ssa_hint=scalar_ssa_hint.get(skey, skey),
        )
    for key, lo, hi, default_val in literal_scalar_map.values():
        builder.add_public_scalar(
            key,
            lo,
            hi,
            default=default_val,
            meta={"literal_value": default_val},
        )

    # Pass 4: register stages, lift separations & v2 value premises, track launch attrs
    sym_to_launch_attrs: dict[str, str] = {}
    for st_idx, (spec, src_text, ct, norm_steps, parsed_bindings, launch_attrs) in enumerate(
        zip(specs, stage_sources, stage_contracts, stage_steps, parsed_bindings_all, stage_launch_attrs)
    ):
        stage_pub_by_pos: dict[int, int] = {}
        stage_args: list[tuple[Any, ...]] = []
        for pos, pb in enumerate(parsed_bindings):
            kind = pb[0]
            if kind == "buffer":
                bkey = pb[1]
                stage_args.append(("buffer", bkey))
                if bkey in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[bkey]
            elif kind == "subview":
                _, bkey, off, length = pb
                stage_args.append(("subview", bkey, off, length))
                if bkey in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[bkey]
            elif kind == "const":
                lit = literal_scalar_map.get((st_idx, pos))
                if lit is not None:
                    stage_args.append(("scalar", lit[0]))
                else:
                    stage_args.append(("const", int(pb[1])))
            elif kind == "scalar":
                skey = pb[1]
                if skey in folded_const:
                    stage_args.append(("const", folded_const[skey]))
                elif skey in scaled_map:
                    parent, stride = scaled_map[skey]
                    stage_args.append(("scaled", parent, stride))
                else:
                    stage_args.append(("scalar", skey))
            elif kind == "scaled":
                _, parent, stride = pb
                stage_args.append(("scaled", parent, stride))
            else:
                raise ValueError(f"Unexpected parsed binding {pb!r}")

        for pair in ct.get("separations", []):
            a_idx, b_idx = int(pair[0]), int(pair[1])
            if a_idx in stage_pub_by_pos and b_idx in stage_pub_by_pos:
                builder.add_separation(stage_pub_by_pos[a_idx], stage_pub_by_pos[b_idx])

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if varg in stage_pub_by_pos:
                lifted = dict(vclause)
                lifted["argument"] = stage_pub_by_pos[varg]
                builder.add_value_premise(lifted)

        builder.add_stage(
            spec.stage_id,
            src_text,
            stage_args,
            policy=spec.policy,
            steps=norm_steps,
            skip_if_zero=spec.skip_if_zero,
            marker=spec.marker,
            notes=dict(spec.notes),
            symbol_hint=spec.symbol_hint,
        )
        sym = builder._stages[-1]["symbol"]
        if launch_attrs:
            sym_to_launch_attrs.setdefault(sym, launch_attrs)

    exported = builder.build(consistent=consistent)
    patched_mlir = _inject_func_launch_attrs(exported.mlir, sym_to_launch_attrs)
    eff_policies = _merge_allowed_policies(exported.allowed_policies, allowed_policies)
    return replace(exported, mlir=patched_mlir, allowed_policies=eff_policies)


# ---------------------------------------------------------------------------
# Convenience problem exporter covering all benchmark & study quant families
# ---------------------------------------------------------------------------

def export_quant_problem(
    problem: str,
    *,
    variant: str | None = None,
    name: str | None = None,
    policy: str = "exact",
    allowed_policies: Sequence[str] | None = None,
    auto_label: bool = True,
    **kwargs: Any,
) -> ExportedProgram:
    """Export a registered quantization benchmark or study problem to `kcert.program/v1`.

    Supported `problem` names:
      - ``"awq_dequantize"``: `variant` in `("f16", "f32", "wide")` (default `"f16"`)
      - ``"awq_gemv"``: `variant` in `("f16", "fp32", "one_column_fp32", "parametric")`
        (or pass `k=..., columns=..., group_size=..., fmt="f16"|"f32"`)
      - ``"bitnet_ternary"``: `variant` in `("default", "subgroup_sum", "integer_consumer",
        "bias_fallback")`, optional `n=16, k=32, alignment=...`
      - ``"torque_awq"``: `k=128, columns=2, guarded_tiles=False`
      - ``"torque_gptq"``: `variant` in `("pipeline", "pass1", "reduce", "single")`
        (default `"pipeline"`), `k=128, columns=2`, optional `preserve_literal_bounds=False`
      - ``"torque_nf4"``: `k=64, columns=2`
      - ``"torque_nf4_lookup"``: `variant` in `("book-0", "book-1", "full-native",
        "tail-native", "initial")` (default `"book-0"`)
      - ``"torque_nf4_captures"``: `variant` in `("legacy-awq", "paired-constant",
        "paired-tail")` (default `"legacy-awq"`)
      - ``"torque_nf4_fp32"``: `variant` in `("full", "tail")` (default `"full"`)
      - ``"torque_nf4_source"``: archived NF4 source study kernel
    """
    if problem == "awq_dequantize":
        eff_variant = variant or "f16"
        if eff_variant == "wide":
            from bench.quant.awq_dequantize.wide import suite as wide_suite

            src, ct, _ = wide_suite.load()
        elif eff_variant in ("f16", "f32"):
            from bench.quant.awq_dequantize import suite as dq_suite

            src, ct, _ = dq_suite.load(eff_variant)
        else:
            raise ValueError(f"Unknown awq_dequantize variant {eff_variant!r}")
        return export_quant_kernel(
            src,
            ct,
            name=name or f"awq_dequantize_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "awq_gemv":
        from bench.quant.awq_gemv import suite as gemv_suite

        eff_variant = variant or ("parametric" if any(k in kwargs for k in ("k", "columns", "group_size")) else "f16")
        if eff_variant in ("f16", "fp32", "one_column_fp32"):
            src, ct, _ = gemv_suite.load(eff_variant)
        elif eff_variant == "parametric":
            fmt = kwargs.get("fmt", "f16")
            k = int(kwargs.get("k", gemv_suite.K))
            columns = int(kwargs.get("columns", gemv_suite.N))
            group_size = int(kwargs.get("group_size", gemv_suite.GROUP_SIZE))
            one_col = bool(kwargs.get("one_column", False))
            src = gemv_suite.source(fmt=fmt, one_column=one_col, k=k, columns=columns, group_size=group_size)
            ct = gemv_suite.make_contract(fmt=fmt, one_column=one_col, k=k, columns=columns, group_size=group_size)
        else:
            raise ValueError(f"Unknown awq_gemv variant {eff_variant!r}")
        return export_quant_kernel(
            src,
            ct,
            name=name or f"awq_gemv_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "bitnet_ternary":
        from bench.quant.bitnet_ternary import suite as bn_suite

        eff_variant = variant or "default"
        if eff_variant == "default":
            n = int(kwargs.get("n", 16))
            k = int(kwargs.get("k", 32))
            src = bn_suite.source(n, k)
            ct = bn_suite.contract(n, k)
        elif eff_variant == "subgroup_sum":
            from bench.quant.bitnet_ternary import subgroup as bn_sub

            n = int(kwargs.get("n", 20))
            columns = int(kwargs.get("columns", 5))
            words = int(kwargs.get("words", 33))
            initial = int(kwargs.get("initial", -1))
            src = bn_sub.sum_source(n=n, columns=columns, words=words, initial=initial)
            ct = bn_sub.sum_contract(n=n, columns=columns, words=words)
        elif eff_variant == "integer_consumer":
            from bench.quant.bitnet_ternary import packed_checks as bn_pc

            src = bn_pc.integer_consumer_source()
            ct = bn_suite.contract(16, 16)
        elif eff_variant == "bias_fallback":
            n = int(kwargs.get("n", 16))
            k = int(kwargs.get("k", 16))
            src = bn_suite.source(n, k).replace(
                b"%bias = arith.constant 2 : i32",
                b"%bias = arith.constant 7 : i32",
            )
            ct = bn_suite.contract(n, k)
        else:
            raise ValueError(f"Unknown bitnet_ternary variant {eff_variant!r}")

        if "activation_alignment" in kwargs:
            ct = copy.deepcopy(ct)
            ct["buffers"][0]["alignment"] = int(kwargs["activation_alignment"])

        return export_quant_kernel(
            src,
            ct,
            name=name or f"bitnet_ternary_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_awq":
        from bench.quant.torque_awq.suite import Shape as AwqShape

        k = int(kwargs.get("k", 128))
        columns = int(kwargs.get("columns", 2))
        guarded_tiles = bool(kwargs.get("guarded_tiles", False))
        shape = AwqShape(k=k, columns=columns)
        return export_quant_kernel(
            shape.source(guarded_tiles=guarded_tiles),
            shape.contract(),
            name=name or f"torque_awq_k{k}_n{columns}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_gptq":
        from bench.quant.torque_gptq.suite import Shape as GptqShape

        eff_variant = variant or "pipeline"
        k = int(kwargs.get("k", 128))
        columns = int(kwargs.get("columns", 2))
        shape = GptqShape(k=k, columns=columns)
        if eff_variant in ("pass1", "reduce", "single"):
            return export_quant_kernel(
                shape.source(eff_variant),
                shape.contract(eff_variant),
                name=name or f"torque_gptq_{eff_variant}_k{k}_n{columns}",
                policy=policy,
                allowed_policies=allowed_policies,
                auto_label=auto_label,
                stage_id=kwargs.get("stage_id") or eff_variant,
                steps=kwargs.get("steps", ()),
            )
        if eff_variant == "pipeline":
            stage_specs = [
                QuantStageSpec(
                    stage_id="pass1",
                    source=shape.source("pass1"),
                    contract=shape.contract("pass1"),
                    bindings=[
                        "weights",
                        "scales",
                        "zeros",
                        "activation",
                        "partial",
                        ("const", shape.tiles),
                    ],
                    policy=policy,
                    steps=kwargs.get("pass1_steps", ()),
                ),
                QuantStageSpec(
                    stage_id="reduce",
                    source=shape.source("reduce"),
                    contract=shape.contract("reduce"),
                    bindings=[
                        "partial",
                        "output",
                        ("const", 1),
                    ],
                    policy=policy,
                    steps=kwargs.get("reduce_steps", ()),
                ),
            ]
            return export_quant_pipeline(
                stage_specs,
                name=name or f"torque_gptq_pipeline_k{k}_n{columns}",
                allowed_policies=allowed_policies,
                auto_label=auto_label,
                preserve_internal_buffers=bool(kwargs.get("preserve_internal_buffers", False)),
                preserve_literal_bounds=bool(kwargs.get("preserve_literal_bounds", False)),
            )
        raise ValueError(f"Unknown torque_gptq variant {eff_variant!r}")

    if problem == "torque_nf4":
        from bench.quant.torque_nf4.suite import Shape as Nf4Shape

        k = int(kwargs.get("k", 64))
        columns = int(kwargs.get("columns", 2))
        shape = Nf4Shape(k=k, columns=columns)
        return export_quant_kernel(
            shape.source(),
            shape.contract(),
            name=name or f"torque_nf4_k{k}_n{columns}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_nf4_lookup":
        eff_variant = variant or "book-0"
        ev_dir = _ROOT / "bench/quant/torque_nf4/fixtures/lookup"
        if eff_variant in ("book-0", "book-1"):
            src_path = ev_dir / f"{eff_variant}-source.mlir.gz"
            src_text = _load_source_text(src_path)
            ct = _infer_contract_from_source(
                src_text,
                scalar_uppers={2: 19},
                alignments={0: 4, 1: 4},
                output_indices=(1,),
            )
        elif eff_variant in ("full-native", "tail-native"):
            src_path = ev_dir / f"{eff_variant}-source.mlir.gz"
            ct_path = ev_dir / f"{eff_variant}-contract.json.gz"
            src_text = _load_source_text(src_path)
            ct = _load_contract_dict(ct_path)
        elif eff_variant == "initial":
            src_path = ev_dir / "initial-source.mlir.gz"
            src_text = _load_source_text(src_path)
            ct = _infer_contract_from_source(
                src_text,
                scalar_uppers={4: 1},
                alignments={0: 16, 1: 4, 2: 16, 3: 4},
                output_indices=(3,),
            )
        else:
            raise ValueError(f"Unknown torque_nf4_lookup variant {eff_variant!r}")
        return export_quant_kernel(
            src_text,
            ct,
            name=name or f"torque_nf4_lookup_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_nf4_captures":
        eff_variant = variant or "legacy-awq"
        ev_dir = _ROOT / "bench/quant/torque_nf4/fixtures/captures"
        if eff_variant not in ("legacy-awq", "paired-constant", "paired-tail"):
            raise ValueError(f"Unknown torque_nf4_captures variant {eff_variant!r}")
        src_text = _load_source_text(ev_dir / f"{eff_variant}-source.mlir.gz")
        ct = _infer_contract_from_source(
            src_text,
            scalar_uppers={5: 1},
            alignments={0: 16, 1: 4, 2: 2, 3: 16, 4: 2},
            output_indices=(4,),
        )
        return export_quant_kernel(
            src_text,
            ct,
            name=name or f"torque_nf4_captures_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_nf4_fp32":
        eff_variant = variant or "full"
        if eff_variant not in ("full", "tail"):
            raise ValueError(f"Unknown torque_nf4_fp32 variant {eff_variant!r}")
        ev_dir = _ROOT / "bench/quant/torque_nf4/fixtures/fp32"
        return export_quant_kernel(
            ev_dir / f"{eff_variant}-source.mlir.gz",
            ev_dir / f"{eff_variant}-contract.json.gz",
            name=name or f"torque_nf4_fp32_{eff_variant}",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    if problem == "torque_nf4_source":
        ev_dir = _ROOT / "bench/quant/torque_nf4/fixtures/source"
        src_text = _load_source_text(ev_dir / "source.mlir.gz")
        ct = _infer_contract_from_source(
            src_text,
            scalar_uppers={4: 1},
            alignments={0: 16, 1: 4, 2: 16, 3: 4},
            output_indices=(3,),
        )
        return export_quant_kernel(
            src_text,
            ct,
            name=name or "torque_nf4_source",
            policy=policy,
            allowed_policies=allowed_policies,
            auto_label=auto_label,
            stage_id=kwargs.get("stage_id"),
            steps=kwargs.get("steps", ()),
        )

    raise KeyError(f"Unknown quantization problem {problem!r}; available: {_QUANT_PROBLEMS}")
