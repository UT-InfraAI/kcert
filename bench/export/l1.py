"""KernelBench L1 single-kernel and multi-stage exporters to `kcert.program/v1`.

Reuses `runtime.export.program_builder` (`ProgramBuilder`, `ExportedProgram`,
`StageScheduleHint`) and supports both `kcert.source-contract/v1` and
`kcert.source-contract/v2` (including `values` premises, `initialized` clauses,
`separations`, alignments, `readable`/`writable`/`state` roles, and numerical
policies).
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field, replace
import json
from pathlib import Path
import re
from typing import Any, Callable, Mapping, Sequence

from bench.export import premises
from runtime.export.program_builder import (
    ExportedProgram,
    ProgramBuilder,
    StageScheduleHint,
    parse_stage_memref_type,
    sanitize_ident,
    unwrap_stage_source,
)


@dataclass(frozen=True)
class L1StageSpec:
    """Declarative specification for one stage in a multi-stage L1 pipeline."""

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


def _load_source_text(source: bytes | str | Path) -> str:
    if isinstance(source, Path):
        return source.read_text(encoding="ascii")
    if isinstance(source, (bytes, bytearray)):
        return source.decode("ascii")
    return str(source)


def _load_contract_dict(contract: Mapping[str, Any] | str | Path) -> dict[str, Any]:
    if isinstance(contract, Mapping):
        return copy.deepcopy(dict(contract))
    path = Path(contract)
    return json.loads(path.read_text(encoding="utf-8"))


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


_GPU_FUNC_HEADER_RE = re.compile(
    r"\b(?:gpu|func)\.func\s+@[A-Za-z0-9_.$-]+\s*\((?:[^()]*|\([^()]*\))*\)\s*(?:kernel\s*)?(?:attributes\s*\{([^{}]*)\}\s*)?\{"
)
_KNOWN_DIM_ATTR_RE = re.compile(
    r"\b(known_(?:grid|block)_size\s*=\s*array<i32:\s*[^>]+>)"
)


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


def export_l1_kernel(
    source: bytes | str | Path,
    contract: Mapping[str, Any] | str | Path,
    *,
    name: str = "l1_kernel",
    policy: str = "exact",
    steps: Sequence[Any] = (),
    auto_label: bool = True,
    stage_id: str | None = None,
    symbol_hint: str | None = None,
) -> ExportedProgram:
    """Export a single-stage KernelBench L1 `gpu.func` + v1/v2 contract to `kcert.program/v1`.

    Preserves exact parameter ordering, `alignment`, `readable`/`writable`,
    `initialized` clauses, `scalars`, `separations`, `state` roles, and
    `kcert.source-contract/v2` `values` premises (`finite-magnitude`,
    `no-subnormal`, `split-normal`, etc.).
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
            align = int(bct.get("alignment", 4)) if bct is not None else 4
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
            raise ValueError(f"Unsupported L1 parameter type {pty!r} at position {pos} ({pname})")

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

    return replace(exported, mlir=patched_mlir, contract=preserved_contract)


def _coerce_stage_spec(raw: Any, index: int) -> L1StageSpec:
    if isinstance(raw, L1StageSpec):
        return raw
    if isinstance(raw, Mapping):
        sid = raw.get("stage_id") or raw.get("name") or raw.get("id") or f"stage_{index}"
        return L1StageSpec(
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
    raise TypeError(f"Expected L1StageSpec or mapping for stage {index}, got {type(raw).__name__}")


def _parse_stage_binding(
    binding: Any,
    param_ty: str,
    mem_info: tuple[int, str] | None,
) -> tuple[Any, ...]:
    """Normalize a stage argument binding into a canonical tuple.

    Supported binding formats:
      - ``"buf_name"`` -> ``("buffer", "buf_name")``
      - ``{"argument": i}`` -> ``("buffer", "arg_<i>")`` or ``("scalar", "arg_<i>")``
      - ``{"index": v}`` -> ``("const", int(v))``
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


def export_l1_stages(
    stages: Sequence[L1StageSpec | Mapping[str, Any]],
    *,
    name: str = "l1_pipeline",
    auto_label: bool = True,
    preserve_premised_buffers: bool = False,
    preserve_internal_buffers: bool = False,
    public_inputs: Sequence[str] | None = None,
    public_outputs: Sequence[str] | None = None,
    public_state: Sequence[str] | None = None,
    buffer_extents: Mapping[str, tuple[int, str]] | None = None,
    fold_constants: bool = False,
    collapse_scaled: bool = False,
    consistent: Callable[[dict[str, int]], bool] | None = None,
) -> ExportedProgram:
    """Export a multi-stage KernelBench L1 pipeline to `kcert.program/v1`.

    Supports both named bindings (`"x"`, `("scalar", "rows")`, `("const", 64)`,
    `("scaled", "rows", 32)`, `("subview", "x", off, len)`) and
    `SourcePipeline`-style shared-slot bindings (`{"argument": i}`,
    `{"index": v}`).

    Intermediate workspaces written by an earlier stage and only read by later
    stages become internal `memref.alloc()` buffers by default. Set
    `preserve_premised_buffers=True` to keep any intermediate buffer that
    carries a `kcert.source-contract/v2` `values` premise as a public `"state"`
    buffer so its value premises propagate into downstream stages; set
    `preserve_internal_buffers=True` to keep all workspaces as public buffers.
    """
    specs = [_coerce_stage_spec(st, idx) for idx, st in enumerate(stages)]
    if not specs:
        raise ValueError("export_l1_stages requires at least one stage")

    loaded_sources = [_load_source_text(st.source) for st in specs]
    loaded_contracts = [_load_contract_dict(st.contract) for st in specs]
    unwrapped_stages = [unwrap_stage_source(src) for src in loaded_sources]

    # Track declaration order and optional shared caller slot index.
    buf_order: list[str] = []
    buf_slot: dict[str, int | None] = {}
    buf_ssa_hint: dict[str, str] = {}
    buf_shape: dict[str, tuple[int, str]] = {
        str(k): (int(v[0]), str(v[1])) for k, v in (buffer_extents or {}).items()
    }
    buf_min_subview_extent: dict[str, tuple[int, str]] = {}
    buf_align: dict[str, int] = {}
    ever_read: set[str] = set()
    ever_written: set[str] = set()
    read_before_or_with_write: set[str] = set()
    last_write_stage: dict[str, int] = {}
    last_read_stage: dict[str, int] = {}
    premised_buffers: set[str] = set()

    scalar_order: list[str] = []
    scalar_slot: dict[str, int | None] = {}
    scalar_ssa_hint: dict[str, str] = {}
    scalar_lowers: dict[str, list[int]] = {}
    scalar_uppers: dict[str, list[int]] = {}

    parsed_bindings_per_stage: list[list[tuple[Any, ...]]] = []

    for st_idx, (spec, ct, unw) in enumerate(zip(specs, loaded_contracts, unwrapped_stages)):
        if len(spec.bindings) != len(unw.params):
            raise ValueError(
                f"Stage {spec.stage_id!r} binding arity mismatch: got {len(spec.bindings)} "
                f"for {len(unw.params)} parameters"
            )
        buf_ct_by_arg = {int(b["argument"]): b for b in ct.get("buffers", [])}
        sc_ct_by_arg = {int(s["argument"]): s for s in ct.get("scalars", [])}
        value_args = {int(v["argument"]) for v in ct.get("values", [])}

        stage_parsed: list[tuple[Any, ...]] = []
        for pos, (binding, (pname, pty)) in enumerate(zip(spec.bindings, unw.params)):
            mem = parse_stage_memref_type(pty)
            parsed = _parse_stage_binding(binding, pty, mem)
            stage_parsed.append(parsed)
            kind = parsed[0]

            if kind in ("buffer", "subview"):
                bkey = parsed[1]
                slot = parsed[2] if kind == "buffer" else None
                if bkey not in buf_slot:
                    buf_order.append(bkey)
                    buf_slot[bkey] = slot
                    buf_ssa_hint[bkey] = bkey if slot is None else _default_ssa_hint(pname, bkey)
                elif slot is not None and buf_slot[bkey] is None:
                    buf_slot[bkey] = slot

                if kind == "buffer" and mem is not None:
                    prev = buf_shape.get(bkey)
                    if prev is None:
                        buf_shape[bkey] = mem
                    elif prev != mem:
                        raise ValueError(
                            f"Buffer {bkey!r} type mismatch across stages: {prev} vs {mem} in {spec.stage_id!r}"
                        )
                elif kind == "subview" and mem is not None:
                    _, _, off, length = parsed
                    req_ext = off + length
                    prev_sv = buf_min_subview_extent.get(bkey)
                    if prev_sv is None:
                        buf_min_subview_extent[bkey] = (req_ext, mem[1])
                    else:
                        if prev_sv[1] != mem[1]:
                            raise ValueError(
                                f"Subview element mismatch for {bkey!r}: {prev_sv[1]} vs {mem[1]}"
                            )
                        buf_min_subview_extent[bkey] = (max(prev_sv[0], req_ext), mem[1])

                bct = buf_ct_by_arg.get(pos)
                req_align = int(bct.get("alignment", 4)) if bct is not None else 4
                buf_align[bkey] = max(buf_align.get(bkey, 4), req_align)
                _, is_r, is_w = _infer_buffer_role(bct)
                if is_r:
                    if bkey not in ever_written:
                        read_before_or_with_write.add(bkey)
                    ever_read.add(bkey)
                    last_read_stage[bkey] = st_idx
                if is_w:
                    ever_written.add(bkey)
                    last_write_stage[bkey] = st_idx
                if pos in value_args:
                    premised_buffers.add(bkey)

            elif kind == "scalar":
                _, skey, slot, explicit_bounds = parsed
                if skey not in scalar_slot:
                    scalar_order.append(skey)
                    scalar_slot[skey] = slot
                    scalar_ssa_hint[skey] = skey if slot is None else _default_ssa_hint(pname, skey)
                elif slot is not None and scalar_slot[skey] is None:
                    scalar_slot[skey] = slot
                sct = sc_ct_by_arg.get(pos)
                if explicit_bounds is not None:
                    scalar_lowers.setdefault(skey, []).append(explicit_bounds[0])
                    scalar_uppers.setdefault(skey, []).append(explicit_bounds[1])
                elif sct is not None:
                    scalar_lowers.setdefault(skey, []).append(int(sct["lower"]))
                    scalar_uppers.setdefault(skey, []).append(int(sct["upper"]))

            elif kind == "scaled":
                _, skey, stride = parsed
                if skey not in scalar_slot:
                    scalar_order.append(skey)
                    scalar_slot[skey] = None
                    scalar_ssa_hint[skey] = skey
                sct = sc_ct_by_arg.get(pos)
                if sct is not None and stride > 0:
                    scalar_lowers.setdefault(skey, []).append((int(sct["lower"]) + stride - 1) // stride)
                    scalar_uppers.setdefault(skey, []).append(int(sct["upper"]) // stride)

        parsed_bindings_per_stage.append(stage_parsed)

    # Finalize buffer shapes (falling back to subview extent if only subviews referenced it)
    for bkey, sv_shape in buf_min_subview_extent.items():
        if bkey not in buf_shape:
            buf_shape[bkey] = sv_shape

    # Determine buffer roles
    override_in = set(public_inputs or ())
    override_out = set(public_outputs or ())
    override_state = set(public_state or ())

    buf_roles: dict[str, str] = {}
    for bkey in buf_order:
        if bkey in override_state:
            role = "state"
        elif bkey in override_in:
            role = "input"
        elif bkey in override_out:
            role = "output"
        elif bkey not in ever_written:
            role = "input"
        elif bkey in read_before_or_with_write:
            role = "state"
        elif last_read_stage.get(bkey, -1) <= last_write_stage.get(bkey, -1):
            role = "output"
        else:
            if preserve_internal_buffers or (preserve_premised_buffers and bkey in premised_buffers):
                role = "state"
            else:
                role = "internal"
        buf_roles[bkey] = role

    # Finalize scalar bounds + optional constant folding / scaled collapsing
    scalar_bounds: dict[str, tuple[int, int]] = {}
    for skey in scalar_order:
        los = scalar_lowers.get(skey)
        his = scalar_uppers.get(skey)
        if not los or not his:
            raise ValueError(f"Missing scalar contract bounds for {skey!r}")
        lo, hi = max(los), min(his)
        if lo > hi:
            raise ValueError(f"Inconsistent scalar bounds for {skey!r}: [{lo}, {hi}]")
        scalar_bounds[skey] = (lo, hi)

    folded_const: dict[str, int] = {}
    scaled_map: dict[str, tuple[str, int]] = {}
    remaining_scalars: list[tuple[str, int, int]] = []
    for skey in scalar_order:
        lo, hi = scalar_bounds[skey]
        if fold_constants and lo == hi:
            folded_const[skey] = lo
        else:
            remaining_scalars.append((skey, lo, hi))

    public_scalars: list[tuple[str, int, int]] = []
    for skey, lo, hi in remaining_scalars:
        if collapse_scaled:
            scaled = _select_scaled_parent(skey, lo, hi, remaining_scalars)
            if scaled is not None:
                scaled_map[skey] = scaled
                continue
        public_scalars.append((skey, lo, hi))

    # Order public parameters cleanly: if all public items have explicit shared slots,
    # sort by slot index so `@pipeline` matches the original shared caller argument order.
    public_items: list[tuple[int, int, str, str]] = []
    seq = 0
    for bkey in buf_order:
        if buf_roles[bkey] != "internal":
            slot = buf_slot[bkey]
            public_items.append((0 if slot is not None else 1, slot if slot is not None else seq, "buffer", bkey))
            seq += 1
    for skey, _, _ in public_scalars:
        slot = scalar_slot[skey]
        public_items.append((0 if slot is not None else 1, slot if slot is not None else seq, "scalar", skey))
        seq += 1
    public_items.sort(key=lambda item: (item[0], item[1]))

    builder = ProgramBuilder(name, auto_label=auto_label)
    pub_buf_pos: dict[str, int] = {}

    for _, _, kind, key in public_items:
        if kind == "buffer":
            ext, elem = buf_shape[key]
            role = buf_roles[key]
            align = buf_align.get(key, 4)
            pos = builder.add_public_buffer(
                key,
                ext,
                elem,
                role=role,
                alignment=align,
                ssa_hint=buf_ssa_hint.get(key, key),
            )
            pub_buf_pos[key] = pos
        else:
            lo, hi = scalar_bounds[key]
            builder.add_public_scalar(
                key,
                lo,
                hi,
                default=hi,
                ssa_hint=scalar_ssa_hint.get(key, key),
            )

    for bkey in buf_order:
        if buf_roles[bkey] == "internal":
            ext, elem = buf_shape[bkey]
            builder.add_internal_buffer(bkey, ext, elem, ssa_hint=buf_ssa_hint.get(bkey, bkey))

    # Register stages, separations, and lifted v2 value premises
    wgmma_reads = {
        parsed[1]
        for spec, ct, stage_parsed in zip(specs, loaded_contracts, parsed_bindings_per_stage)
        if premises.requests(_normalize_steps(spec.steps), (premises.WGMMA_PASS,))
        for buf in ct.get("buffers", []) if not buf.get("writable", False)
        for parsed in (stage_parsed[int(buf["argument"])],)
    }
    for spec, src_text, ct, stage_parsed in zip(specs, loaded_sources, loaded_contracts, parsed_bindings_per_stage):
        stage_pub_by_pos: dict[int, int] = {}
        stage_args: list[tuple[Any, ...]] = []

        for pos, parsed in enumerate(stage_parsed):
            kind = parsed[0]
            if kind == "buffer":
                bkey = parsed[1]
                stage_args.append(("buffer", bkey))
                if bkey in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[bkey]
            elif kind == "subview":
                _, bkey, off, length = parsed
                stage_args.append(("subview", bkey, off, length))
                if bkey in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[bkey]
            elif kind == "const":
                stage_args.append(("const", parsed[1]))
            elif kind == "scalar":
                skey = parsed[1]
                if skey in folded_const:
                    stage_args.append(("const", folded_const[skey]))
                elif skey in scaled_map:
                    parent, stride = scaled_map[skey]
                    stage_args.append(("scaled", parent, stride))
                else:
                    stage_args.append(("scalar", skey))
            elif kind == "scaled":
                _, skey, stride = parsed
                if skey in folded_const:
                    stage_args.append(("const", folded_const[skey] * stride))
                else:
                    stage_args.append(("scaled", skey, stride))
            else:
                raise ValueError(f"Unexpected parsed binding {parsed!r}")

        for pair in ct.get("separations", []):
            a_idx, b_idx = int(pair[0]), int(pair[1])
            if a_idx in stage_pub_by_pos and b_idx in stage_pub_by_pos:
                builder.add_separation(stage_pub_by_pos[a_idx], stage_pub_by_pos[b_idx])

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if varg in stage_pub_by_pos and premises.liftable(vclause, stage_parsed[varg][1], wgmma_reads):
                lifted = dict(vclause)
                lifted["argument"] = stage_pub_by_pos[varg]
                builder.add_value_premise(lifted)

        builder.add_stage(
            spec.stage_id,
            src_text,
            stage_args,
            policy=spec.policy,
            steps=_normalize_steps(spec.steps),
            skip_if_zero=spec.skip_if_zero,
            marker=spec.marker,
            notes=dict(spec.notes),
            symbol_hint=spec.symbol_hint,
        )

    exported = builder.build(consistent=consistent)

    sym_attrs: dict[str, str] = {}
    for src_text, hint in zip(loaded_sources, exported.stage_hints):
        attrs = _extract_launch_attrs(src_text)
        if attrs and hint.symbol not in sym_attrs:
            sym_attrs[hint.symbol] = attrs
    if sym_attrs:
        exported = replace(exported, mlir=_inject_func_launch_attrs(exported.mlir, sym_attrs))

    return exported


def apply_stage_hints(session: Any, exported: ExportedProgram) -> Any:
    """Apply every schedule step recorded in `exported.stage_hints` to `session`."""
    cur = session
    for hint in exported.stage_hints:
        for pass_name, sites, integers, strings in hint.steps:
            cur = cur.lower(
                hint.stage_id,
                pass_name,
                at=list(sites),
                policy=hint.policy,
                integers=list(integers),
                strings=list(strings),
            )
    return cur


__all__ = [
    "ExportedProgram",
    "L1StageSpec",
    "StageScheduleHint",
    "apply_stage_hints",
    "export_l1_kernel",
    "export_l1_stages",
]
