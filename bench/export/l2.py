"""KernelBench L2 exporters (`Chain` and `PipelineSpec`) to `kcert.program/v1`."""
from __future__ import annotations

import copy
from typing import Any, Sequence

from bench.export import premises
from runtime.export.program_builder import (
    ExportedProgram,
    ProgramBuilder,
    parse_stage_memref_type,
    unwrap_stage_source,
)


def _infer_stage_param_types(source: bytes | str) -> list[tuple[str, tuple[int, str] | None]]:
    unwrapped = unwrap_stage_source(source)
    return [(pty, parse_stage_memref_type(pty)) for _, pty in unwrapped.params]


def _select_scaled_parent(
    scalar_name: str,
    lower: int,
    upper: int,
    candidate_primaries: list[tuple[str, int, int]],
) -> tuple[str, int] | None:
    """Detect canonical `count = rows * stride` (`PScaledArg`) relationships."""
    if lower != 0 or upper <= 0:
        return None
    if not (scalar_name == "count" or scalar_name.endswith("_count")):
        return None
    # Prefer `gemm_rows` or `rows` as the primary row scalar
    preferred_order = sorted(
        candidate_primaries,
        key=lambda item: (0 if item[0] in ("gemm_rows", "rows") else 1, item[0]),
    )
    for pname, plo, pup in preferred_order:
        if pname == scalar_name or plo != 0 or pup <= 0:
            continue
        if pname not in ("gemm_rows", "rows") and not pname.endswith("_rows"):
            continue
        if upper % pup == 0:
            stride = upper // pup
            if stride > 1:
                return pname, stride
    return None


def export_l2_chain(
    chain: Any,
    *,
    name: str = "l2_chain",
    collapse_scaled: bool = True,
    fold_constants: bool = True,
    auto_label: bool = True,
    preserve_internal_buffers: bool = False,
    preserve_premised_buffers: bool = True,
) -> ExportedProgram:
    """Export a `bench.kernelbench.l2.gemm.chain.Chain` to `kcert.program/v1`."""
    contracts = chain.contracts()
    stage_param_types = [_infer_stage_param_types(st.source) for st in chain.stages]

    # 1. Infer (extent, elem), max alignment, read/write flags, and premised buffers
    alloc_shape: dict[str, tuple[int, str]] = {}
    alloc_align: dict[str, int] = {}
    alloc_written: dict[str, bool] = {}
    alloc_read: dict[str, bool] = {}
    premised_buffers: set[str] = set()

    for st, ct, ptypes in zip(chain.stages, contracts, stage_param_types):
        buf_ct_by_arg = {int(b["argument"]): b for b in ct.get("buffers", [])}
        for pos, (aname, readable, writable) in enumerate(st.buffers):
            mem = ptypes[pos][1]
            if mem is not None and aname not in alloc_shape:
                alloc_shape[aname] = mem
            bct = buf_ct_by_arg.get(pos, {})
            req_align = int(bct.get("alignment", st.alignment.get(aname, 4)))
            alloc_align[aname] = max(alloc_align.get(aname, 4), req_align)
            if readable or bct.get("readable", False):
                alloc_read[aname] = True
            if writable or bct.get("writable", False):
                alloc_written[aname] = True
        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if 0 <= varg < len(st.buffers):
                premised_buffers.add(st.buffers[varg][0])

    # 2. Intersect scalar bounds across all stages binding each scalar; detect literal
    #    index bindings whose legacy contract has lower < upper on loop.vectorize stages
    #    so the public program preserves the range used by the archived vector schedule.
    scalar_lowers: dict[str, list[int]] = {}
    scalar_uppers: dict[str, list[int]] = {}
    scalar_full = {sname: int(full) for sname, full in chain.scalars}
    literal_scalar_map: dict[tuple[int, int], tuple[str, int, int, int]] = {}
    used_scalar_keys: set[str] = set(scalar_full.keys())

    for st_idx, (st, ct) in enumerate(zip(chain.stages, contracts)):
        sc_ct_by_arg = {int(s["argument"]): s for s in ct.get("scalars", [])}
        buf_count = len(st.buffers)
        has_vectorize = any(step[0] == "loop.vectorize" for step in getattr(st, "plan", ()))
        for i, (sname, lo, hi) in enumerate(st.scalars):
            sct = sc_ct_by_arg.get(buf_count + i)
            if isinstance(sname, int):
                if has_vectorize and sct is not None and int(sct["lower"]) < int(sct["upper"]):
                    base_key = f"{st.name}_arg{buf_count + i}"
                    key = base_key
                    suffix = 0
                    while key in used_scalar_keys:
                        key = f"{base_key}_{suffix}"
                        suffix += 1
                    used_scalar_keys.add(key)
                    literal_scalar_map[(st_idx, i)] = (key, int(sct["lower"]), int(sct["upper"]), int(sname))
                continue
            eff_lo = int(sct["lower"]) if sct is not None else int(lo)
            eff_hi = int(sct["upper"]) if sct is not None else int(hi)
            scalar_lowers.setdefault(sname, []).append(eff_lo)
            scalar_uppers.setdefault(sname, []).append(eff_hi)

    scalar_bounds: dict[str, tuple[int, int]] = {}
    for sname, full in chain.scalars:
        los = scalar_lowers.get(sname)
        his = scalar_uppers.get(sname)
        if los and his:
            scalar_bounds[sname] = (max(los), min(his))
        else:
            scalar_bounds[sname] = (0, int(full))

    # 3. Classify scalars: PConst vs PScaledArg vs public PArg
    folded_const: dict[str, int] = {}
    scaled_map: dict[str, tuple[str, int]] = {}
    public_scalar_list: list[tuple[str, int, int]] = []

    # First pass: fold lower == upper constants
    remaining_scalars: list[tuple[str, int, int]] = []
    for sname, _ in chain.scalars:
        lo, hi = scalar_bounds[sname]
        if fold_constants and lo == hi:
            folded_const[sname] = lo
        else:
            remaining_scalars.append((sname, lo, hi))

    # Second pass: collapse `count = primary * stride` when enabled
    for sname, lo, hi in remaining_scalars:
        if collapse_scaled:
            scaled = _select_scaled_parent(sname, lo, hi, remaining_scalars)
            if scaled is not None:
                scaled_map[sname] = scaled
                continue
        public_scalar_list.append((sname, lo, hi))

    # 4. Register buffers and scalars with ProgramBuilder
    builder = ProgramBuilder(name, auto_label=auto_label)
    pub_buf_pos: dict[str, int] = {}

    for aname, words, role in chain.allocations:
        ext, elem = alloc_shape.get(aname, (int(words), "f32"))
        align = alloc_align.get(aname, 4)
        if role in ("input", "parameter"):
            pub_role = "state" if alloc_written.get(aname, False) else "input"
            pos = builder.add_public_buffer(
                aname,
                ext,
                elem,
                role=pub_role,
                alignment=align,
                meta={"source_role": role},
            )
            pub_buf_pos[aname] = pos
        elif role == "output":
            pub_role = "state" if (alloc_read.get(aname, False) and alloc_written.get(aname, False)) else "output"
            pos = builder.add_public_buffer(
                aname,
                ext,
                elem,
                role=pub_role,
                alignment=align,
                meta={"source_role": role},
            )
            pub_buf_pos[aname] = pos
        elif role == "workspace":
            if preserve_internal_buffers or (preserve_premised_buffers and aname in premised_buffers):
                pos = builder.add_public_buffer(
                    aname,
                    ext,
                    elem,
                    role="state",
                    alignment=align,
                    meta={"source_role": role},
                )
                pub_buf_pos[aname] = pos
            else:
                builder.add_internal_buffer(aname, ext, elem)
        else:
            raise ValueError(f"Unknown Chain allocation role {role!r} for {aname!r}")

    for sname, lo, hi in public_scalar_list:
        builder.add_public_scalar(
            sname,
            lo,
            hi,
            default=scalar_full.get(sname, hi),
        )
    for key, lo, hi, default_val in literal_scalar_map.values():
        builder.add_public_scalar(
            key,
            lo,
            hi,
            default=default_val,
            meta={"literal_value": default_val},
        )

    # 5. Lift separations and v2 value premises, and add each stage
    for st_idx, (st, ct) in enumerate(zip(chain.stages, contracts)):
        stage_pub_by_pos: dict[int, int] = {}
        stage_args: list[tuple[Any, ...]] = []
        for pos, (aname, _, _) in enumerate(st.buffers):
            stage_args.append(("buffer", aname))
            if aname in pub_buf_pos:
                stage_pub_by_pos[pos] = pub_buf_pos[aname]

        for i, (sname, _, _) in enumerate(st.scalars):
            if isinstance(sname, int):
                lit = literal_scalar_map.get((st_idx, i))
                if lit is not None:
                    stage_args.append(("scalar", lit[0]))
                else:
                    stage_args.append(("const", int(sname)))
            elif sname in folded_const:
                stage_args.append(("const", folded_const[sname]))
            elif sname in scaled_map:
                parent, stride = scaled_map[sname]
                stage_args.append(("scaled", parent, stride))
            else:
                stage_args.append(("scalar", sname))

        for a_idx, b_idx in ct.get("separations", []):
            if a_idx in stage_pub_by_pos and b_idx in stage_pub_by_pos:
                builder.add_separation(stage_pub_by_pos[a_idx], stage_pub_by_pos[b_idx])

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if varg in stage_pub_by_pos:
                lifted = dict(vclause)
                lifted["argument"] = stage_pub_by_pos[varg]
                builder.add_value_premise(lifted)

        builder.add_stage(
            st.name,
            st.source,
            stage_args,
            policy=getattr(st, "policy", "exact"),
            steps=getattr(st, "plan", ()),
            notes={"kind": getattr(st, "kind", None)},
        )

    return builder.build()


_CONVENTIONAL_OUTPUT_NAMES = frozenset(
    {"out", "new_rm", "new_rv", "new_running_mean", "new_running_var", "new_batch_count"}
)


def export_l2_pipeline(
    spec: Any,
    *,
    name: str = "l2_pipeline",
    public_inputs: Sequence[str] | None = None,
    public_outputs: Sequence[str] | None = None,
    public_state: Sequence[str] | None = None,
    collapse_scaled: bool = True,
    fold_constants: bool = True,
    auto_label: bool = True,
    preserve_premised_buffers: bool = True,
    premise_tf32: bool = False,
) -> ExportedProgram:
    """Export a `bench.kernelbench.l2.common.pipeline.PipelineSpec` to `kcert.program/v1`.

    `premise_tf32=True` declares the operand premises of `bench.export.premises` on every single-pass
    TF32 `mma.sync` stage that has no value clauses, so it prints the guard-free kernel."""
    stages = list(spec.stages)
    if premise_tf32:
        for i, st in enumerate(stages):
            if premises.requests(st.steps, premises.MMA_PASSES) and not st.contract.get("values"):
                stages[i] = st = copy.copy(st)
                st.contract = premises.premised(st.contract)
    wgmma_reads = {
        binding
        for st in stages if premises.requests(getattr(st, "steps", ()), (premises.WGMMA_PASS,))
        for pos, binding in enumerate(st.bindings)
        if not isinstance(binding, tuple) and any(
            int(b["argument"]) == pos and not b.get("writable", False) for b in st.contract.get("buffers", []))
    }
    stage_param_types = [_infer_stage_param_types(st.source) for st in stages]

    # 1. Infer (extent, elem), alignments, def-use history, premised buffers, and vectorized literals
    alloc_shape: dict[str, tuple[int, str]] = {}
    alloc_align: dict[str, int] = {}
    ever_bound: set[str] = set()
    ever_read: set[str] = set()
    ever_written: set[str] = set()
    read_before_or_with_write: set[str] = set()
    last_write_stage: dict[str, int] = {}
    last_read_stage: dict[str, int] = {}
    premised_buffers: set[str] = set()

    scalar_lowers: dict[str, list[int]] = {}
    scalar_uppers: dict[str, list[int]] = {}
    literal_scalar_map: dict[tuple[int, int], tuple[str, int, int, int]] = {}
    used_scalar_keys: set[str] = {sname for sname, _ in spec.scalars}

    for st_idx, (st, ptypes) in enumerate(zip(stages, stage_param_types)):
        ct = st.contract
        buf_ct_by_arg = {int(b["argument"]): b for b in ct.get("buffers", [])}
        sc_ct_by_arg = {int(s["argument"]): s for s in ct.get("scalars", [])}
        has_vectorize = any(step[0] == "loop.vectorize" for step in getattr(st, "steps", ()))

        for pos, binding in enumerate(st.bindings):
            if isinstance(binding, tuple):
                kind = binding[0]
                if kind == "scalar":
                    sname = binding[1]
                    sct = sc_ct_by_arg.get(pos)
                    if sct is not None:
                        scalar_lowers.setdefault(sname, []).append(int(sct["lower"]))
                        scalar_uppers.setdefault(sname, []).append(int(sct["upper"]))
                elif kind == "index":
                    sct = sc_ct_by_arg.get(pos)
                    if has_vectorize and sct is not None and int(sct["lower"]) < int(sct["upper"]):
                        base_key = f"{st.name}_arg{pos}"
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
                            int(binding[1]),
                        )
                continue

            aname = binding
            ever_bound.add(aname)
            mem = ptypes[pos][1]
            if mem is not None and aname not in alloc_shape:
                alloc_shape[aname] = mem
            bct = buf_ct_by_arg.get(pos, {})
            req_align = int(bct.get("alignment", 4))
            alloc_align[aname] = max(alloc_align.get(aname, 4), req_align)
            is_r = bool(bct.get("readable", False))
            is_w = bool(bct.get("writable", False))
            if is_r:
                if aname not in ever_written:
                    # Read before any earlier stage wrote it (includes read+write on first touch)
                    read_before_or_with_write.add(aname)
                elif is_w:
                    # In-place read+write in the same stage
                    pass
                ever_read.add(aname)
                last_read_stage[aname] = st_idx
            if is_w:
                ever_written.add(aname)
                last_write_stage[aname] = st_idx

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if 0 <= varg < len(st.bindings) and not isinstance(st.bindings[varg], tuple):
                premised_buffers.add(st.bindings[varg])

    # 2. Role inference for allocations
    override_in = set(public_inputs or ())
    override_out = set(public_outputs or ())
    override_state = set(public_state or ())

    # 3. Scalar bounds and folding / scaling
    full_map = dict(getattr(spec, "full", {}) or {})
    scalar_defaults = {sname: int(full_map.get(sname, default)) for sname, default in spec.scalars}
    scalar_bounds: dict[str, tuple[int, int]] = {}
    for sname, _ in spec.scalars:
        los = scalar_lowers.get(sname)
        his = scalar_uppers.get(sname)
        if los and his:
            scalar_bounds[sname] = (max(los), min(his))
        else:
            val = scalar_defaults[sname]
            scalar_bounds[sname] = (0, val)

    folded_const: dict[str, int] = {}
    scaled_map: dict[str, tuple[str, int]] = {}
    public_scalar_list: list[tuple[str, int, int]] = []
    remaining_scalars: list[tuple[str, int, int]] = []

    for sname, _ in spec.scalars:
        # Skip unreferenced scalars that no stage binds
        if sname not in scalar_lowers:
            continue
        lo, hi = scalar_bounds[sname]
        if fold_constants and lo == hi:
            folded_const[sname] = lo
        else:
            remaining_scalars.append((sname, lo, hi))

    for sname, lo, hi in remaining_scalars:
        if collapse_scaled:
            scaled = _select_scaled_parent(sname, lo, hi, remaining_scalars)
            if scaled is not None:
                scaled_map[sname] = scaled
                continue
        public_scalar_list.append((sname, lo, hi))

    # 4. Register buffers and scalars in ProgramBuilder
    builder = ProgramBuilder(name, auto_label=auto_label)
    pub_buf_pos: dict[str, int] = {}

    for alloc in spec.allocations:
        aname = alloc.name
        if aname not in ever_bound and aname not in (override_in | override_out | override_state):
            continue
        ext, elem = alloc_shape.get(aname, (int(alloc.elements), "f32"))
        align = alloc_align.get(aname, 4)

        if aname in override_state:
            role = "state"
        elif aname in override_in:
            role = "input"
        elif aname in override_out:
            role = "output"
        elif aname not in ever_read and aname not in ever_written:
            # Dead/fused-away placeholder buffer still present in a stage's parameter list
            role = "internal"
        elif aname not in ever_written:
            role = "input"
        elif aname in read_before_or_with_write:
            role = "state"
        elif (
            aname in _CONVENTIONAL_OUTPUT_NAMES
            or last_read_stage.get(aname, -1) <= last_write_stage.get(aname, -1)
        ):
            role = "output"
        elif preserve_premised_buffers and aname in premised_buffers:
            role = "state"
        else:
            role = "internal"

        if role == "internal":
            builder.add_internal_buffer(aname, ext, elem)
        else:
            pos = builder.add_public_buffer(aname, ext, elem, role=role, alignment=align)
            pub_buf_pos[aname] = pos

    for sname, lo, hi in public_scalar_list:
        builder.add_public_scalar(sname, lo, hi, default=scalar_defaults.get(sname, hi))
    for key, lo, hi, default_val in literal_scalar_map.values():
        builder.add_public_scalar(
            key,
            lo,
            hi,
            default=default_val,
            meta={"literal_value": default_val},
        )

    # 5. Add stages, separations, and v2 value premises
    for st_idx, st in enumerate(stages):
        ct = st.contract
        stage_pub_by_pos: dict[int, int] = {}
        stage_args: list[tuple[Any, ...]] = []
        for pos, binding in enumerate(st.bindings):
            if isinstance(binding, tuple):
                bkind, bval = binding
                if bkind == "index":
                    lit = literal_scalar_map.get((st_idx, pos))
                    if lit is not None:
                        stage_args.append(("scalar", lit[0]))
                    else:
                        stage_args.append(("const", int(bval)))
                elif bkind == "scalar":
                    if bval in folded_const:
                        stage_args.append(("const", folded_const[bval]))
                    elif bval in scaled_map:
                        parent, stride = scaled_map[bval]
                        stage_args.append(("scaled", parent, stride))
                    else:
                        stage_args.append(("scalar", bval))
                else:
                    raise ValueError(f"Unsupported PipelineSpec binding {binding!r}")
            else:
                stage_args.append(("buffer", binding))
                if binding in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[binding]

        for a_idx, b_idx in ct.get("separations", []):
            if a_idx in stage_pub_by_pos and b_idx in stage_pub_by_pos:
                builder.add_separation(stage_pub_by_pos[a_idx], stage_pub_by_pos[b_idx])

        for vclause in ct.get("values", []):
            varg = int(vclause["argument"])
            if varg in stage_pub_by_pos and premises.liftable(vclause, st.bindings[varg], wgmma_reads):
                lifted = dict(vclause)
                lifted["argument"] = stage_pub_by_pos[varg]
                builder.add_value_premise(lifted)

        builder.add_stage(
            st.name,
            st.source,
            stage_args,
            policy=getattr(st, "policy", "exact"),
            steps=getattr(st, "steps", ()),
            skip_if_zero=getattr(st, "skip_if_zero", None),
            marker=getattr(st, "marker", None),
        )

    return builder.build(consistent=getattr(spec, "consistent", None))


def export_l2_gemm_problem(
    problem_number: int,
    *,
    dims: tuple[int, int, int] | None = None,
    tile: tuple[Any, ...] | None = None,
    **kwargs: Any,
) -> ExportedProgram:
    """Convenience helper to build and export a KernelBench L2 GEMM problem by number."""
    from bench.kernelbench.l2.gemm import problems as P

    if problem_number not in P.PROBLEMS:
        raise KeyError(f"Unknown L2 GEMM problem {problem_number}; available: {sorted(P.PROBLEMS)}")
    problem = P.PROBLEMS[problem_number]
    eff_dims = tuple(dims) if dims is not None else tuple(problem.dims)
    if tile is not None:
        eff_tile = tuple(tile)
    elif dims is not None and (eff_dims[0] < problem.tile[0] or eff_dims[1] < problem.tile[1]):
        eff_tile = P.SMALL_TILE
    else:
        eff_tile = tuple(problem.tile)
    ch = P.chain_of(problem, eff_tile, dims=eff_dims)
    exp_name = kwargs.pop("name", f"l2_gemm_{problem_number}")
    return export_l2_chain(ch, name=exp_name, **kwargs)
