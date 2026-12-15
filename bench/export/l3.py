"""KernelBench L3 exporter (construction + FX graph JSON -> `kcert.program/v1`)."""
from __future__ import annotations

import copy
from collections import Counter
from dataclasses import replace
import gzip
import json
from pathlib import Path
import sys
from typing import Any

from bench.export import premises
from runtime.export.program_builder import (
    ExportedProgram,
    ExternalOpBoundary,
    ProgramBuilder,
    parse_stage_memref_type,
    sanitize_ident,
    unwrap_stage_source,
)

_ROOT = Path(__file__).resolve().parents[2]
_L3_AUTOTUNE_DIR = _ROOT / "bench/kernelbench/l3"

_TORCH_TO_MLIR_ELEM = {
    "torch.float32": "f32",
    "torch.float16": "f16",
    "torch.int64": "i64",
    "torch.int32": "i32",
    "torch.int16": "i16",
    "torch.int8": "i8",
    "torch.uint8": "i8",
    "torch.bool": "i8",
}

_ELEM_BYTES = {"i8": 1, "i16": 2, "f16": 2, "i32": 4, "f32": 4, "i64": 8}


def _import_l3_modules():
    l3_dir = str(_L3_AUTOTUNE_DIR)
    if l3_dir not in sys.path:
        sys.path.insert(0, l3_dir)
    import engine  # type: ignore
    import lower  # type: ignore
    import plans  # type: ignore
    import runner as R  # type: ignore

    return lower, plans, engine, R


def _load_json_maybe_gz(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    if path.suffix == ".gz" or raw[:2] == b"\x1f\x8b":
        return json.loads(gzip.decompress(raw))
    return json.loads(raw.decode("utf-8"))


def _prints_wgmma_conv_or_gemm(k: Any) -> bool:
    return premises.requests(k.steps, (premises.WGMMA_PASS,)) or "conv_nhwc_splitk" in (k.notes or {})


def _direct_tn_admits(info: dict[str, Any], premised_inputs: set[str]) -> bool:
    return bool(
        info["family"] == "gemm" and info["b_transposed"] and not info.get("a_pitch")
        and info["a"][0] in premised_inputs and info["b"][0] in premised_inputs
        and info["m"] >= 64 and info["n"] % 128 == 0 and info["k"] % 32 == 0
        and (0 < info["k"] <= 16384 or info["k"] == 32768)
    )


def _b3_direct_tn_tile(
    info: dict[str, Any],
    premised_inputs: set[str],
    unpremised_storages: set[str],
) -> tuple[int, int] | None:
    """Return `(tile_rows, tile_columns)` for Wave B3 proved Hopper WGMMA `direct_rne`
    (small tiles `(64,64)/(64,128)/(128,64)` for unbatched TN GEMM/BMM and batched BMM;
    or `(128, 128)` for large unbatched TN BMM), else `None`."""
    fam = info.get("family")
    if fam not in ("gemm", "bmm"):
        return None
    if info.get("a_pitch") or info.get("pack") or info.get("per_batch"):
        return None
    a_st, b_st = info["a"][0], info["b"][0]
    if a_st not in premised_inputs or b_st not in premised_inputs:
        return None
    if a_st in unpremised_storages or b_st in unpremised_storages:
        return None
    m, n, k = int(info["m"]), int(info["n"]), int(info["k"])
    if not (m >= 64 and n >= 64 and n % 64 == 0 and 0 < k <= 16384 and k % 32 == 0 and m < (1 << 31)):
        return None
    if fam == "gemm":
        # Standard N % 128 == 0 GEMMs are handled by `_direct_tn_admits`; B3 unlocks N % 64 == 0 (e.g. N=192, 576).
        if not info.get("b_transposed") or n % 128 == 0:
            return None
        return (128, 64) if m >= 128 else (64, 64)
    # fam == "bmm"
    brows = int(info.get("batch_rows") or 0)
    if brows == 0:
        if not info.get("b_transposed"):
            return None
        if n % 128 == 0:
            tiles_128 = ((m + 127) // 128) * (n // 128)
            if m >= 256 and m % 128 == 0 and tiles_128 >= 128:
                return (128, 128)
            return (64, 128)
        return (128, 64) if m >= 128 else (64, 64)
    # Batched BMM (native TN or NN via coalesced B transpose -> TN):
    if m % brows != 0 or brows % 64 != 0:
        return None
    batches = m // brows
    if batches * n >= (1 << 31) or batches * n * k >= (1 << 31):
        return None
    if n % 128 == 0:
        return (64, 128)
    if brows % 128 == 0:
        return (128, 64)
    return (64, 64)


def _build_l3_segment(
    *,
    seg_name: str,
    lowered_kernels: list[dict[str, Any]],
    record: dict[str, Any],
    values: dict[str, Any],
    labeled_inputs: set[str],
    labeled_buffer_state: set[str],
    rng_storages: set[str],
    model_outputs: set[str],
    model_state_after: set[str],
    earlier_written: set[str],
    later_read: set[str],
    workspace_extents: dict[str, int],
    storage_labels: dict[str, str],
    auto_label: bool,
    premised_intermediates: bool = False,
    unpremised_storages: set[str] | None = None,
) -> ExportedProgram:
    """Assemble one contiguous run of lowered L3 `Kernel`s into an `ExportedProgram`.

    `premised_intermediates` keeps each activation that a premised TF32 stage reads as a public
    state buffer, so the program can declare that stage's value clauses on it."""
    storages_spec = record.get("storages", {})
    _unprem = set(unpremised_storages or ())
    wgmma_reads = {
        arg[1]
        for item in lowered_kernels if _prints_wgmma_conv_or_gemm(item["kernel"])
        for pos, arg in enumerate(item["kernel"].arguments)
        if arg[0] == "buffer" and any(
            int(b["argument"]) == pos and b.get("readable") for b in item["kernel"].contract.get("buffers", []))
    } | _unprem
    premised_storages = {
        st_name
        for item in lowered_kernels
        if premised_intermediates and not _prints_wgmma_conv_or_gemm(item["kernel"])
        for clause in item["kernel"].contract.get("values", [])
        for st_name in (item["kernel"].arguments[int(clause["argument"])][1],)
        if st_name not in wgmma_reads
    }

    # 1. Inspect every kernel's parameter types, reads/writes, alignments, and value premises
    seg_order: list[str] = []
    seen_storages: set[str] = set()
    ever_read: set[str] = set()
    ever_written: set[str] = set()
    read_before_write: set[str] = set()
    storage_align: dict[str, int] = {}
    storage_inferred_shape: dict[str, tuple[int, str]] = {}

    kernel_unwrapped: list[list[tuple[int, str] | None]] = []

    for item in lowered_kernels:
        k = item["kernel"]
        unwrapped = unwrap_stage_source(k.source)
        ptypes = [parse_stage_memref_type(pty) for _, pty in unwrapped.params]
        kernel_unwrapped.append(ptypes)

        buf_ct_by_arg = {int(b["argument"]): b for b in k.contract.get("buffers", [])}
        for pos, arg in enumerate(k.arguments):
            if arg[0] != "buffer":
                continue
            _, st_name, offset = arg
            if st_name not in seen_storages:
                seen_storages.add(st_name)
                seg_order.append(st_name)
            mem = ptypes[pos]
            if mem is not None and st_name not in storage_inferred_shape:
                storage_inferred_shape[st_name] = (max(mem[0] + int(offset), mem[0]), mem[1])
            bct = buf_ct_by_arg.get(pos, {})
            req_align = int(bct.get("alignment", 1))
            storage_align[st_name] = max(storage_align.get(st_name, 1), req_align)
            is_r = bool(bct.get("readable", False))
            is_w = bool(bct.get("writable", False))
            if is_r:
                if st_name not in ever_written:
                    read_before_write.add(st_name)
                ever_read.add(st_name)
            if is_w:
                ever_written.add(st_name)

    def resolve_storage_shape(st_name: str) -> tuple[int, str]:
        if st_name in workspace_extents:
            inferred_elem = storage_inferred_shape.get(st_name, (0, "f32"))[1]
            return int(workspace_extents[st_name]), inferred_elem
        if st_name in storages_spec:
            sp = storages_spec[st_name]
            dtype_str = sp.get("dtype", "torch.float32")
            elem = _TORCH_TO_MLIR_ELEM.get(dtype_str)
            if elem is None:
                raise ValueError(f"Unsupported L3 storage dtype {dtype_str!r} for storage {st_name!r}")
            return int(sp["elements"]), elem
        if st_name in storage_inferred_shape:
            return storage_inferred_shape[st_name]
        raise ValueError(f"Cannot determine extent/dtype for L3 storage {st_name!r}")

    # 2. Classify each storage in this segment as public input/output/state vs internal memref.alloc
    builder = ProgramBuilder(seg_name, auto_label=auto_label)
    pub_buf_pos: dict[str, int] = {}
    storage_extents: dict[str, int] = {}
    ws_ssa: dict[str, str] = {}

    for st_name in seg_order:
        ext, elem = resolve_storage_shape(st_name)
        storage_extents[st_name] = ext
        is_ws = st_name in workspace_extents

        if is_ws and st_name not in premised_storages:
            ws_ssa[st_name] = builder.add_internal_buffer(st_name, ext, elem)
            continue

        is_init_input = (
            st_name in labeled_inputs
            or st_name in labeled_buffer_state
            or st_name in rng_storages
            or st_name in earlier_written
            or st_name in read_before_write
            or st_name in premised_storages
        )
        is_obs_output = (
            st_name in model_outputs
            or st_name in model_state_after
            or st_name in later_read
            or (st_name in labeled_buffer_state and st_name in ever_written)
        )

        # Ensure alignment is at least element byte size (and honors stage max alignment)
        align = max(storage_align.get(st_name, 1), _ELEM_BYTES.get(elem, 1))
        meta = {}
        if st_name in storage_labels:
            meta["label"] = storage_labels[st_name]
        if st_name in rng_storages:
            meta["external_rng"] = True

        if is_init_input and st_name in ever_written:
            pos = builder.add_public_buffer(st_name, ext, elem, role="state", alignment=align, meta=meta)
            pub_buf_pos[st_name] = pos
        elif is_init_input and st_name not in ever_written:
            pos = builder.add_public_buffer(st_name, ext, elem, role="input", alignment=align, meta=meta)
            pub_buf_pos[st_name] = pos
        elif is_obs_output and st_name in ever_written:
            pos = builder.add_public_buffer(st_name, ext, elem, role="output", alignment=align, meta=meta)
            pub_buf_pos[st_name] = pos
        else:
            builder.add_internal_buffer(st_name, ext, elem)

    # 3. Emit each kernel as a stage in @pipeline
    uses_direct_rne = False
    uses_tf32_rna = False
    for item, ptypes in zip(lowered_kernels, kernel_unwrapped):
        k = item["kernel"]
        stage_id = item["stage_id"]
        stage_args: list[tuple[Any, ...]] = []
        stage_pub_by_pos: dict[int, int] = {}

        for pos, arg in enumerate(k.arguments):
            if arg[0] == "integer":
                stage_args.append(("const", int(arg[1])))
            elif arg[0] == "buffer":
                _, st_name, offset = arg
                off = int(offset)
                mem = ptypes[pos]
                st_ext = storage_extents[st_name]
                param_ext = mem[0] if mem is not None else st_ext
                if off == 0 and param_ext == st_ext:
                    stage_args.append(("buffer", st_name))
                else:
                    stage_args.append(("subview", st_name, off, param_ext))
                if st_name in pub_buf_pos:
                    stage_pub_by_pos[pos] = pub_buf_pos[st_name]
            else:
                raise ValueError(f"Unsupported L3 kernel argument {arg!r}")

        for a_idx, b_idx in k.contract.get("separations", []):
            if a_idx in stage_pub_by_pos and b_idx in stage_pub_by_pos:
                builder.add_separation(stage_pub_by_pos[a_idx], stage_pub_by_pos[b_idx])

        if not premises.requests(k.steps, (premises.WGMMA_PASS,)):
            for vclause in k.contract.get("values", []):
                varg = int(vclause["argument"])
                if varg in stage_pub_by_pos and premises.liftable(vclause, k.arguments[varg][1], wgmma_reads):
                    lifted = dict(vclause)
                    lifted["argument"] = stage_pub_by_pos[varg]
                    builder.add_value_premise(lifted)

        notes = dict(getattr(k, "notes", {}) or {})
        if k.family == "conv_wgmma":
            notes["required_schedule"] = True
            notes["required_emission"] = [marker.decode("ascii") for marker in k.emission_requires]
        if "small_tn" in notes:
            uses_direct_rne = True
        if "tf32_mma_bmm" in notes:
            uses_tf32_rna = True
        weight_workspace = item.get("weight_workspace")
        if weight_workspace is not None:
            uses_direct_rne = True
            workspace = builder.add_internal_buffer(
                weight_workspace, workspace_extents[weight_workspace], "f32", retain_for_lowering=True
            )
            notes["weight_stream"] = {"grid": 132, "workspace": workspace}
        if "direct_tn" in notes:
            uses_direct_rne = True
            scratch = item.get("split_workspace")
            if scratch is not None:
                notes["direct_tn"] = {
                    **notes["direct_tn"],
                    "workspace": builder.add_internal_buffer(
                        scratch, workspace_extents[scratch], "f32", retain_for_lowering=True
                    ),
                }
        if "conv_nhwc_splitk" in notes:
            sk = dict(notes["conv_nhwc_splitk"])
            ws_name = sk.pop("workspace_name", None)
            ws_words = sk.pop("workspace_words", None)
            if ws_name is not None and ws_words is not None:
                sk["workspace"] = builder.add_internal_buffer(ws_name, ws_words, "f32", retain_for_lowering=True)
            bp1 = sk.pop("bn_partial_name", None)
            bp2 = sk.pop("bn_partial2_name", None)
            if bp1 is not None and bp2 is not None and bp1 in ws_ssa and bp2 in ws_ssa:
                sk["bn_partial"] = ws_ssa[bp1]
                sk["bn_partial2"] = ws_ssa[bp2]
            else:
                sk.pop("bn_chunks", None)
            notes["conv_nhwc_splitk"] = sk
        builder.add_stage(
            stage_id,
            k.source,
            stage_args,
            policy=getattr(k, "policy", "exact"),
            steps=getattr(k, "steps", ()),
            notes={
                "family": k.family,
                "node_index": item["node_index"],
                "op": item["op"],
                **notes,
            },
        )

    result = builder.build()
    extra_policies: list[str] = []
    if uses_direct_rne:
        extra_policies.append("tf32-rne/v1")
    if uses_tf32_rna:
        extra_policies.append("tf32-rna/v1")
    if extra_policies:
        result = replace(result, allowed_policies=tuple(sorted({*result.allowed_policies, *extra_policies})))
    return result


def _tf32_plan_admissible(
    info: dict[str, Any],
    p: dict[str, Any],
    *,
    prefer_wgmma: bool = False,
) -> bool:
    """Filter candidate TF32 moves against the exact Coq pass admissibility bounds
    (Tf32ConvPrinter.tg_select_geometry, SplitTf32Recipe.sg_print_tiles, Tf32MmaGemm)."""
    kind = p["kind"]
    if kind == "conv_wgmma" and p["variant"] in ("conv-premised", "conv-pingpong"):
        # Both variants request the guard-free block, which wc_blockb accepts
        # only for an im2col tile. The tuner can probe other shapes and reject
        # their emitted MLIR. A public export must select its fallback here.
        oc = int(info["oc"])
        tile = int(p.get("oc_tile", oc if oc <= 128 else 128 if oc % 128 == 0 else 64))
        ic = int(info["ic"])
        kh, kw = info["kernel"]
        return (tile in (64, 128) and ic > 0 and ic % 32 == 0
                and max(*info["padding"], kw - 1, (kh - 1) * info["dilation"][0]) <= 15)
    if kind == "conv_tf32":
        oc = int(p.get("chunk", info["oc"]))
        taps = 1
        for kd in info["kernel"]:
            taps *= int(kd)
        terms = (int(info["ic"]) // int(info.get("groups", 1))) * taps
        return oc > 0 and terms <= 4608 and (oc % 16 == 0 or (oc % 8 == 0 and oc <= 64))
    if kind == "gemm_splitk":
        m, n, k = int(info["m"]), int(info["n"]), int(info["k"])
        slices = int(p.get("slices", 1))
        body = p.get("body", "")
        if body == "split":
            if k // slices > 10240:
                return False
            if prefer_wgmma:
                # Hopper contraction.tf32_wgmma ["presplit-inkernel"] admits arbitrary M!
                return True
            # Ampere contraction.split_tf32_mma requires BM in {64, 128} dividing slice rows M and BN >= 32 <= N.
            return (m % 64 == 0) and (n >= 32)
        if body == "single":
            if prefer_wgmma and p.get("schedule") in ("tail-128x128", "steady-peel"):
                return False
            return (m >= 128) and (n >= 128) and (k // slices <= 16384) and (slices == 1 or m % 128 == 0)
    if kind == "bmm_split":
        m, n, k = int(info["m"]), int(info["n"]), int(info["k"])
        brows = int(info.get("batch_rows", 0))
        if k > 10240:
            return False
        if prefer_wgmma:
            return True
        if brows:
            return (brows % 64 == 0) and (n >= 32)
        return (m >= 64) and (n >= 32)
    if kind == "bmm_single":
        m, n, k = int(info["m"]), int(info["n"]), int(info["k"])
        return (m >= 128) and (n >= 128) and (k <= 16384)
    if kind in ("bmm_tn_single", "bmm_tn_rne"):
        brows = int(info.get("batch_rows", 0))
        batches = (int(info["m"]) // brows) if brows else 1
        return batches <= 16
    if kind == "conv_gemm":
        body = p.get("body", "")
        slices = int(p.get("slices", 1))
        terms = int(info["ic"]) // int(info.get("groups", 1)) * int(info["kernel"][0]) * int(info["kernel"][1])
        if body == "split":
            return (terms // slices <= 10240) and (prefer_wgmma or int(info["oc"]) >= 32)
        if body == "single":
            return (terms // slices <= 16384) and (int(info["oc"]) >= 128)
    return True


def _select_l3_plan(
    info: dict[str, Any],
    plans: Any,
    *,
    tf32: bool = False,
    prefer_wgmma: bool = False,
) -> dict[str, Any]:
    """Select an admissible L3 plan for one stage.

    For `tf32=False` (exact FP32 ordered baseline), mirrors `engine.Executor.baseline()`:
    when `plans.baseline(info)` picks the default 128x128 GEMM tile on a matrix with
    `m < 128` or `n < 128`, falls back to the first fitting tile in `plans.TILES`,
    then `gemm_padded` (for tiny `m < 8`), else `gemm_folds`.

    For `tf32=True` (PyTorch defaults / TF32-on), selects an admissible TF32 plan from
    `plans.plan_moves(info, base, tf32=True)` when available for the stage family,
    falling back to the admissible exact plan otherwise.
    """
    base = plans.baseline(info)
    if info["family"] == "gemm" and base["kind"] == "gemm_tiles":
        if info.get("a_pitch"):
            # Pitched A rows are refused by ordered_fp32_tiles[_epilogue] at emit-native
            # (`native-argument-metadata-unavailable`, e.g. L3 #32 s129_addmm).
            base = {"kind": "gemm_folds", "block": 256}
        else:
            m, n = info["m"], info["n"]
            bm, bn = base["tile"][0], base["tile"][1]
            if bm > m or bn > n:
                tiles = [list(t) for t in plans.TILES if t[0] <= m and t[1] <= n]
                if tiles:
                    base = {"kind": "gemm_tiles", "tile": tiles[0]}
                else:
                    padded = [list(t) for t in plans.TILES if m < t[0] <= 8 and t[1] <= n]
                    if padded:
                        base = {"kind": "gemm_padded", "rows": padded[0][0], "tile": padded[0], "block": 256}
                    else:
                        base = {"kind": "gemm_folds", "block": 256}

    if not tf32:
        return base

    moves = plans.plan_moves(info, base, tf32=True)
    tf32_moves = [
        p for p in moves
        if plans.numerics(p) == "tf32" and _tf32_plan_admissible(info, p, prefer_wgmma=prefer_wgmma)
    ]
    if not tf32_moves:
        return base

    def _tf32_priority(p: dict[str, Any]) -> tuple[int, int]:
        kind = p["kind"]
        body = p.get("body", "")
        if kind == "conv_wgmma" and prefer_wgmma and (info["oc"] > 128 or tuple(info["stride"]) != (1, 1)):
            return (-1, 0)
        if kind in ("conv_1x1_tf32", "conv_grouped_tf32", "conv_tf32", "bmm_single", "tconv_single"):
            return (0, 0)
        if kind in ("gemm_splitk", "conv_gemm") and body == "single":
            return (1, int(p.get("slices", 1)))
        if kind in ("gemm_splitk", "conv_gemm") and body == "split":
            return (2, int(p.get("slices", 1)))
        if kind == "bmm_split":
            return (2, 0)
        return (3, 0)

    tf32_moves.sort(key=_tf32_priority)
    return tf32_moves[0]


def _maybe_upgrade_wgmma(k: Any) -> Any:
    """When targeting Hopper (`h100@v0`) with `prefer_wgmma=True`, rewrite admissible
    single-TF32 and split-TF32 GEMM steps to Hopper's `contraction.tf32_wgmma`."""
    steps = getattr(k, "steps", ())
    if len(steps) != 1:
        return k
    pname, sites, ints, strs = steps[0]
    src = k.source if isinstance(k.source, bytes) else str(k.source).encode("ascii")
    has_batch_div = b"arith.divui" in src
    if pname == "contraction.tf32_mma_gemm" and not sites and len(ints) == 1 and not strs:
        # Unbatched Tf32Shape with k <= 16384 -> Hopper contraction.tf32_wgmma [grid] ["wide" | ]
        int_args = [int(a[1]) for a in k.arguments if a and a[0] == "integer"]
        k_val = int_args[-1] if int_args else 0
        m_val = int_args[-3] if len(int_args) >= 3 else 0
        n_val = int_args[-2] if len(int_args) >= 3 else 0
        if not has_batch_div and 0 < k_val <= 16384:
            k2 = copy.deepcopy(k)
            variant = ["wide"] if (m_val >= 128 and n_val >= 256) else []
            k2.steps = [("contraction.tf32_wgmma", [], list(ints), variant)]
            return k2
    elif pname == "contraction.split_tf32_mma" and not sites and len(ints) == 1 and not strs:
        # SplitShape with k <= 10240 -> Hopper contraction.tf32_wgmma [grid] ["split" | "presplit-inkernel"].
        # Only genuine batched BMMs with N >= 128 take "presplit-inkernel"; narrow N <= 64 attention P@V
        # (e.g. #43/#44/#50) runs faster on the archived split_tf32_mma kernel.
        int_args = [int(a[1]) for a in k.arguments if a and a[0] == "integer"]
        k_val = int_args[-1] if int_args else 0
        n_val = int_args[-2] if len(int_args) >= 2 else 0
        if 0 < k_val <= 10240:
            if has_batch_div:
                if getattr(k, "family", "") != "bmm" or n_val < 128:
                    return k
                variant = "presplit-inkernel"
            else:
                variant = "split"
            k2 = copy.deepcopy(k)
            k2.steps = [("contraction.tf32_wgmma", [], list(ints), [variant])]
            return k2
    return k


def _masked_softmax_schedule(info, previous, target_profile, problem, flush_subnormal=False):
    """Compose the three score producers with the checked single-pass row schedule."""
    import family_softmax
    import fusion_inline

    producers = [item["kernels"][0] for item in previous if len(item.get("kernels", [])) == 1]
    if [p["op"] for p in producers] != ["aten.eq.Scalar", "aten.mul.Tensor", "aten.masked_fill.Scalar"]:
        raise ValueError("The masked softmax schedule requires adjacent mask, scale and fill stages")
    whole = family_softmax.whole_info(info)
    packet = 4 if target_profile == "h100@v0" and problem in (43, 44) else 1
    if whole["length"] != 512:
        raise ValueError("The archived masked softmax schedule requires width 512")
    plan = {"kind": "softmax_row", "order": "single", "lanes": 32, "steps": 16 // packet,
            "packet": packet, "warps": 4 if target_profile == "h100@v0" else 8, "reciprocal": True,
            "flush_subnormal": bool(flush_subnormal)}
    (row,), workspaces = family_softmax.row_kernels(whole, plan, whole["out"])
    eq, scale, fill = (p["kernel"] for p in producers)

    def inline(producer, consumer):
        (position,) = [b["argument"] for b in producer.contract["buffers"] if b["writable"]]
        return fusion_inline.inline_kernel(producer, consumer, producer.arguments[position][1:])

    scale_fill = inline(scale, fill)
    mask_scores = inline(eq, scale_fill)
    gathered = inline(mask_scores, row)
    row.notes["score_producers"] = [p["stage_id"] for p in producers]
    row.notes["score_candidates"] = [k.source for k in (scale_fill, mask_scores, gathered)]
    return [row], workspaces


def _load_archived_standing_config(
    problem: int,
    target_profile: str,
    tf32: bool,
) -> dict[str, Any] | None:
    """Return the standing beam-tuned config dict for `(problem, target_profile, tf32)`."""
    if target_profile == "a100@v0":
        base = _ROOT / "bench/kernelbench/l3/configs/a100"
        idx_path = base / ("l3_a100_tf32.json" if tf32 else "l3_a100.json")
        if not idx_path.is_file():
            return None
        data = _load_json_maybe_gz(idx_path)
        for m in data.get("models", []):
            if m.get("n") == problem:
                rel = (m.get("config") or {}).get("file")
                cand = base / Path(rel).name if rel else None
                if cand is not None and cand.is_file():
                    cfg = _load_json_maybe_gz(cand)
                    cfg["_archive_env"] = dict(m.get("env") or {})
                    return cfg
        return None
    if target_profile == "h100@v0":
        base = _ROOT / "bench/kernelbench/l3/configs/gh200"
        if not tf32:
            idx_path = base / "l3_gh200.json"
            if not idx_path.is_file():
                return None
            data = _load_json_maybe_gz(idx_path)
            for m in data.get("models", []):
                if m.get("n") == problem:
                    rel = (m.get("config") or {}).get("file")
                    cand = base / Path(rel).name if rel else None
                    if cand is not None and cand.is_file():
                        cfg = _load_json_maybe_gz(cand)
                        cfg["_archive_env"] = dict(m.get("env") or {})
                        return cfg
            return None
        idx_path = base / "l3_gh200_tf32.json"
        if not idx_path.is_file():
            return None
        data = _load_json_maybe_gz(idx_path)
        for m in data.get("standing", []):
            if m.get("n") == problem:
                win = m.get("window")
                cand = base / f"{problem:02d}-tf32-{win}.json"
                if win and cand.is_file():
                    cfg = _load_json_maybe_gz(cand)
                    cfg["_archive_env"] = dict(m.get("env") or {})
                    return cfg
        return None
    return None


def export_l3_model(
    problem: int | tuple[Path, Path] | tuple[dict[str, Any], dict[str, Any]],
    *,
    apply_hoist: bool = True,
    apply_counters: bool = True,
    apply_rnn_split: bool = False,
    apply_dead_elim: bool = False,
    apply_persistent_rnn: bool = False,
    apply_a100_mlp_tuning: bool = False,
    use_archived_standing: bool = False,
    target_profile: str = "a100@v0",
    stage_slice: tuple[int, int] | None = None,
    auto_label: bool = True,
    fresh_workspaces: bool = True,
    allow_partition: bool = False,
    tf32: bool = False,
    prefer_wgmma: bool = False,
    hopper_small_tn: tuple[int, int] | None = None,
    stream_1x1: bool = False,
    folded_1x1: bool = False,
    hopper_direct_tn: bool | None = None,
    premised_intermediates: bool = False,
    hopper_bn_schedule: str | None = None,
    hopper_depthwise_nhwc: bool = False,
    hopper_l3_fusion: bool = False,
    hopper_cat_convolution: bool = False,
    gathered_softmax: bool = False,
    a100_alexnet_direct_stem: bool = False,
    a100_vgg_schedule: str | None = None,
    a100_effnet_ordered_lanes: bool = False,
    attention_cut: str | None = None,
    wide_attention_inputs: bool = False,
    norm_attention_inputs: bool = False,
    nhwc_graph: bool = False,
    nhwc_premised_only: bool = False,
    nhwc_gemm_conv: bool = False,
    nhwc_stem_max_rows: int = 32768,
    hopper_gemv_classifier: bool = False,
    auto_inline: bool = False,
    auto_inline_min_elements: int = 0,
    auto_vec4: bool = False,
    auto_vec4_min_elements: int = 0,
    a100_nhwc_force: bool = False,
    upgrade_fp32_bmm: bool = False,
    use_tf32_mma_bmm: bool = False,
    unpremised_ops: tuple[str, ...] = (),
    single_pass_gemm: bool = False,
    splitk_low_cta: bool = False,
) -> ExportedProgram | list[ExportedProgram | ExternalOpBoundary]:
    """Export a KernelBench L3 construction+graph record to `kcert.program/v1`.

    Follows `engine.py` + `plans.baseline` + `plans.kernels` (never raw `lower.lower`
    alone) so multi-kernel families (BN, BMM, TConv, Span, Cat) emit their full
    baseline kernel sequences and workspaces.

    `attention_cut` exports the retained Hopper source stages between the
    packed Q/K/V and output boundaries for #28/#32/#43/#44. It accepts
    `strict`, `tf32_qk`, or `tf32_mma`. The six-stage GPT source also exposes
    its original pitched mask. `wide_attention_inputs` selects the admissible
    operand bound from the decoded scale and head dimension.

    `apply_a100_mlp_tuning` replays the saved schedules for the full A100 model
    #1, including the ReLU tail in two TF32 split-K reducers.

    Set `hopper_direct_tn=True` to use direct TN GEMM on any Hopper TF32
    export or stage slice with an admitted geometry and caller-backed RNE
    premises for both operands. By default, `prefer_wgmma=True` enables it
    for #1, #3 and #33. K up to 16384 uses the register epilogue. K=32768
    uses four split-K slabs and applies the epilogue in the final reducer.

    `hopper_small_tn=(BM, BN)` selects a small direct TN tile for eligible
    dense GEMM/BMM groups on the Hopper TF32 track. Both operands must
    retain their caller-backed RNE premises at the selected group.

    `premised_intermediates=True` (TF32 exports) lets guard-free TF32 stages,
    including both direct TN routes, read activations written by earlier
    stages. Those activations become public state buffers with declared
    (finite, |x| < 2^54, no-subnormal) clauses. The clauses are NOT proved: an
    entry-time caller check sees the buffer before its producer overwrites it.
    A runner must check every such buffer after the launch. Plain GEMMs then
    keep the guard-free `mma.sync` kernel, which is faster than the guarded
    "wide" WGMMA kernel.

    On Hopper #13, `hopper_bn_schedule="shifted"` replays the archived
    4096-partition shifted-moments batch normalization statistics schedule.
    `"shifted_relu"` also fuses the normalization apply stage and in-place ReLU
    using the checked same-index rewrite. `"shifted_relu_vec4"` uses the archive's
    512-thread mapping and width-four vectorization on the fused stage with the
    original caller ABI. `"shifted_relu_vec4_conv1728"` also uses the archived
    1728-block convolution grid.

    On Hopper #21, `folded_1x1` and `stream_1x1` select the measured expansion
    alternatives. Both project all 192 output channels in one batched GEMM.

    On Hopper, `hopper_depthwise_nhwc` uses the exact channel-vectorized NHWC
    schedule and both caller layout conversions for admissible depthwise convolutions.

    On Hopper, `hopper_l3_fusion` schedules both normalization branches with the
    residual add/ReLU in #8 and both norm/clamp epilogues in #47. The separate
    experimental `hopper_cat_convolution` option fuses the first Fire cat into
    its squeeze convolution in #18.

    `nhwc_graph` keeps CNN activations in NHWC. On Hopper it needs the TF32 WGMMA export. On A100 TF32 it mixes
    layouts per convolution (`l3_nhwc.a100_conv_route`): NHWC `tf32_mma_gemm` for 1x1 and small-image convolutions,
    the NCHW direct window kernel for larger ones and strided stems.

    On A100 #5, `a100_alexnet_direct_stem` selects direct stride-4 TF32
    convolution followed by the checked bias and ReLU epilogue.

    On A100 #12, `a100_vgg_schedule` replays the archived TF32 groups.
    `"prerounded"` uses the original table. `"periodic"` changes the table in
    the three 512-to-512 convolutions at spatial size 28 by 28.

    On A100 #24, `a100_effnet_ordered_lanes` selects one exact ordered lane
    schedule for the 432-to-1728 squeeze-and-excitation expansion.
    """
    lower, plans, engine, R = _import_l3_modules()
    # Only public A/B views can supply the two checked RNE input clauses.
    if hopper_direct_tn and (not tf32 or target_profile != "h100@v0"):
        raise ValueError("hopper_direct_tn requires a Hopper TF32 export")
    if premised_intermediates and not tf32:
        raise ValueError("premised_intermediates requires a TF32 export")
    direct_tn = hopper_direct_tn if hopper_direct_tn is not None else (
        tf32 and prefer_wgmma and target_profile == "h100@v0" and problem in (1, 3, 33)
    )
    if attention_cut is not None:
        if target_profile != 'h100@v0' or stage_slice is not None or problem not in (28, 32, 43, 44):
            raise ValueError('an archived Hopper attention cut requires model 28, 32, 43 or 44 and chooses its own interval')
        if attention_cut not in ('strict', 'tf32_qk', 'tf32_mma', 'strict_warp', 'tf32_mma_pruned'):
            raise ValueError('unknown Hopper attention cut schedule')
        from bench.kernelbench.l1.gemm.sdpa import materialized
        mma = attention_cut in ('tf32_mma', 'tf32_mma_pruned')
        if norm_attention_inputs:
            if problem not in (43,44) or attention_cut == 'tf32_qk':
                raise ValueError('norm-bounded SDPA requires the captured GPT source and a strict or native TF32 schedule')
            wide_attention_inputs = True
        options = dict(wide_inputs=wide_attention_inputs, native_mma=mma)
        if norm_attention_inputs:
            options['norm_inputs'] = True
        if problem in materialized.SCENES:
            shape, _ = materialized.SCENES[problem]
            core = materialized.program(*shape, model=problem, **options)
        else:
            from bench.kernelbench.l1.gemm.sdpa import gpt_capture
            if tf32 and not mma:
                raise ValueError('the archived three-FMA GPT source requires a native TF32 selector')
            core = gpt_capture.program(problem, gpt_capture.prepared_source(problem, archive_track='tf32' if tf32 else 'strict'), **options)
        _, policy = materialized.schedule(attention_cut == 'tf32_qk', mma, wide_attention_inputs, attention_cut in ('strict_warp', 'tf32_mma_pruned'), norm_attention_inputs)
        return replace(core, allowed_policies=('exact', policy))
    if wide_attention_inputs or norm_attention_inputs:
        raise ValueError('attention input contracts require an explicit attention_cut')

    if hopper_depthwise_nhwc and target_profile not in ("a100@v0", "h100@v0"):
        raise ValueError("The NHWC depthwise schedule requires a100@v0 or h100@v0")
    if hopper_l3_fusion and (target_profile != "h100@v0" or problem not in (8, 18, 47) or stage_slice is not None):
        raise ValueError("The Hopper fusion schedule requires a full export of model 8, 18 or 47")
    if hopper_cat_convolution and (target_profile != "h100@v0" or problem != 18 or stage_slice is not None):
        raise ValueError("The experimental cat-convolution schedule requires a full Hopper export of model 18")
    if hopper_small_tn is not None:
        import small_tn
        if (target_profile != "h100@v0" or not tf32 or not prefer_wgmma or hopper_small_tn not in small_tn.TILES):
            raise ValueError("Small TN requires Hopper TF32 WGMMA and a supported (rows, columns) tile")
    vector_bn_relu = hopper_bn_schedule in ("shifted_relu_vec4", "shifted_relu_vec4_conv1728")
    if hopper_bn_schedule is not None:
        if hopper_bn_schedule not in ("shifted", "shifted_relu") and not vector_bn_relu:
            raise ValueError(f"Unknown Hopper BN schedule {hopper_bn_schedule!r}")
        if problem != 13 or target_profile != "h100@v0" or not tf32 or stage_slice is not None:
            raise ValueError("The shifted BN schedule requires the full Hopper TF32 export of model 13")
    if folded_1x1 and stream_1x1:
        raise ValueError("Choose one model 21 expansion schedule")
    if (folded_1x1 or stream_1x1) and (problem != 21 or target_profile != "h100@v0" or not tf32 or stage_slice is not None):
        raise ValueError("The matched 1x1 schedules require the full Hopper TF32 export of model 21")
    if a100_alexnet_direct_stem and (
        problem != 5 or target_profile != "a100@v0" or not tf32 or prefer_wgmma or stage_slice is not None
    ):
        raise ValueError("The direct stem schedule requires the full A100 TF32 export of model 5")
    if a100_vgg_schedule is not None and (
        a100_vgg_schedule not in ("prerounded", "periodic")
        or problem != 12 or target_profile != "a100@v0" or not tf32 or prefer_wgmma or stage_slice is not None
    ):
        raise ValueError("The prerounded and periodic schedules require the full A100 TF32 export of model 12")
    if a100_effnet_ordered_lanes and (
        problem != 24 or target_profile != "a100@v0" or not tf32 or prefer_wgmma or stage_slice is not None
    ):
        raise ValueError("The ordered lane schedule requires the full A100 TF32 export of model 24")

    if isinstance(problem, int):
        src_path = R.CONSTRUCTIONS / f"models/{problem:02d}-sources.json.gz"
        graph_path = R.GRAPHS / f"{problem:02d}-graph.json.gz"
        record = _load_json_maybe_gz(src_path)
        graph = _load_json_maybe_gz(graph_path)
        base_name = f"l3_model_{problem:02d}"
    elif isinstance(problem, tuple) and len(problem) == 2:
        p0, p1 = problem
        if isinstance(p0, dict) and isinstance(p1, dict):
            record = copy.deepcopy(p0)
            graph = copy.deepcopy(p1)
            base_name = str(record.get("name", "l3_custom"))
        else:
            src_path, graph_path = Path(p0), Path(p1)
            record = _load_json_maybe_gz(src_path)
            graph = _load_json_maybe_gz(graph_path)
            base_name = src_path.stem.replace(".json", "")
    else:
        raise TypeError("problem must be an int (1..50), a (sources_path, graph_path) tuple, or (record, graph) dicts")

    values = graph["values"]
    nodes = {n["index"]: n for n in graph["nodes"]}

    standing_cfg: dict[str, Any] | None = None
    if (
        use_archived_standing
        and stage_slice is None
        and isinstance(problem, int)
        and not apply_a100_mlp_tuning
        and a100_vgg_schedule is None
        and hopper_bn_schedule is None
        and not a100_alexnet_direct_stem
        and not a100_effnet_ordered_lanes
        and not folded_1x1
        and not apply_persistent_rnn
    ):
        standing_cfg = _load_archived_standing_config(problem, target_profile, tf32)

    # Record-level rewrites (controlled explicitly by flags, without mutating os.environ)
    if standing_cfg is not None:
        _aenv = standing_cfg.get("_archive_env") or {}
        _rec_bak = copy.deepcopy(record)
        _val_bak = copy.deepcopy(values)
        _nod_bak = copy.deepcopy(nodes)
        _exp_stages = sum(int(g.get("count", 1)) for g in standing_cfg.get("groups", []))

        def _apply_archive_rewrites(rec, nds, vals, *, counters_on: bool, residual_onepass: bool):
            if _aenv.get("KDSL_L3_RNN_SPLIT", "1") != "0":
                lower.split_concat_recurrence(rec, nds, vals)
            if _aenv.get("KDSL_L3_HOIST", "1") != "0":
                lower.hoist_input_projections(rec, nds, vals)
            if counters_on:
                lower.batch_counters(rec, nds, vals)
            if _aenv.get("KDSL_L3_DEAD", "1") != "0":
                lower.eliminate_dead_stages(rec, nds, vals)
            if residual_onepass:
                lower.sink_residual_applies(rec, nds, vals)

        _cnt_on = _aenv.get("KDSL_L3_COUNTERS", "1") != "0"
        _res_op = _aenv.get("KDSL_L3_RESIDUAL_ONEPASS", "0") == "1"
        _apply_archive_rewrites(record, nodes, values, counters_on=_cnt_on, residual_onepass=_res_op)
        full_sequence, full_parts = lower.stages(record["sequence"], nodes, values)
        if len(full_sequence) != _exp_stages and _cnt_on:
            # Some archived configs (e.g. GH200) were generated with KDSL_L3_COUNTERS=0 without recording env
            _r2, _v2, _n2 = copy.deepcopy(_rec_bak), copy.deepcopy(_val_bak), copy.deepcopy(_nod_bak)
            _apply_archive_rewrites(_r2, _n2, _v2, counters_on=False, residual_onepass=_res_op)
            _fs2, _fp2 = lower.stages(_r2["sequence"], _n2, _v2)
            if len(_fs2) == _exp_stages:
                record, values, nodes = _r2, _v2, _n2
                full_sequence, full_parts = _fs2, _fp2
    else:
        if apply_rnn_split:
            lower.split_concat_recurrence(record, nodes, values)
        if apply_hoist:
            lower.hoist_input_projections(record, nodes, values)
        if apply_counters:
            lower.batch_counters(record, nodes, values)
        if apply_dead_elim:
            lower.eliminate_dead_stages(record, nodes, values)
        full_sequence, full_parts = lower.stages(record["sequence"], nodes, values)
    standing_ex: Any = None
    standing_groups: dict[int, dict[str, Any]] = {}
    standing_inline_groups: list[dict[str, Any]] = []
    if standing_cfg is not None:
        import family_cell as _fc  # type: ignore
        import family_persistent as _fp_s  # type: ignore
        import gemv_warp as _gw  # type: ignore

        try:
            _ex = object.__new__(engine.Executor)
            _ex.problem = problem
            _ex.profile = target_profile
            _ex.record = record
            _ex.graph = graph
            _ex.values = values
            _ex.sequence = full_sequence
            _ex.nodes = [nodes[e["node"]] for e in full_sequence]
            _ex.infos = [
                engine.graph_stage_info(plans.stage_info(lower.lower(n, values, log={}, part=p)), graph)
                for n, p in zip(_ex.nodes, full_parts)
            ]
            for _inf in _ex.infos:
                if _inf.get("family") == "conv":
                    _inf["target_profile"] = target_profile
                    _inf["separate_winograd_planes"] = True
                    _inf["separate_fft_buffers"] = True
                elif _inf.get("family") == "rnn_step":
                    _inf["separate_h_prev"] = True
                elif _inf.get("family") in ("gemm", "bmm") and target_profile == "h100@v0" and tf32:
                    _inf["wgmma_rne_via_tf32"] = True
            if _gw.CLASSIFIER or (standing_cfg.get("_archive_env") or {}).get("KDSL_GEMV_CLASSIFIER") == "1":
                for _ci in _gw.classifier_stages(_ex.nodes, values, _ex.infos):
                    _ex.infos[_ci]["gemv_classifier"] = True
            _ex.outputs_of_model = {values[v]["storage"] for v in R.refs(record.get("outputs", [])) if v in values}
            _prot = (
                _ex.outputs_of_model
                | {values[v]["storage"] for v in R.refs(record.get("state_after", {})) if v in values}
                | {v["storage"] for v in values.values() if v.get("label")}
            )
            _ex.cells = _fc.find(full_sequence, nodes, values, _prot)
            for _first, _cell in _ex.cells.items():
                _ex.infos[_first]["cell"] = _cell
            _ex.persistent, _ex.persistent_refused = {}, {}
            try:
                _ex.persistent = _fp_s.find(_ex)
            except lower.Unsupported as _pe:
                _ex.persistent_refused = {"all": str(_pe)}
            _expected_stages = sum(int(g.get("count", 1)) for g in standing_cfg.get("groups", []))
            standing_inline_groups: list[dict[str, Any]] = []
            rnn_pingpong_ws: dict[int, dict[str, int]] = {}
            rnn_interleave_after: dict[int, tuple[str, str, str, int, int]] = {}
            if _expected_stages == len(full_sequence):
                standing_ex = _ex
                # Redirect chained rnn_step stages sharing one internal storage to even/odd ping-pong
                # buffers + 1 single vectorized interleave kernel at the end (eliminates T-1 copy launches).
                _ri = 0
                while _ri < len(_ex.infos):
                    if _ex.infos[_ri].get("family") == "rnn_step":
                        _h_st = _ex.infos[_ri]["out"][0]
                        _step_el = int(_ex.infos[_ri]["out_elements"])
                        if _h_st not in _prot and int(_ex.infos[_ri]["out"][1]) == 0:
                            _rj = _ri + 1
                            while (
                                _rj < len(_ex.infos)
                                and _ex.infos[_rj].get("family") == "rnn_step"
                                and _ex.infos[_rj]["out"] == (_h_st, (_rj - _ri) * _step_el)
                                and _ex.infos[_rj]["h"] == (_h_st, (_rj - _ri - 1) * _step_el)
                            ):
                                _rj += 1
                            _n_steps = _rj - _ri
                            if _n_steps >= 2:
                                _even_st = f"ws:rnn-even:{_h_st}"
                                _odd_st = f"ws:rnn-odd:{_h_st}"
                                _even_w = ((_n_steps + 1) // 2) * _step_el
                                _odd_w = (_n_steps // 2) * _step_el
                                for _t in range(_n_steps):
                                    _inf_t = _ex.infos[_ri + _t]
                                    _dst = _even_st if (_t % 2 == 0) else _odd_st
                                    _inf_t["out"] = (_dst, (_t // 2) * _step_el)
                                    if _t >= 1:
                                        _src = _even_st if ((_t - 1) % 2 == 0) else _odd_st
                                        _inf_t["h"] = (_src, ((_t - 1) // 2) * _step_el)
                                    _inf_t["separate_h_prev"] = False
                                rnn_pingpong_ws[_ri] = {_even_st: _even_w, _odd_st: _odd_w}
                                rnn_interleave_after[_rj - 1] = (_even_st, _odd_st, _h_st, _n_steps, _step_el)
                            _ri = _rj
                            continue
                    _ri += 1
                standing_groups = {}
                for _g in standing_cfg.get("groups", []):
                    _gp = _g.get("plan") or {}
                    if _gp.get("kind") == "inline" and isinstance(_gp.get("plans"), list):
                        standing_inline_groups.append(_g)
                        _sub_plans = _gp["plans"]
                        _sub_counts = _gp.get("counts") or [1] * len(_sub_plans)
                        _cur = int(_g["first"])
                        for _sp, _sc in zip(_sub_plans, _sub_counts):
                            standing_groups[_cur] = {"first": _cur, "count": int(_sc), "plan": _sp}
                            _cur += int(_sc)
                    else:
                        standing_groups[int(_g["first"])] = _g
                if gathered_softmax and problem in (43, 44) and standing_groups:
                    _gdrop: set[int] = set()
                    for _si, _sinf in enumerate(standing_ex.infos):
                        if _sinf.get("family") == "softmax" and _sinf.get("role") == "stats" and _si >= 3:
                            _gdrop.update((_si - 3, _si - 2, _si - 1, _si, _si + 1))
                    if _gdrop:
                        for _di in _gdrop:
                            standing_groups.pop(_di, None)
                        standing_inline_groups = [
                            _ig for _ig in standing_inline_groups
                            if _gdrop.isdisjoint(range(int(_ig["first"]), int(_ig["first"]) + int(_ig.get("count", 1))))
                        ]
            else:
                standing_ex = None
                standing_groups = {}
        except Exception:
            standing_ex = None
            standing_groups = {}
            rnn_pingpong_ws = {}
            rnn_interleave_after = {}
    else:
        rnn_pingpong_ws = {}
        rnn_interleave_after = {}
    archived_groups = {}
    bn_relu_group = None
    hopper_conv_group = None
    if apply_a100_mlp_tuning and problem == 1 and target_profile == "a100@v0" and stage_slice is None:
        track = "tf32" if tf32 else "strict"
        path = _ROOT / "bench/kernelbench/l3/configs/a100" / f"01-{track}.json"
        archived_groups = {group["first"]: group for group in _load_json_maybe_gz(path)["groups"]}
    if a100_vgg_schedule is not None:
        path = _ROOT / "bench/kernelbench/l3/configs/a100/12-tf32.json"
        archived_groups = {group["first"]: group for group in _load_json_maybe_gz(path)["groups"]}

    if hopper_bn_schedule is not None:
        path = _ROOT / "bench/kernelbench/l3/configs/gh200/13-tf32-i1517.json"
        groups = _load_json_maybe_gz(path)["groups"]
        archived_groups = {group["first"]: group for group in groups if group["plan"]["kind"] == "bn_stats"}
        if len(archived_groups) != 1:
            raise ValueError("The #13 archive must identify one batch normalization statistics group")
        if hopper_bn_schedule != "shifted":
            tails = [group for group in groups if group["plan"]["kind"] == "bn_apply" and group["count"] == 2]
            if len(tails) != 1:
                raise ValueError("The #13 archive must identify one batch normalization and ReLU pair")
            bn_relu_group = tails[0]
        if hopper_bn_schedule == "shifted_relu_vec4_conv1728":
            convolutions = [group for group in groups if group["plan"]["kind"] == "conv_tf32" and group["count"] == 1]
            if len(convolutions) != 1:
                raise ValueError("The #13 archive must identify one TF32 convolution stage")
            hopper_conv_group = convolutions[0]

    # Compute boundary storage sets for stage_slice or partitioning
    if stage_slice is not None:
        lo, hi = int(stage_slice[0]), int(stage_slice[1])
        prefix_entries = full_sequence[:lo]
        active_entries = full_sequence[lo:hi]
        active_parts = full_parts[lo:hi]
        suffix_entries = full_sequence[hi:]
    else:
        lo = 0
        prefix_entries = []
        active_entries = full_sequence
        active_parts = full_parts
        suffix_entries = []

    prefix_writes: set[str] = set()
    for entry in prefix_entries:
        _, w = lower.node_storages(nodes[entry["node"]], values)
        prefix_writes |= w

    suffix_reads: set[str] = set()
    for entry in suffix_entries:
        r, _ = lower.node_storages(nodes[entry["node"]], values)
        suffix_reads |= r

    # Global observable storage classification
    labeled_inputs: set[str] = set()
    labeled_buffer_state: set[str] = set()
    storage_labels: dict[str, str] = {}
    for v in values.values():
        lbl = v.get("label") or ""
        if not lbl:
            continue
        st_name = v["storage"]
        storage_labels.setdefault(st_name, lbl)
        kind, _, _ = lbl.partition(":")
        if kind in ("parameter", "input"):
            labeled_inputs.add(st_name)
        elif kind in ("buffer", "state"):
            labeled_buffer_state.add(st_name)

    rng_storages = {st_name for _, st_name, _ in R.external_rng(record)}
    model_outputs = {values[v]["storage"] for v in R.refs(record.get("outputs", [])) if v in values}
    model_state_after = {values[v]["storage"] for v in R.refs(record.get("state_after", {})) if v in values}

    direct_inputs = labeled_inputs | labeled_buffer_state | prefix_writes
    reader_count = Counter()
    if direct_tn or (nhwc_graph and target_profile == "a100@v0"):
        for entry in full_sequence:
            readers, _ = lower.node_storages(nodes[entry["node"]], values)
            reader_count.update(readers)
    small_tn_inputs = labeled_inputs | labeled_buffer_state | prefix_writes if hopper_small_tn is not None else set()

    # Optional persistent RNN/LSTM/GRU layer collapsing (collapses thousands of unrolled
    # recurrent timesteps into looped `b3_source` kernels lowered by `loop.persistent_rnn`).
    persistent_layers: dict[int, dict[str, Any]] = {}
    hopper_rnn_plans: list[dict[str, Any]] = []
    persistent_ex: Any = None
    fp_mod: Any = None
    if apply_persistent_rnn and stage_slice is None and isinstance(problem, int):
        from types import SimpleNamespace
        import family_persistent as _fp  # type: ignore

        fp_mod = _fp
        seq_nodes = [nodes[e["node"]] for e in full_sequence]
        protected = model_outputs | model_state_after

        class _LazyInfos:
            def __init__(self) -> None:
                self._cache: dict[int, dict[str, Any]] = {}

            def __getitem__(self, idx: int) -> dict[str, Any]:
                if idx not in self._cache:
                    k0 = lower.lower(seq_nodes[idx], values, log={}, part=full_parts[idx])
                    self._cache[idx] = engine.graph_stage_info(plans.stage_info(k0), graph)
                return self._cache[idx]

        li = _LazyInfos()
        persistent_ex = SimpleNamespace(
            sequence=full_sequence,
            nodes=seq_nodes,
            values=values,
            record=record,
            graph=graph,
            problem=problem,
            profile=target_profile,
            infos=li,
            out_elements=lambda idx, _li=li: _li[idx]["out_elements"],
            protected_storages=lambda _p=protected: _p,
        )
        persistent_layers = fp_mod.find(persistent_ex)
        if persistent_layers and target_profile == "h100@v0" and 35 <= problem <= 42:
            track = "tf32-tsweep" if tf32 else "strict"
            path = _ROOT / "bench/kernelbench/l3/configs/gh200" / f"{problem:02d}-{track}.json"
            # The archived beam removes dead timesteps before grouping. Parameter labels
            # still identify the same recurrent layers in the unpruned public graph.
            hopper_rnn_plans = [g["plan"] for g in _load_json_maybe_gz(path)["groups"]
                                if g["plan"]["kind"] == "persistent_rnn"]
            layers = [persistent_layers[i]["layer"] for i in sorted(persistent_layers)]
            if layers != list(range(len(hopper_rnn_plans))):
                raise ValueError("Archived Hopper RNN layers do not match the source parameter labels")

    # Lower each stage entry in active_entries through plans.baseline + plans.kernels
    # Collect contiguous supported segments interleaved with ExternalOpBoundary items.
    raw_items: list[dict[str, Any]] = []
    unpremised_storages: set[str] = set()
    skip_until = -1
    alexnet_stem_selected = False
    effnet_expansion_selected = False
    nhwc_tracker = None
    fused_bn_partials: dict[int, tuple[int, str, str, dict[str, Any]]] = {}
    nhwc_a100 = nhwc_graph and target_profile == "a100@v0" and tf32
    if nhwc_a100 or (
        (nhwc_graph or __import__("os").environ.get("KCERT_L3_NHWC_GRAPH") == "1")
        and target_profile == "h100@v0" and tf32 and prefer_wgmma
    ):
        from bench.export import l3_nhwc as _l3_nhwc
        nhwc_tracker = _l3_nhwc.NHWCTracker(values, model_outputs)

    def _compute_nhwc_bn_stats_plan(_bn_info: dict[str, Any], _sg: Any) -> dict[str, Any]:
        _bn_plan = dict(_sg["plan"]) if (_sg and (_sg.get("plan") or {}).get("kind") == "bn_stats") else plans.baseline(_bn_info)
        if _bn_plan.get("chunking") == "strided4":
            _bn_plan["chunking"] = "strided"
        _bn_plan.pop("aligned", None)
        if nhwc_gemm_conv and _bn_plan.get("split", 0) and int(_bn_plan["split"]) < 132:
            _d = int(_bn_info["n"]) * int(_bn_info["h"]) * int(_bn_info["w"])
            _divs = [s for s in range(1, min(_d // 2, 512) + 1) if _d % s == 0]
            _big = [s for s in _divs if s >= 132]
            if _big:
                _best_split = _big[0]
            elif _divs:
                _best_split = _divs[-1]
            else:
                _best_split = int(_bn_plan["split"])
            if _best_split > int(_bn_plan["split"]):
                _bn_plan["split"] = _best_split
                if _bn_plan.get("unroll", 0) and (_d // _best_split) < int(_bn_plan["unroll"]):
                    _bn_plan["unroll"] = 0
        return _bn_plan

    def _try_fuse_splitk_bn_partials(_ks: list[Any], _cout: tuple[str, int], _next_idx: int) -> None:
        return
    for rel_idx, (entry, part) in enumerate(zip(active_entries, active_parts)):
        abs_idx = lo + rel_idx
        if abs_idx < skip_until:
            continue
        node = nodes[entry["node"]]
        op_name = node["op"]
        weight_workspace = None
        split_workspace = None
        nhwc_pre_ks: list[Any] = []
        nhwc_pre_ws: dict[str, int] = {}
        nhwc_handled = False
        if nhwc_tracker is not None and standing_ex is not None and abs_idx < len(standing_ex.infos):
            from bench.export import l3_nhwc as _l3_nhwc
            _ninf = standing_ex.infos[abs_idx]
            _nfam = _ninf.get("family")
            if _nfam == "conv" and nhwc_a100:
                from family_conv import Geometry as _ConvGeom
                _cg = _ConvGeom.of(_ninf)
                _sg = standing_groups.get(abs_idx)
                if (hopper_depthwise_nhwc and _l3_nhwc.nhwc_depthwise_ok(_cg)
                        and _ninf["out"][0] not in model_outputs):
                    standing_groups.pop(abs_idx, None)
                    _x_shape = (_cg.batch, _cg.ic, _cg.spatial[0], _cg.spatial[1])
                    _x_nhwc = nhwc_tracker.ensure_nhwc(_ninf["a"], _x_shape, nhwc_pre_ks, nhwc_pre_ws)
                    _ctail, _cout = [], _ninf["out"]
                    if rel_idx + 1 < len(active_entries) and nodes[active_entries[rel_idx + 1]["node"]]["op"] in (
                            "aten.relu.default", "aten.relu_.default"):
                        _rinfo = standing_ex.infos[abs_idx + 1]
                        if (_rinfo["x"] == _cout and _rinfo["out"][0] not in model_outputs
                                and (_rinfo["out"] == _cout or reader_count[_cout[0]] == 1)):
                            _ctail, _cout = ["relu"], _rinfo["out"]
                            skip_until = abs_idx + 2
                            standing_groups.pop(abs_idx + 1, None)
                    ks, ws = _l3_nhwc.nhwc_depthwise_kernels(_cg, _ninf, _x_nhwc, _cout, tail=_ctail)
                    ks = nhwc_pre_ks + ks
                    ws = {**nhwc_pre_ws, **ws}
                    nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, _cg.out[0], _cg.out[1]))
                    op_name = "nhwc_depthwise"
                    nhwc_handled = True
                else:
                    _route = None if _ninf["out"][0] in model_outputs else _l3_nhwc.a100_conv_route(
                        _cg, resident=_ninf["a"][0] in nhwc_tracker.nhwc_storages,
                        recorded=(_sg or {}).get("plan"),
                        force_nhwc=a100_nhwc_force)
                    if _route is not None:
                        standing_groups.pop(abs_idx, None)
                        _ctail, _cout = [], _ninf["out"]
                        if rel_idx + 1 < len(active_entries) and nodes[active_entries[rel_idx + 1]["node"]]["op"] in (
                                "aten.relu.default", "aten.relu_.default"):
                            _rinfo = standing_ex.infos[abs_idx + 1]
                            if (_rinfo["x"] == _cout and _rinfo["out"][0] not in model_outputs
                                    and (_rinfo["out"] == _cout or reader_count[_cout[0]] == 1)):
                                _ctail, _cout = ["relu"], _rinfo["out"]
                                skip_until = abs_idx + 2
                                standing_groups.pop(abs_idx + 1, None)
                        if _sg is not None and int(_sg.get("count", 1)) > 1 + len(_ctail):
                            raise ValueError(f"NHWC export cannot split the recorded group at stage {abs_idx}")
                        if _route["layout"] == "nhwc":
                            _x = nhwc_tracker.ensure_nhwc(
                                _ninf["a"], (_cg.batch, _cg.ic, *_cg.spatial), nhwc_pre_ks, nhwc_pre_ws)
                            ks, ws = _l3_nhwc.a100_nhwc_conv_kernels(
                                _cg, _ninf, _x, _cout, _ctail, slices=_route["slices"])
                            nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, *_cg.out))
                            op_name = "nhwc_conv"
                        else:
                            _x = nhwc_tracker.ensure_nchw(_ninf["a"], nhwc_pre_ks, nhwc_pre_ws)
                            ks, ws = _l3_nhwc.a100_direct_conv_kernels(_cg, _ninf, _x, _cout, _ctail, _route)
                            nhwc_tracker.mark_nchw(_cout[0])
                            op_name = "nchw_conv"
                        ks = nhwc_pre_ks + ks
                        ws = {**nhwc_pre_ws, **ws}
                        nhwc_handled = True
            elif (_nfam == "tconv" and nhwc_a100 and _ninf["a"][0] in nhwc_tracker.nhwc_storages
                    and _ninf["out"][0] not in model_outputs and _l3_nhwc.a100_nhwc_tconv_ok(_ninf)):
                # Only on an NHWC-resident input: converting one for the up-convolution alone measured no gain on #45.
                standing_groups.pop(abs_idx, None)
                ks, ws = _l3_nhwc.a100_nhwc_tconv_kernels(_ninf, _ninf["a"], _ninf["out"])
                nhwc_tracker.mark_nhwc(
                    _ninf["out"][0],
                    (_ninf["batch"], _ninf["oc"], _ninf["h"] * _ninf["kh"], _ninf["w"] * _ninf["kw"]))
                op_name = "nhwc_conv_transpose"
                nhwc_handled = True
            elif _nfam == "conv":
                from family_conv import Geometry as _ConvGeom
                _cg = _ConvGeom.of(_ninf)
                _use_wgmma_conv = _l3_nhwc.nhwc_conv_ok(_cg, premised_only=nhwc_premised_only) and _ninf["out"][0] not in model_outputs
                _use_gemm_general = (not _use_wgmma_conv) and nhwc_gemm_conv and _l3_nhwc.nhwc_gemm_conv_ok(_cg) and _ninf["out"][0] not in model_outputs
                _use_stem_wgmma = (
                    (not _use_wgmma_conv) and (not _use_gemm_general) and nhwc_gemm_conv
                    and _l3_nhwc.nhwc_stem_conv_ok(_cg) and (_cg.batch * _cg.out[0] * _cg.out[1] <= nhwc_stem_max_rows)
                    and _ninf["out"][0] not in model_outputs
                )
                _use_dw_nhwc = (
                    (not _use_wgmma_conv) and (not _use_gemm_general) and (not _use_stem_wgmma)
                    and hopper_depthwise_nhwc and _l3_nhwc.nhwc_depthwise_ok(_cg)
                    and _ninf["out"][0] not in model_outputs
                )
                if _use_wgmma_conv:
                    standing_groups.pop(abs_idx, None)
                    _x_shape = (_cg.batch, _cg.ic, _cg.spatial[0], _cg.spatial[1])
                    _x_nhwc = nhwc_tracker.ensure_nhwc(_ninf["a"], _x_shape, nhwc_pre_ks, nhwc_pre_ws)
                    _ctail: list[Any] = []
                    _cout = _ninf["out"]
                    # Fuse immediate standalone relu / relu_ on this conv output if sole reader
                    if (rel_idx + 1 < len(active_entries)
                            and nodes[active_entries[rel_idx + 1]["node"]]["op"] in ("aten.relu.default", "aten.relu_.default")):
                        _rnode = nodes[active_entries[rel_idx + 1]["node"]]
                        _rinfo = plans.stage_info(lower.lower(_rnode, values, log={}, part=active_parts[rel_idx + 1]))
                        if _rinfo["x"] == _cout and (_rinfo["out"] == _cout or reader_count[_cout[0]] == 1):
                            _ctail = ["relu"]
                            _cout = _rinfo["out"]
                            skip_until = abs_idx + 2
                            standing_groups.pop(abs_idx + 1, None)
                    _x_rounded = _x_nhwc[0] in nhwc_tracker.rounded_storages or _x_nhwc[0].startswith("ws:nhwc:")
                    ks, ws = _l3_nhwc.nhwc_conv_kernels(_cg, _ninf, _x_nhwc, _cout, tail=_ctail, x_is_rounded=_x_rounded)
                    if not _ctail:
                        _try_fuse_splitk_bn_partials(ks, _cout, abs_idx + 1)
                    ks = nhwc_pre_ks + ks
                    ws = {**nhwc_pre_ws, **ws}
                    nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, _cg.out[0], _cg.out[1]), rounded=False)
                    op_name = "nhwc_conv_wgmma"
                    nhwc_handled = True
                elif _use_gemm_general:
                    standing_groups.pop(abs_idx, None)
                    _x_shape = (_cg.batch, _cg.ic, _cg.spatial[0], _cg.spatial[1])
                    _x_nhwc = nhwc_tracker.ensure_nhwc(_ninf["a"], _x_shape, nhwc_pre_ks, nhwc_pre_ws)
                    _ctail = []
                    _cout = _ninf["out"]
                    # Fuse immediate standalone relu / relu_ on this conv output if sole reader
                    if (rel_idx + 1 < len(active_entries)
                            and nodes[active_entries[rel_idx + 1]["node"]]["op"] in ("aten.relu.default", "aten.relu_.default")):
                        _rnode = nodes[active_entries[rel_idx + 1]["node"]]
                        _rinfo = plans.stage_info(lower.lower(_rnode, values, log={}, part=active_parts[rel_idx + 1]))
                        if _rinfo["x"] == _cout and (_rinfo["out"] == _cout or reader_count[_cout[0]] == 1):
                            _ctail = ["relu"]
                            _cout = _rinfo["out"]
                            skip_until = abs_idx + 2
                            standing_groups.pop(abs_idx + 1, None)
                    ks, ws = _l3_nhwc.nhwc_gemm_conv_kernels(_cg, _ninf, _x_nhwc, _cout, tail=_ctail)
                    if not _ctail and not _cg.bias:
                        _try_fuse_splitk_bn_partials(ks, _cout, abs_idx + 1)
                    ks = nhwc_pre_ks + ks
                    ws = {**nhwc_pre_ws, **ws}
                    nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, _cg.out[0], _cg.out[1]), rounded=False)
                    op_name = "nhwc_conv_wgmma_gemm"
                    nhwc_handled = True
                elif _use_stem_wgmma:
                    standing_groups.pop(abs_idx, None)
                    _ctail = []
                    _cout = _ninf["out"]
                    if (rel_idx + 1 < len(active_entries)
                            and nodes[active_entries[rel_idx + 1]["node"]]["op"] in ("aten.relu.default", "aten.relu_.default")):
                        _rnode = nodes[active_entries[rel_idx + 1]["node"]]
                        _rinfo = plans.stage_info(lower.lower(_rnode, values, log={}, part=active_parts[rel_idx + 1]))
                        if _rinfo["x"] == _cout and (_rinfo["out"] == _cout or reader_count[_cout[0]] == 1):
                            _ctail = ["relu"]
                            _cout = _rinfo["out"]
                            skip_until = abs_idx + 2
                            standing_groups.pop(abs_idx + 1, None)
                    ks, ws = _l3_nhwc.nhwc_stem_conv_kernels(_cg, _ninf, _ninf["a"], _cout, tail=_ctail)
                    nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, _cg.out[0], _cg.out[1]), rounded=False)
                    op_name = "nhwc_stem_conv_wgmma"
                    nhwc_handled = True
                elif _use_dw_nhwc:
                    standing_groups.pop(abs_idx, None)
                    _x_shape = (_cg.batch, _cg.ic, _cg.spatial[0], _cg.spatial[1])
                    _x_nhwc = nhwc_tracker.ensure_nhwc(_ninf["a"], _x_shape, nhwc_pre_ks, nhwc_pre_ws)
                    _cout = _ninf["out"]
                    ks, ws = _l3_nhwc.nhwc_depthwise_kernels(_cg, _ninf, _x_nhwc, _cout)
                    ks = nhwc_pre_ks + ks
                    ws = {**nhwc_pre_ws, **ws}
                    nhwc_tracker.mark_nhwc(_cout[0], (_cg.batch, _cg.oc, _cg.out[0], _cg.out[1]), rounded=False)
                    op_name = "nhwc_depthwise"
                    nhwc_handled = True
            elif _nfam == "bn" and (
                _ninf["x"][0] in nhwc_tracker.nhwc_storages
                or (_ninf["x"][1] == 0 and _ninf["x"][0] in nhwc_tracker.nhwc_copy)
                or (
                    not nhwc_a100 and nhwc_gemm_conv and _ninf["role"] == "stats"
                    and _ninf["x"][1] == 0 and _ninf["x"][0] in nhwc_tracker.storage_shapes
                    and int(_ninf["c"]) % 4 == 0
                    and any(
                        standing_ex.infos[_look].get("family") == "conv"
                        and _l3_nhwc.nhwc_conv_ok(
                            __import__("family_conv").Geometry.of(standing_ex.infos[_look]),
                            premised_only=nhwc_premised_only,
                        )
                        for _look in range(abs_idx + 1, min(len(standing_ex.infos), abs_idx + 5))
                    )
                )
            ):
                import family_bn as _fbn
                _sg = standing_groups.pop(abs_idx, None)
                _bn_info = copy.deepcopy(_ninf)
                _bn_info["nhwc"] = True
                _bn_orig_x = _bn_info["x"]
                if _bn_orig_x[0] not in nhwc_tracker.nhwc_storages:
                    _bn_x_sh = (int(_bn_info["n"]), int(_bn_info["c"]), int(_bn_info["h"]), int(_bn_info["w"]))
                    _bn_x_nhwc = nhwc_tracker.ensure_nhwc(_bn_orig_x, _bn_x_sh, nhwc_pre_ks, nhwc_pre_ws)
                    _bn_info["x"] = _bn_x_nhwc
                    _bn_info["buffers"]["x"] = _bn_x_nhwc
                    _bn_src_sh = _bn_x_sh
                else:
                    _bn_src_sh = nhwc_tracker.nhwc_storages[_bn_orig_x[0]]
                if _bn_info["role"] == "stats":
                    if abs_idx in fused_bn_partials:
                        _bns, _p1, _p2, _bn_plan = fused_bn_partials.pop(abs_idx)
                        _all_ks, _all_ws = _fbn.kernels(_bn_info, _bn_plan, [], _bn_info["out"])
                        # Drop partials_shifted (_all_ks[0]), keep reduce_shifted (+ optional update) reading _p1/_p2
                        _old_a = f"ws:bn:{int(_bn_info['c']) * _bns}:a"
                        _old_b = f"ws:bn:{int(_bn_info['c']) * _bns}:b"
                        _kept_ks = []
                        for _rk in _all_ks[1:]:
                            _rk = copy.deepcopy(_rk)
                            _rk.arguments = [
                                ("buffer", _p1 if _a[1] == _old_a else (_p2 if _a[1] == _old_b else _a[1]), _a[2])
                                if _a[0] == "buffer" else _a
                                for _a in _rk.arguments
                            ]
                            _kept_ks.append(_rk)
                        ks = nhwc_pre_ks + _kept_ks
                        ws = {**nhwc_pre_ws, **{_p1 if _k == _old_a else (_p2 if _k == _old_b else _k): _v for _k, _v in _all_ws.items()}}
                        op_name = "nhwc_bn_stats_fused"
                    else:
                        _bn_n, _bn_c, _bn_hw, _bn_d, _bn_total = _fbn.dims(_bn_info)
                        _bn_cta_ok = (_bn_c >= 256 or _bn_d <= 2048) if nhwc_a100 else (_bn_c >= 32 or _bn_d <= 2048)
                        if (nhwc_gemm_conv or nhwc_a100) and _bn_d > 1 and _bn_c % 4 == 0 and _bn_cta_ok:
                            _text, _site, _buffers = _fbn.ordered_stats_source(_bn_info, update=True)
                            _var = (f"ws:bn:{_bn_c}:var", 0)
                            _b = _bn_info["buffers"]
                            _m = float(_bn_info["momentum"])
                            _eps = float(_bn_info["eps"])
                            _blk = 256 if _bn_d >= 256 else (128 if _bn_d >= 128 else 64)
                            _cta_notes = {k: _bn_info[k] for k in ("n", "c", "h", "w", "momentum", "eps")}
                            _cta_notes["nhwc_bn_stats_cta"] = {
                                "variant": "nhwc_bn_stats",
                                "d": _bn_d,
                                "c": _bn_c,
                                "block": _blk,
                                "inv_d_hex": _fbn.word(1.0 / float(_bn_d)),
                                "eps_hex": _fbn.word(_eps),
                                "mom_hex": _fbn.word(_m),
                                "omm_hex": _fbn.word(1.0 - _m),
                                "bessel_hex": _fbn.word(float(_bn_d) / float(_bn_d - 1)),
                            }
                            _k = _fbn.make_kernel(
                                "stats", _text, _buffers,
                                [_b["x"], _b["save_mean"], _b["save_invstd"], _var, _b["running_mean"], _b["running_var"]],
                                _bn_c, _bn_c, [], _cta_notes,
                            )
                            ks = nhwc_pre_ks + [_k]
                            ws = {**nhwc_pre_ws, _var[0]: _bn_c}
                            op_name = "nhwc_bn_stats_cta"
                        else:
                            _bn_plan = _compute_nhwc_bn_stats_plan(_bn_info, _sg)
                            ks, ws = _fbn.kernels(_bn_info, _bn_plan, [], _bn_info["out"])
                            ks = nhwc_pre_ks + ks
                            ws = {**nhwc_pre_ws, **ws}
                            op_name = "nhwc_bn_stats"
                    nhwc_handled = True
                elif _bn_info["role"] == "apply":
                    _bn_plan = dict(_sg["plan"]) if (_sg and (_sg.get("plan") or {}).get("kind") == "bn_apply") else plans.baseline(_bn_info)
                    # Fuse TF32-RNA rounding into NHWC bn_apply when its consumer is a guarded conv (eliminates
                    # separate round_tf32_rna HBM round-trip, e.g. -1.13 ms on DenseNet121).
                    _next_is_guarded_conv = False
                    _after_bn = abs_idx + (int(_sg.get("count", 1)) if _sg else 1)
                    if _after_bn < len(standing_ex.infos) and standing_ex.infos[_after_bn].get("family") == "conv":
                        from family_conv import Geometry as _ConvGeom
                        _ncg = _ConvGeom.of(standing_ex.infos[_after_bn])
                        _next_is_premised = (
                            nhwc_premised_only
                            or (
                                tuple(_ncg.stride) == (1, 1)
                                and (_ncg.oc in (32, 64, 128) or (not _ncg.bias and _ncg.oc >= 256 and _ncg.oc % 128 == 0 and _ncg.oc <= 4096))
                            )
                        )
                        if not nhwc_a100 and _l3_nhwc.nhwc_conv_ok(_ncg, premised_only=nhwc_premised_only) and not _next_is_premised:
                            _next_is_guarded_conv = True
                    if _next_is_guarded_conv:
                        _bn_info["round_tf32_rna"] = True
                    if _bn_info["c"] % 4 != 0:
                        _bn_plan["vector"] = False
                    elif (nhwc_gemm_conv or nhwc_a100) and not _next_is_guarded_conv and not _bn_plan.get("vector"):
                        # In NHWC, C is innermost and divisible by 4 -> always vectorize by 4 (LDG.128/STG.128).
                        _total = int(_bn_info["n"]) * int(_bn_info["c"]) * int(_bn_info["h"]) * int(_bn_info["w"])
                        _blk = 256
                        _bn_plan["vector"] = True
                        _bn_plan["block"] = _blk
                        _bn_plan["grid"] = min(65535, (_total // 4 + _blk - 1) // _blk)
                    _bn_tail = list(standing_ex.tail_of(_sg)) if _sg else []
                    _bn_out = tuple(standing_ex.group_out(_sg)[0]) if _sg else _bn_info["out"]
                    _bn_end = abs_idx + (int(_sg.get("count", 1)) if _sg else 1)
                    # Fuse trailing residual add_ (+ optional relu_) directly into nhwc_bn_apply when unfused.
                    if (nhwc_gemm_conv or nhwc_a100) and not _bn_tail and _bn_end < len(standing_ex.infos):
                        _n_next = standing_ex.infos[_bn_end]
                        if (_n_next.get("family") == "elementwise" and _n_next.get("op") == "addf"
                                and _n_next.get("operands") == 2 and not _n_next.get("broadcast")):
                            _ea, _eb = standing_ex.operands(_bn_end)
                            if _ea == _bn_out or _eb == _bn_out:
                                _eout = tuple(_n_next["out"])
                                if _eout == _bn_out or reader_count[_bn_out[0]] == 1:
                                    _epos = 0 if _ea == _bn_out else 1
                                    _eother = _eb if _epos == 0 else _ea
                                    _bn_tail.append(("addf", _eother, _epos))
                                    _bn_out = _eout
                                    standing_groups.pop(_bn_end, None)
                                    _bn_end += 1
                                    if _bn_end < len(standing_ex.infos):
                                        _n_relu = standing_ex.infos[_bn_end]
                                        if (_n_relu.get("family") == "elementwise" and _n_relu.get("op") == "relu"
                                                and _n_relu.get("operands") == 1 and tuple(_n_relu["x"]) == _bn_out):
                                            _rout = tuple(_n_relu["out"])
                                            if _rout == _bn_out or reader_count[_bn_out[0]] == 1:
                                                _bn_tail.append("relu")
                                                _bn_out = _rout
                                                standing_groups.pop(_bn_end, None)
                                                _bn_end += 1
                    # Ensure any binary tail operand (e.g. residual add_) is also in NHWC
                    _new_tail = []
                    for _top in _bn_tail:
                        if isinstance(_top, (list, tuple)) and len(_top) == 3 and _top[0] == "addf":
                            _obuf = tuple(_top[1])
                            if _obuf[0] not in nhwc_tracker.nhwc_storages:
                                _osh = _bn_src_sh
                                _obuf = nhwc_tracker.ensure_nhwc(_obuf, _osh, nhwc_pre_ks, nhwc_pre_ws)
                            _new_tail.append((_top[0], _obuf, _top[2]))
                        else:
                            _new_tail.append(_top)
                    ks, ws = _fbn.kernels(_bn_info, _bn_plan, _new_tail, _bn_out)
                    ks = nhwc_pre_ks + ks
                    ws = {**nhwc_pre_ws, **ws}
                    if _bn_end > abs_idx + 1:
                        skip_until = _bn_end
                    nhwc_tracker.mark_nhwc(_bn_out[0], _bn_src_sh, rounded=_next_is_guarded_conv)
                    op_name = "nhwc_bn_apply"
                    nhwc_handled = True
            elif (_nfam == "pool" and _ninf.get("op") == "max" and not _ninf.get("indices")
                    and tuple(_ninf.get("dilation", (1, 1))) == (1, 1)
                    and (_ninf["x"][0] in nhwc_tracker.nhwc_storages
                         or (_ninf["x"][1] == 0 and _ninf["x"][0] in nhwc_tracker.nhwc_copy))
                    and _ninf["out"][0] not in model_outputs):
                standing_groups.pop(abs_idx, None)
                _px = _ninf["x"] if _ninf["x"][0] in nhwc_tracker.nhwc_storages else (nhwc_tracker.nhwc_copy[_ninf["x"][0]], 0)
                ks = [_l3_nhwc.nhwc_max_pool_kernel(_ninf, _px, _ninf["out"], narrow=nhwc_a100)]
                ws = {}
                nhwc_tracker.mark_nhwc(_ninf["out"][0], (int(_ninf["n"]), int(_ninf["c"]), int(_ninf["oh"]), int(_ninf["ow"])))
                op_name = "nhwc_max_pool"
                nhwc_handled = True
            elif (_nfam == "cat" and _ninf["out"][0] not in model_outputs
                    and _ninf["inputs"][-1][0] in nhwc_tracker.nhwc_storages
                    and _ninf["out"][0] in nhwc_tracker.storage_shapes):
                standing_groups.pop(abs_idx, None)
                _out_sh = nhwc_tracker.storage_shapes[_ninf["out"][0]]
                _nhwc_ins = []
                for _inp, _cw in zip(_ninf["inputs"], _ninf["widths"]):
                    _ish = (_out_sh[0], int(_cw), _out_sh[2], _out_sh[3])
                    _nhwc_ins.append(nhwc_tracker.ensure_nhwc(_inp, _ish, nhwc_pre_ks, nhwc_pre_ws))
                ks = nhwc_pre_ks + _l3_nhwc.nhwc_cat_kernels(_ninf, _nhwc_ins, _ninf["out"], narrow=nhwc_a100)
                ws = dict(nhwc_pre_ws)
                nhwc_tracker.mark_nhwc(_ninf["out"][0], _out_sh)
                op_name = "nhwc_cat"
                nhwc_handled = True
        if stream_1x1 and abs_idx == 0:
            standing_groups.pop(abs_idx, None)
        if premised_intermediates and hopper_direct_tn and abs_idx in standing_groups and standing_ex is not None:
            _st_inf = standing_ex.infos[abs_idx]
            if _direct_tn_admits(_st_inf, direct_inputs) or _b3_direct_tn_tile(_st_inf, direct_inputs, unpremised_storages) is not None:
                standing_groups.pop(abs_idx)  # the direct route is faster than the archived plan
        if not nhwc_handled and abs_idx in standing_groups and standing_ex is not None:
            import fusion_f1 as _ff1  # type: ignore

            _sg = standing_groups[abs_idx]
            _sg_kind = (_sg.get("plan") or {}).get("kind", "")
            _sg_ok = False
            _allow_bmm_rne = (
                _sg_kind in ("bmm_rne", "bmm_tn_rne")
                and target_profile == "h100@v0" and tf32 and prefer_wgmma and premised_intermediates
            )
            if _sg_kind not in ("persistent_rnn", "conv_1x1_rne", "conv_nhwc_row_run") and (
                _sg_kind != "bmm_rne" or _allow_bmm_rne
            ):
                _prev_f1 = _ff1.ENABLED
                _ff1.ENABLED = False
                try:
                    # Skip archived ordered_fp32_tiles on pitched-A stages (e.g. L3 #32 s129_addmm)
                    # and archived gemm_splitk with K > 16384 (e.g. L3 #33 s2, which fails emit-native)
                    _inf0 = standing_ex.infos[abs_idx] if abs_idx < len(standing_ex.infos) else {}
                    if _allow_bmm_rne and _inf0.get("family") == "bmm":
                        import family_bmm as _fbmm  # type: ignore
                        import wgmma_rne as _wrne  # type: ignore
                        if _sg_kind == "bmm_tn_rne":
                            # Per-batch subviews use guard-free tf32_mma_gemm with Hopper grid=132.
                            ks, ws = _fbmm.tn_single_kernels(
                                _inf0, {"kind": _fbmm.TN_SINGLE, "rows": 128, "slices": 1, "grid": 132}, _inf0["out"]
                            )
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = "archived_bmm_tn_rne"
                            _sg_ok = True
                        elif _sg_kind == "bmm_rne" and _inf0.get("per_batch") and not _inf0.get("b_transposed"):
                            # Use Hopper-sized grid (264 instead of A100's 108) for per-batch bmm_single!
                            _g_hop = 264 if target_profile == "h100@v0" else 108
                            ks, ws = _fbmm.kernels(_inf0, {"kind": "bmm_single", "grid": _g_hop}, [], _inf0["out"])
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = "archived_bmm_rne"
                            _sg_ok = True
                    elif (hopper_gemv_classifier and target_profile in ("h100@v0", "a100@v0")
                            and _inf0.get("family") == "gemm"
                            and _sg_kind in ("gemm_tiles", "gemm_padded", "gemm_folds")
                            and _inf0.get("b_transposed")
                            and 1 <= int(_inf0.get("m", 0)) <= 16
                            and int(_inf0.get("k", 0)) >= 32 and int(_inf0.get("k", 0)) % 32 == 0
                            and int(_inf0.get("n", 0)) * int(_inf0.get("k", 0)) * 4 <= (16 << 20)):
                        _lanes = 4 if int(_inf0["k"]) % 128 == 0 else (2 if int(_inf0["k"]) % 64 == 0 else 1)
                        _sg_eff = {**_sg, "plan": {"kind": "gemm_warp", "lanes": _lanes, "warps": 4, "classifier": True}}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        _sg_kind = "gemm_warp"
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_gemm_warp"
                        _sg_ok = True
                    elif (use_tf32_mma_bmm and tf32
                          and _inf0.get("family") == "gemm"
                          and _sg_kind in ("gemm_splitk_t", "gemm_tiles", "gemm_padded", "gemm_folds")
                          and _inf0.get("b_transposed")
                          and not _inf0.get("a_pitch")
                          and 1 <= int(_inf0.get("m", 0)) < 16
                          and int(_inf0.get("n", 0)) >= 1024
                          and int(_inf0.get("k", 0)) >= 2048
                          and int(_inf0.get("n", 0)) * int(_inf0.get("k", 0)) * 4 > (16 << 20)):
                        from bench.export import l3_nhwc as _l3_nhwc
                        _p16_tail = list(standing_ex.tail_of(_sg))
                        _p16_out = tuple(standing_ex.group_out(_sg)[0])
                        _p16_prem = (
                            premised_intermediates
                            and problem not in (48, 49)
                            and _inf0["a"][0] not in unpremised_storages
                            and _inf0["b"][0] not in unpremised_storages
                        )
                        ks, ws = _l3_nhwc.padded_m16_bmm_kernels(_inf0, _p16_out, _p16_tail, premised=_p16_prem)
                        _sg_kind = "gemm_pad16_bmm"
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_gemm_pad16_bmm"
                        _sg_ok = True
                    elif (use_tf32_mma_bmm and tf32
                          and _inf0.get("family") == "conv"
                          and _sg_kind == "conv_winograd_gemm"):
                        _wgg_prem = (
                            premised_intermediates
                            and _inf0["a"][0] not in unpremised_storages
                            and _inf0["b"][0] not in unpremised_storages
                        )
                        _sg_eff = {**_sg, "plan": {**_sg["plan"], "tf32_bmm": "premised" if _wgg_prem else "guarded"}}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_conv_winograd_bmm"
                        _sg_ok = True
                    elif (use_tf32_mma_bmm and tf32
                          and _inf0.get("family") == "conv"
                          and _sg_kind == "conv_folds"
                          and int(_inf0.get("groups", 1)) > 1
                          and tuple(_inf0.get("kernel", ())) == (1, 1)
                          and tuple(_inf0.get("stride", ())) == (1, 1)
                          and tuple(_inf0.get("padding", ())) == (0, 0)):
                        from family_conv import Geometry as _ConvGeom
                        from bench.export import l3_nhwc as _l3_nhwc
                        _gcg = _ConvGeom.of(_inf0)
                        _icg, _ocg = _gcg.ic // _gcg.groups, _gcg.oc // _gcg.groups
                        if _icg >= 16 and _ocg >= 16 and _gcg.batch * _gcg.out_plane >= 16:
                            _gtail = list(standing_ex.tail_of(_sg))
                            _gout = tuple(standing_ex.group_out(_sg)[0])
                            _gprem = (
                                premised_intermediates
                                and _inf0["a"][0] not in unpremised_storages
                                and _inf0["b"][0] not in unpremised_storages
                            )
                            ks, ws = _l3_nhwc.grouped_1x1_bmm_kernels(_gcg, _inf0, _gout, _gtail, premised=_gprem)
                            _sg_kind = "conv_grouped_1x1_bmm"
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = "archived_conv_g1x1_bmm"
                            _sg_ok = True
                        else:
                            ks, ws = standing_ex.group_lowering(_sg)
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = f"archived_{_sg_kind}"
                            _sg_ok = True
                    elif (use_tf32_mma_bmm and tf32
                          and ((_inf0.get("family") == "bmm" and _sg_kind in ("bmm_split", "bmm_tiles", "bmm_folds", "bmm_lanes"))
                               or (_inf0.get("family") == "gemm" and _sg_kind in ("gemm_tiles", "gemm_padded", "gemm_folds")))):
                        import family_bmm as _fbmm  # type: ignore
                        _bmm_prem = (
                            premised_intermediates
                            and problem not in (48, 49)
                            and not _inf0.get("pack")
                            and _inf0["a"][0] not in unpremised_storages
                            and _inf0["b"][0] not in unpremised_storages
                        )
                        if _fbmm.tf32_mma_bmm_admits(_inf0, premised=_bmm_prem):
                            _bmm_var = "premised" if _bmm_prem else "guarded"
                            if _inf0.get("family") == "bmm":
                                _sg_eff = {**_sg, "plan": {"kind": "bmm_tf32_sub", "variant": _bmm_var, "schedule": "auto"}}
                                ks, ws = standing_ex.group_lowering(_sg_eff)
                            else:
                                ks, ws = [_fbmm.tf32_mma_bmm_kernel(_inf0, {"kind": "bmm_tf32_sub", "variant": _bmm_var, "schedule": "auto"}, _inf0["out"])], {}
                            _sg_kind = "bmm_tf32_sub"
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = "archived_bmm_tf32_sub"
                            _sg_ok = True
                        else:
                            ks, ws = standing_ex.group_lowering(_sg)
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = f"archived_{_sg_kind}" if _sg_kind else op_name
                            _sg_ok = True
                    elif (upgrade_fp32_bmm and tf32 and _inf0.get("family") == "bmm"
                          and (_sg_kind in ("bmm_tiles", "bmm_folds", "bmm_lanes")
                               or (prefer_wgmma and _sg_kind == "bmm_single" and _inf0.get("batch_rows")))
                          and int(_inf0.get("k", 0)) <= 10240
                          and (not _inf0.get("batch_rows") or int(_inf0["batch_rows"]) % 64 == 0)
                          and (prefer_wgmma or int(_inf0.get("n", 0)) >= 32)):
                        import family_bmm as _fbmm  # type: ignore
                        _grids = _fbmm.grids(_inf0)
                        _g0 = max(_grids) if _grids else 1600
                        _sg_eff = {**_sg, "plan": {"kind": "bmm_split", "grid": _g0}}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        _sg_kind = "bmm_split"
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_bmm_split"
                        _sg_ok = True
                    elif (single_pass_gemm and _sg_kind == "bmm_tn_single"
                          and (_sg.get("plan") or {}).get("schedule") == "small-64x64w2"):
                        _p = {k: v for k, v in (_sg.get("plan") or {}).items() if k != "schedule"}
                        _p["rows"] = 128
                        _p["slices"] = 1
                        _p["grid"] = 216
                        _sg_eff = {**_sg, "plan": _p}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_bmm_tn_single"
                        _sg_ok = True
                    elif (single_pass_gemm and _sg_kind == "gemm_splitk"
                          and (_sg.get("plan") or {}).get("schedule") == "small-64x64w2"
                          and int(_inf0.get("m", 0)) >= 128 and int(_inf0.get("n", 0)) >= 128
                          and int(_inf0.get("k", 0)) <= 16384):
                        _p = {k: v for k, v in (_sg.get("plan") or {}).items() if k != "schedule"}
                        _p["slices"] = 1
                        _p["body"] = "single"
                        _sg_eff = {**_sg, "plan": _p}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_gemm_splitk"
                        _sg_ok = True
                    elif (single_pass_gemm and _sg_kind == "gemm_splitk_t"
                          and not _inf0.get("a_pitch")
                          and 8 <= int(_inf0.get("m", 0)) <= 32
                          and int(_inf0.get("n", 0)) >= 64
                          and int(_inf0.get("k", 0)) <= 512):
                        _m0, _n0 = int(_inf0["m"]), int(_inf0["n"])
                        _tiles = [list(t) for t in plans.TILES if t[0] <= _m0 and t[1] <= _n0]
                        if _tiles:
                            _sg_eff = {**_sg, "plan": {"kind": "gemm_tiles", "tile": _tiles[0]}}
                            ks, ws = standing_ex.group_lowering(_sg_eff)
                            _sg_kind = "gemm_tiles"
                            skip_until = abs_idx + int(_sg.get("count", 1))
                            op_name = "archived_gemm_tiles"
                            _sg_ok = True
                    elif (splitk_low_cta and tf32 and _sg_kind == "gemm_splitk"
                          and int((_sg.get("plan") or {}).get("slices", 1)) == 1
                          and (_sg.get("plan") or {}).get("body", "single") == "single"
                          and int(_inf0.get("m", 0)) >= 128 and int(_inf0.get("n", 0)) >= 128
                          and int(_inf0.get("k", 0)) >= 1024
                          and ((int(_inf0["m"]) + 127) // 128) * ((int(_inf0["n"]) + 127) // 128) <= 64):
                        _tiles_cnt = ((int(_inf0["m"]) + 127) // 128) * ((int(_inf0["n"]) + 127) // 128)
                        _slices = 4 if (_tiles_cnt <= 32 and int(_inf0["k"]) >= 1536 and int(_inf0["k"]) % 64 == 0) else 2
                        _p = {k: v for k, v in (_sg.get("plan") or {}).items() if k not in ("grid", "schedule")}
                        _p["slices"] = _slices
                        _p["body"] = "single"
                        _sg_eff = {**_sg, "plan": _p}
                        ks, ws = standing_ex.group_lowering(_sg_eff)
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = "archived_gemm_splitk"
                        _sg_ok = True
                    elif not (_inf0.get("a_pitch") and _sg_kind == "gemm_tiles"):
                        _k_slices = max(1, int((_sg.get("plan") or {}).get("slices", 1)))
                        _k_per_slice = int(_inf0.get("k", 0)) // _k_slices
                        if _sg_kind == "gemm_splitk" and _k_per_slice > 16384 and target_profile == "h100@v0" and tf32:
                            _sg_eff = {**_sg, "plan": {"kind": "gemm_rne", "grid": 132, "block": 256}}
                            ks, ws = standing_ex.group_lowering(_sg_eff)
                        elif not (_sg_kind == "gemm_splitk" and _k_per_slice > 16384):
                            ks, ws = standing_ex.group_lowering(_sg)
                        else:
                            raise ValueError("skip gemm_splitk k_per_slice > 16384")
                        if abs_idx in rnn_pingpong_ws:
                            ws = {**rnn_pingpong_ws[abs_idx], **(ws or {})}
                        if abs_idx in rnn_interleave_after:
                            import family_rnnstep as _frnn  # type: ignore
                            _ev, _od, _hst, _nst, _sel = rnn_interleave_after[abs_idx]
                            ks = list(ks) + [_frnn.interleave_even_odd_kernel(_ev, _od, _hst, _nst, _sel)]
                        skip_until = abs_idx + int(_sg.get("count", 1))
                        op_name = f"archived_{_sg_kind}" if _sg_kind else op_name
                        _sg_ok = True
                except Exception:
                    _sg_ok = False
                finally:
                    _ff1.ENABLED = _prev_f1
            if not _sg_ok:
                standing_groups.pop(abs_idx, None)
        if nhwc_handled or (abs_idx in standing_groups and standing_ex is not None):
            pass
        elif abs_idx in persistent_layers:
            facts = persistent_layers[abs_idx]
            info = fp_mod.info_of(persistent_ex, facts)
            if hopper_rnn_plans:
                plan = hopper_rnn_plans[facts["layer"]]
            else:
                plan = fp_mod.plan_of(fp_mod.start_parameters(problem, target_profile),
                                      plans.baseline(info["projection"]))
            state_sizes = {
                storage: int(record["storages"][storage]["elements"])
                for direction in facts["directions"]
                for storage, _ in direction["initial"].values()
            }
            ks, ws = fp_mod.kernels(info, plan, (), None, state_storage_sizes=state_sizes)
            skip_until = abs_idx + int(facts["count"])
            op_name = f"persistent_{facts['kind']}"
        elif stream_1x1 and abs_idx == 0:
            import family_conv
            import wgmma_rne

            geometry, x, weight, bias, out = family_conv.geometry(node, values)
            if bias is not None or not family_conv.stream_1x1_ok(geometry, {}):
                raise ValueError("Model 21 expand requires bias-free contiguous 1x1 convolution")
            weight_workspace = "stream_weight_workspace"
            words = wgmma_rne.stream_words(geometry.oc, geometry.ic)
            kernel = wgmma_rne.gemm_kernel(
                geometry.batch * geometry.oc, geometry.out_plane, geometry.ic, "nn",
                (weight["storage"], weight["storage_offset"]),
                (x["storage"], x["storage_offset"]),
                (out["storage"], out["storage_offset"]),
                {"grid": 132, "k_unroll": 4, "raster": "column-first", "stream": True},
                batch_rows=geometry.oc, family="conv_1x1_rne", scratch=weight_workspace,
            )
            kernel.arguments = kernel.arguments[:-1]
            ks, ws = [kernel], {weight_workspace: words}
        else:
            try:
                k0 = lower.lower(node, values, log={}, part=part)
                info = engine.graph_stage_info(plans.stage_info(k0), graph)
                if info["family"] == "conv":
                    info["target_profile"] = target_profile
                elif info["family"] == "rnn_step":
                    info["separate_h_prev"] = True
                tail, out = [], info["out"]
                if hopper_small_tn is not None and small_tn.admits(info, hopper_small_tn, small_tn_inputs):
                    plan = {"kind": "small_tn_rne", "tile": list(hopper_small_tn)}
                    ks, ws = plans.kernels(info, plan, tail, out)
                elif direct_tn and _direct_tn_admits(info, direct_inputs):
                    import wgmma_rne

                    # Fuse a sole, private, contiguous producer-consumer edge. A sliced
                    # export keeps its original output whenever the consumer is outside.
                    if (rel_idx + 1 < len(active_entries) and reader_count[out[0]] == 1
                            and out[0] not in model_outputs | model_state_after | labeled_buffer_state | labeled_inputs | prefix_writes):
                        next_node = nodes[active_entries[rel_idx + 1]["node"]]
                        admissible = ("relu", "tanh", "gelu")
                        activation = next_node["op"].removeprefix("aten.").removesuffix(".default")
                        if activation in admissible:
                            next_info = plans.stage_info(lower.lower(next_node, values, log={}, part=active_parts[rel_idx + 1]))
                            if next_info["x"] == out and next_info["n"] == info["out_elements"]:
                                tail, out = [activation], next_info["out"]
                                skip_until = abs_idx + 2
                    _m, _n, _k = int(info["m"]), int(info["n"]), int(info["k"])
                    _tiles128 = ((_m + 127) // 128) * ((_n + 127) // 128)
                    _use_6s = False
                    _use_cf4 = (not _use_6s and _m >= 256 and _m % 128 == 0 and _n % 128 == 0 and _n <= 16384 and _tiles128 >= 128
                                and 3072 <= _k <= 16384 and tail in ([], ["relu"]))
                    if (_use_6s or _use_cf4) and tail in ([], ["relu"]):
                        from bench.export import l3_nhwc as _l3_nhwc
                        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape as _LayoutShape
                        _has_ep = bool(info.get("bias") is not None or tail)
                        _gemm_out = (f"ws:direct-rne-out:{_m * _n}", 0) if _has_ep else out
                        _lsh = _LayoutShape(_m, _n, _k, "direct_rne_gemm", b_transposed=True)
                        _sizes = _lsh.sizes
                        kernel = lower.Kernel(
                            family="gemm",
                            source=_lsh.source(),
                            contract=wgmma_rne.premised_contract(_lsh.contract()),
                            policy="exact",
                            witness=lower.witness([(_sizes[0], False), (_sizes[1], False), (_sizes[2], True)], [_m, _n, _k]),
                            steps=[("contraction.ordered_fp32_tiles", [], [128, 128, 16, 32, 64, 4, 2], [])],
                            arguments=[("buffer", *info["a"]), ("buffer", *info["b"]), ("buffer", *_gemm_out),
                                       ("integer", _m), ("integer", _n), ("integer", _k)],
                            notes={"m": _m, "n": _n, "k": _k, "b_transposed": True},
                        )
                        if _use_6s:
                            kernel.notes["direct_tn"] = {"variant": "direct_rne", "grid": 128, "operand_stages": 6, "operand_path": "async"}
                        else:
                            kernel.notes["direct_tn"] = {"variant": "direct_rne", "grid": 128, "k_unroll": 4, "raster": "column-first"}
                        ks, ws = [kernel], {}
                        if _has_ep:
                            ws[_gemm_out[0]] = _m * _n
                            ks.append(_l3_nhwc.nhwc_bias_tail_kernel(_gemm_out, info.get("bias"), out, _m, _n, tail=tail))
                    else:
                        ks, ws = plans.kernels(info, plans.baseline(info), tail, out)
                        kernel = ks[0]
                        kernel.contract = wgmma_rne.premised_contract(kernel.contract)
                        direct_params = {"variant": "direct_rne_epilogue", "grid": 128}
                        _tiles128 = ((_m + 127) // 128) * ((_n + 127) // 128)
                        if (_m <= 512 or _tiles128 <= 64 or (_m % 256 != 0 and _n % 256 != 0)) and _k <= 16384:
                            direct_params["tile_rows"] = 64
                        if _k > 16384:
                            direct_params["split_k"] = 4
                            split_workspace = "split_partials"
                            ws[split_workspace] = 4 * _m * _n
                        kernel.notes["direct_tn"] = direct_params
                elif direct_tn and _b3_direct_tn_tile(info, direct_inputs, unpremised_storages) is not None:
                    import wgmma_rne
                    from bench.export import l3_nhwc as _l3_nhwc
                    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape as _LayoutShape

                    _bm, _bn = _b3_direct_tn_tile(info, direct_inputs, unpremised_storages)  # type: ignore[misc]
                    _m, _n, _k = int(info["m"]), int(info["n"]), int(info["k"])
                    _brows = int(info.get("batch_rows") or 0) if info["family"] == "bmm" else 0
                    if (info["family"] == "gemm" and rel_idx + 1 < len(active_entries)
                            and reader_count[out[0]] == 1
                            and out[0] not in model_outputs | model_state_after | labeled_buffer_state | labeled_inputs | prefix_writes):
                        next_node = nodes[active_entries[rel_idx + 1]["node"]]
                        activation = next_node["op"].removeprefix("aten.").removesuffix(".default")
                        if activation == "relu":
                            next_info = plans.stage_info(lower.lower(next_node, values, log={}, part=active_parts[rel_idx + 1]))
                            if next_info["x"] == out and next_info["n"] == info["out_elements"]:
                                tail, out = [activation], next_info["out"]
                                skip_until = abs_idx + 2
                    _pre_ks: list[Any] = []
                    ws = {}
                    _b_arg = info["b"]
                    if info["family"] == "bmm" and not info.get("b_transposed"):
                        import family_bmm as _fbmm  # type: ignore
                        _batches = (_m // _brows) if _brows else 1
                        _bt_words = _batches * _n * _k
                        _bt_ws = f"ws:bmm-bt:{_bt_words}"
                        _trans_k = _fbmm.clone_kernel(
                            info["b"],
                            {"shape": [_batches, _n, _k], "stride": [_k * _n, 1, _n]},
                            (_bt_ws, 0),
                            [_batches, _n, _k],
                        )
                        _trans_k.family = "elementwise"
                        _trans_k.contract = copy.deepcopy(_trans_k.contract)
                        _trans_k.contract["buffers"][1]["alignment"] = 16
                        _pre_ks.append(_trans_k)
                        ws[_bt_ws] = _bt_words
                        _b_arg = (_bt_ws, 0)
                    _has_ep = bool(info["family"] == "gemm" and (info.get("bias") is not None or tail))
                    _gemm_out = (f"ws:direct-rne-out:{_m * _n}", 0) if _has_ep else out
                    _lsh = _LayoutShape(_m, _n, _k, "bmm" if info["family"] == "bmm" else "direct_rne_gemm",
                                        b_transposed=True, batch_rows=_brows)
                    _sizes = _lsh.sizes
                    _tile_step = [128, 128, 16, 32, 64, 4, 2] if (_bm, _bn) == (128, 128) else [64, 64, 16, 32, 32, 4, 2]
                    kernel = lower.Kernel(
                        family=info["family"],
                        source=_lsh.source(),
                        contract=wgmma_rne.premised_contract(_lsh.contract()),
                        policy="exact",
                        witness=lower.witness([(_sizes[0], False), (_sizes[1], False), (_sizes[2], True)], [_m, _n, _k]),
                        steps=[("contraction.ordered_fp32_tiles", [], _tile_step, [])],
                        arguments=[("buffer", *info["a"]), ("buffer", *_b_arg), ("buffer", *_gemm_out),
                                   ("integer", _m), ("integer", _n), ("integer", _k)],
                        notes={"m": _m, "n": _n, "k": _k, "batch_rows": _brows, "b_transposed": True},
                    )
                    if (_bm, _bn) == (128, 128):
                        kernel.notes["direct_tn"] = {"variant": "direct_rne", "grid": 128}
                    else:
                        kernel.notes["direct_tn"] = {"variant": "direct_rne", "tile_rows": _bm, "tile_columns": _bn, "grid": 132}
                    ks = _pre_ks + [kernel]
                    if _has_ep:
                        ws[_gemm_out[0]] = _m * _n
                        ks.append(_l3_nhwc.nhwc_bias_tail_kernel(_gemm_out, info.get("bias"), out, _m, _n, tail=tail))
                elif a100_alexnet_direct_stem and abs_idx == 0:
                    from family_conv import alexnet_direct_stem_kernels

                    relu = nodes[active_entries[1]["node"]] if len(active_entries) >= 2 else {}
                    if (info["family"] != "conv" or node.get("module") != "conv1"
                            or relu.get("op") != "aten.relu_.default" or relu.get("module") != "relu1"):
                        raise ValueError("Model 5 direct stem requires conv1 followed by its in-place ReLU")
                    relu_info = plans.stage_info(lower.lower(relu, values, log={}, part=active_parts[1]))
                    if (relu_info["x"], relu_info["out"], relu_info["n"]) != (out, out, info["out_elements"]):
                        raise ValueError("Model 5 direct stem ReLU has unexpected operands")
                    ks, ws = alexnet_direct_stem_kernels(info, out)
                    alexnet_stem_selected = True
                    skip_until = abs_idx + 2
                elif (gathered_softmax and problem in (43, 44) and info["family"] == "softmax"
                        and info.get("role") == "stats"):
                    if rel_idx + 1 >= len(active_entries) or active_entries[rel_idx + 1]["node"] != entry["node"]:
                        raise ValueError("The joined softmax requires both parts of the same graph node")
                    ks, ws = _masked_softmax_schedule(
                        info, raw_items[-3:], target_profile, problem,
                        flush_subnormal=bool(tf32 and premised_intermediates and use_tf32_mma_bmm),
                    )
                    skip_until = abs_idx + 2
                else:
                    relu_kernel = None
                    if archived_groups and (hopper_bn_schedule is None or abs_idx in archived_groups):
                        group = archived_groups[abs_idx]
                        if hopper_bn_schedule is not None and (info["family"] != "bn" or info["role"] != "stats"):
                            raise ValueError("The archived #13 schedule requires a batch normalization statistics stage")
                        plan = group["plan"]
                        if a100_vgg_schedule == "periodic" and abs_idx in (21, 23, 25):
                            from family_conv import PERIODIC_PASS

                            plan = {**plan, "pass": PERIODIC_PASS}
                        if group["count"] == 2:
                            relu_index = rel_idx + 1
                            relu = nodes[active_entries[relu_index]["node"]]
                            relu_op = "aten.relu_.default" if a100_vgg_schedule else "aten.relu.default"
                            if relu["op"] != relu_op or lower.node_storages(relu, values)[0] != {out[0]}:
                                raise ValueError(f"The archived A100 group at stage {abs_idx} requires a ReLU of its output")
                            relu_kernel = lower.lower(relu, values, log={}, part=active_parts[relu_index])
                            tail, out = ["relu"], plans.stage_info(relu_kernel)["out"]
                            skip_until = abs_idx + 2
                    elif vector_bn_relu and abs_idx == bn_relu_group["first"]:
                        plan = bn_relu_group["plan"]
                    elif (folded_1x1 or stream_1x1) and abs_idx in (0, 9):
                        # The historical folded 1x1 plans bind the complete NCHW allocations.
                        # The streaming expansion has already been selected above.
                        plan = {"kind": "conv_1x1_tf32", "fold": True, "block": 256,
                                "grid": 23520 if abs_idx == 0 else 1960}
                    elif a100_effnet_ordered_lanes and out == ("s208", 0):
                        if (info["family"] != "conv" or info["a"] != ("s207", 0) or info["b"] != ("s54", 0)
                                or (info["batch"], info["ic"], info["oc"]) != (2, 432, 1728)
                                or effnet_expansion_selected):
                            raise ValueError("Model 24 squeeze-and-excitation expansion has unexpected operands")
                        plan = {"kind": "conv_gemv_ordered_lanes", "unroll": 24, "mapping": [1, 216, 2, 8]}
                    else:
                        plan = _select_l3_plan(info, plans, tf32=tf32, prefer_wgmma=prefer_wgmma)
                        if (use_tf32_mma_bmm and tf32
                                and ((info["family"] == "bmm" and plan.get("kind") in ("bmm_split", "bmm_tiles", "bmm_folds", "bmm_lanes"))
                                     or (info["family"] == "gemm" and plan.get("kind") in ("gemm_tiles", "gemm_padded", "gemm_folds")))):
                            import family_bmm as _fbmm  # type: ignore
                            _bmm_prem = (
                                premised_intermediates
                                and problem not in (48, 49)
                                and not info.get("pack")
                                and info["a"][0] not in unpremised_storages
                                and info["b"][0] not in unpremised_storages
                            )
                            if _fbmm.tf32_mma_bmm_admits(info, premised=_bmm_prem):
                                _bmm_var = "premised" if _bmm_prem else "guarded"
                                plan = {"kind": "bmm_tf32_sub", "variant": _bmm_var, "schedule": "auto"}
                        if hopper_depthwise_nhwc and info["family"] == "conv":
                            from family_conv import Geometry
                            from depthwise_nhwc import admissible
                            if admissible(Geometry.of(info)):
                                plan = {"kind": "conv_depthwise_nhwc", "block": 128}
                        if hopper_conv_group is not None and abs_idx == hopper_conv_group["first"]:
                            from family_conv import Geometry

                            geometry = Geometry(128, 32, 64, (256, 256), (1, 1), (1, 1), (0, 0), (1, 1), 1, False)
                            if info["family"] != "conv" or Geometry.of(info) != geometry:
                                raise ValueError("The archived #13 TF32 convolution has unexpected geometry")
                            plan = {**plan, "grid": hopper_conv_group["plan"]["grid"]}
                            if plan != hopper_conv_group["plan"]:
                                raise ValueError("The archived #13 TF32 convolution must differ only in its grid")
                    if (use_tf32_mma_bmm and tf32
                            and info["family"] == "gemm"
                            and info.get("b_transposed")
                            and not info.get("a_pitch")
                            and 1 <= int(info.get("m", 0)) < 16
                            and int(info.get("n", 0)) >= 1024
                            and int(info.get("k", 0)) >= 2048
                            and int(info.get("n", 0)) * int(info.get("k", 0)) * 4 > (16 << 20)):
                        from bench.export import l3_nhwc as _l3_nhwc
                        _p16_prem = (
                            premised_intermediates
                            and problem not in (48, 49)
                            and info["a"][0] not in unpremised_storages
                            and info["b"][0] not in unpremised_storages
                        )
                        ks, ws = _l3_nhwc.padded_m16_bmm_kernels(info, out, tail, premised=_p16_prem)
                    elif a100_vgg_schedule and relu_kernel is not None and plan["kind"] == "conv_tf32":
                        ks, ws = plans.kernels(info, plan, [], out)
                        epilogue = ks[-1]
                        if epilogue.family != "conv_epilogue":
                            raise ValueError(f"The archived VGG19 group at stage {abs_idx} requires a bias epilogue")
                        epilogue.notes["inplace_relu"] = {
                            "producer": epilogue.source,
                            "consumer": relu_kernel.source,
                            "consumer_index": len(ks),
                            "loop": epilogue.steps[0][1][0] + relu_kernel.steps[0][1][0],
                        }
                        ks.append(relu_kernel)
                    elif plan.get("kind") == "bmm_tf32_sub" and info["family"] == "gemm":
                        import family_bmm as _fbmm  # type: ignore
                        ks, ws = [_fbmm.tf32_mma_bmm_kernel(info, plan, out)], {}
                    else:
                        ks, ws = plans.kernels(info, plan, tail, out)
            except lower.Unsupported as err:
                if a100_vgg_schedule or hopper_bn_schedule is not None or not allow_partition:
                    raise
                n_reads, n_writes = lower.node_storages(node, values)
                if direct_tn:
                    direct_inputs.difference_update(n_writes)
                small_tn_inputs.difference_update(n_writes)
                raw_items.append(
                    {
                        "kind": "boundary",
                        "boundary": ExternalOpBoundary(
                            node_index=node["index"],
                            op=op_name,
                            reason=err.reason,
                            read_storages=tuple(sorted(n_reads)),
                            write_storages=tuple(sorted(n_writes)),
                        ),
                        "reads": set(n_reads),
                        "writes": set(n_writes),
                    }
                )
                continue

        # Flat same-shape elementwise stages (e.g. residual add_ + relu_) are layout-invariant:
        # keep them in NHWC when any readable input is already in NHWC.
        if (nhwc_tracker is not None and not nhwc_handled and len(ks) == 1
                and standing_ex is not None and abs_idx < len(standing_ex.infos)
                and standing_ex.infos[abs_idx].get("family") == "elementwise"
                and not standing_ex.infos[abs_idx].get("broadcast")):
            _ek = ks[0]
            _ebuf_ct = {int(b["argument"]): b for b in _ek.contract.get("buffers", [])}
            _nhwc_sh = None
            _all_same_size = True
            _writes_model_out = False
            for _pos, _arg in enumerate(_ek.arguments):
                if _arg[0] == "buffer":
                    _bc = _ebuf_ct.get(_pos, {})
                    _st_name = _arg[1]
                    if _bc.get("writable") and _st_name in model_outputs:
                        _writes_model_out = True
                    if _bc.get("readable") and _st_name in nhwc_tracker.nhwc_storages and _nhwc_sh is None:
                        _nhwc_sh = nhwc_tracker.nhwc_storages[_st_name]
            if _nhwc_sh is not None and not _writes_model_out:
                _expected_elems = int(_nhwc_sh[0] * _nhwc_sh[1] * _nhwc_sh[2] * _nhwc_sh[3])
                for _pos, _arg in enumerate(_ek.arguments):
                    if _arg[0] == "buffer":
                        _st_name = _arg[1]
                        _sh = nhwc_tracker.nhwc_storages.get(_st_name) or nhwc_tracker.storage_shapes.get(_st_name)
                        if _sh is None or int(_sh[0] * _sh[1] * _sh[2] * _sh[3]) != _expected_elems or _arg[2] != 0:
                            _all_same_size = False
                            break
                if _all_same_size:
                    _pre_nhwc_ks: list[Any] = []
                    _pre_nhwc_ws: dict[str, int] = {}
                    _ew_new_args = []
                    _ew_needs_copy = False
                    _ew_written: set[str] = set()
                    for _pos, _arg in enumerate(_ek.arguments):
                        if _arg[0] == "buffer":
                            _bc = _ebuf_ct.get(_pos, {})
                            _st_name = _arg[1]
                            if _bc.get("readable") and _st_name not in nhwc_tracker.nhwc_storages:
                                if _bc.get("writable"):
                                    from bench.export import l3_nhwc as _l3_nhwc
                                    _tmp = nhwc_tracker.ensure_nhwc((_st_name, 0), _nhwc_sh, _pre_nhwc_ks, _pre_nhwc_ws)
                                    _pre_nhwc_ks.append(_l3_nhwc.copy_flat_kernel(_tmp, (_st_name, 0), _expected_elems))
                                    _ew_new_args.append(_arg)
                                else:
                                    _nhwc_arg = nhwc_tracker.ensure_nhwc((_st_name, 0), _nhwc_sh, _pre_nhwc_ks, _pre_nhwc_ws)
                                    _ew_new_args.append(("buffer", _nhwc_arg[0], _nhwc_arg[1]))
                                    _ew_needs_copy = True
                            else:
                                _ew_new_args.append(_arg)
                            if _bc.get("writable"):
                                _ew_written.add(_st_name)
                        else:
                            _ew_new_args.append(_arg)
                    if _ew_needs_copy:
                        _ek = copy.deepcopy(_ek)
                        _ek.arguments = _ew_new_args
                    ks = _pre_nhwc_ks + [_ek]
                    ws = {**_pre_nhwc_ws, **(ws or {})}
                    for _wst in _ew_written:
                        nhwc_tracker.mark_nhwc(_wst, _nhwc_sh)
                    nhwc_handled = True

        # If this stage ran in NCHW while nhwc_tracker is active, materialize NCHW copies for
        # any NHWC storage it reads, and mark its written storages as NCHW.
        if nhwc_tracker is not None and not nhwc_handled:
            from bench.export import l3_nhwc as _l3_nhwc
            _pre_nchw_ks: list[Any] = []
            _pre_nchw_ws: dict[str, int] = {}
            _written_sts: set[str] = set()
            _inplace_converted: set[str] = set()
            _new_ks = []
            for _k in ks:
                _buf_ct = {int(b["argument"]): b for b in _k.contract.get("buffers", [])}
                _needs_copy = False
                _new_args = []
                for _pos, _arg in enumerate(_k.arguments):
                    if _arg[0] == "buffer":
                        _bc = _buf_ct.get(_pos, {})
                        _st_name = _arg[1]
                        if _bc.get("readable") and _st_name in nhwc_tracker.nhwc_storages:
                            if _bc.get("writable"):
                                # In-place read+write on an NHWC buffer by an NCHW stage:
                                # transpose into a scratch NCHW buffer and copy back into `_st_name`
                                # so the stage reads & writes `_st_name` in-place in NCHW.
                                if _st_name not in _inplace_converted:
                                    _nchw_tmp = nhwc_tracker.ensure_nchw((_st_name, 0), _pre_nchw_ks, _pre_nchw_ws)
                                    _sh = nhwc_tracker.nhwc_storages[_st_name]
                                    _pre_nchw_ks.append(
                                        _l3_nhwc.copy_flat_kernel(_nchw_tmp, (_st_name, 0), int(_sh[0] * _sh[1] * _sh[2] * _sh[3]))
                                    )
                                    _inplace_converted.add(_st_name)
                                _new_args.append(_arg)
                            else:
                                _nchw_arg = nhwc_tracker.ensure_nchw((_st_name, _arg[2]), _pre_nchw_ks, _pre_nchw_ws)
                                _new_args.append(("buffer", _nchw_arg[0], _nchw_arg[1]))
                                _needs_copy = True
                        else:
                            _new_args.append(_arg)
                        if _bc.get("writable"):
                            _written_sts.add(_st_name)
                    else:
                        _new_args.append(_arg)
                if _needs_copy:
                    _k = copy.deepcopy(_k)
                    _k.arguments = _new_args
                _new_ks.append(_k)
            if _pre_nchw_ks:
                ks = _pre_nchw_ks + _new_ks
                ws = {**_pre_nchw_ws, **(ws or {})}
            else:
                ks = _new_ks
            for _wst in _written_sts:
                nhwc_tracker.mark_nchw(_wst)

        # Rewrite workspaces to stage-fresh names if fresh_workspaces=True
        ws_map: dict[str, str] = {}
        stage_ws: dict[str, int] = {}
        for ws_name, elems in (ws or {}).items():
            if ws_name.startswith(("ws:nhwc:", "ws:nchw:", "ws:bn_fused:", "ws:rnn-even:", "ws:rnn-odd:")):
                target_ws = ws_name
            else:
                target_ws = f"{ws_name}__s{abs_idx}" if fresh_workspaces else ws_name
            ws_map[ws_name] = target_ws
            stage_ws[target_ws] = int(elems)

        stage_kernels: list[dict[str, Any]] = []
        st_reads: set[str] = set()
        st_writes: set[str] = set()
        short_op = op_name.replace("aten.", "").replace(".default", "").replace(".", "_")

        for k_idx, k in enumerate(ks):
            if (premised_intermediates and len(k.steps) == 1 and k.steps[0][0] == premises.WGMMA_PASS
                    and list(k.steps[0][3]) == ["wide"]):
                k = copy.deepcopy(k)  # same source; see the docstring
                k.steps = [("contraction.tf32_mma_gemm", [], list(k.steps[0][2]), [])]
            if premised_intermediates and premises.requests(k.steps, ("contraction.tf32_mma_gemm",)):
                if not k.contract.get("values"):
                    k = copy.deepcopy(k)
                    k.contract = premises.premised(k.contract)
            elif prefer_wgmma:
                k = _maybe_upgrade_wgmma(k)
            if ws_map:
                k = copy.deepcopy(k)
                k.arguments = [
                    ("buffer", ws_map.get(a[1], a[1]), a[2]) if a[0] == "buffer" else a
                    for a in k.arguments
                ]
            sid = f"s{abs_idx}_{short_op}" if len(ks) == 1 else f"s{abs_idx}_{short_op}_{k_idx}"
            if a100_alexnet_direct_stem and abs_idx == 0:
                k.notes["required_schedule"] = True
            if a100_vgg_schedule:
                k.notes["required_schedule"] = True
                if "inplace_relu" in k.notes:
                    fusion = k.notes["inplace_relu"]
                    fusion["consumer_stage"] = f"s{abs_idx}_{short_op}_{fusion['consumer_index']}"
            if hopper_bn_schedule is not None and abs_idx in archived_groups:
                k.notes["required_schedule"] = True
            if hopper_conv_group is not None and abs_idx == hopper_conv_group["first"]:
                k.notes["required_schedule"] = True
            if k.family == "conv_gemv_ordered_lanes":
                k.notes["required_schedule"] = True
                effnet_expansion_selected = True
            if auto_vec4 and k.family == "elementwise" and len(k.steps) == 1 and k.steps[0][0] == "loop.parallelize":
                _ints = k.steps[0][2]
                if auto_vec4_min_elements <= 0 or (len(_ints) >= 2 and int(_ints[0]) * int(_ints[1]) >= auto_vec4_min_elements):
                    k.notes["try_vec4"] = True
            stage_kernels.append(
                {
                    "stage_id": sid,
                    "kernel": k,
                    "node_index": node["index"],
                    "op": op_name,
                    "weight_workspace": ws_map.get(weight_workspace),
                    "split_workspace": ws_map.get(split_workspace) if k_idx == 0 else None,
                }
            )
            buf_ct = {int(b["argument"]): b for b in k.contract.get("buffers", [])}
            for pos, arg in enumerate(k.arguments):
                if arg[0] != "buffer":
                    continue
                st_name = arg[1]
                if st_name in stage_ws:
                    continue
                bct = buf_ct.get(pos, {})
                if bct.get("readable", False):
                    st_reads.add(st_name)
                if bct.get("writable", False):
                    st_writes.add(st_name)

        # A prior write invalidates the public caller's entry-time value clauses,
        # unless the export declares them on the intermediates (unproved, checked by the runner).
        if premised_intermediates:
            direct_inputs |= st_writes
            small_tn_inputs |= st_writes
        else:
            if direct_tn:
                direct_inputs.difference_update(st_writes)
            small_tn_inputs.difference_update(st_writes)
        if unpremised_ops and any(tok in op_name for tok in unpremised_ops):
            unpremised_storages |= st_writes
        raw_items.append(
            {
                "kind": "stage",
                "abs_idx": abs_idx,
                "kernels": stage_kernels,
                "workspaces": stage_ws,
                "reads": st_reads,
                "writes": st_writes,
            }
        )

    if standing_inline_groups:
        from bench.export.l3_fusions import mark_archived_inlines
        mark_archived_inlines(standing_inline_groups, raw_items, try_vec4=True)

    if auto_inline:
        from bench.export.l3_fusions import mark_auto_inlines
        _prot = set(model_outputs) | set(model_state_after) | set(labeled_buffer_state) | set(rng_storages) | set(suffix_reads)
        mark_auto_inlines(raw_items, protected_storages=_prot, min_elements=auto_inline_min_elements, try_vec4=auto_vec4)

    if (hopper_l3_fusion and problem in (8, 47)) or hopper_cat_convolution:
        from bench.export.l3_fusions import mark_fusions
        mark_fusions(problem, raw_items)

    if bn_relu_group is not None:
        first = bn_relu_group["first"]
        pair = raw_items[first:first + 2]
        if len(pair) != 2 or any(len(item["kernels"]) != 1 for item in pair):
            raise ValueError("The #13 batch normalization and ReLU pair must have two source stages")
        bn, relu = (item["kernels"][0] for item in pair)
        apply = bn["kernel"]
        activation = relu["kernel"]
        if (apply.family != "bn" or apply.notes.get("kernel") != "apply"
                or activation.notes.get("op") != "relu" or not activation.notes.get("in_place")):
            raise ValueError("The #13 batch normalization apply must precede its in-place ReLU")
        tail = sanitize_ident(relu["stage_id"], default="stage", allow_dot_dash=True)
        apply.notes.update(same_index_inplace_tail=tail, required_schedule=True)

    if a100_alexnet_direct_stem and not alexnet_stem_selected:
        raise ValueError("Model 5 direct stem is missing")
    if a100_effnet_ordered_lanes and not effnet_expansion_selected:
        raise ValueError("Model 24 squeeze-and-excitation expansion is missing")

    # Group contiguous supported stages into segments
    segments: list[dict[str, Any]] = []
    cur_kernels: list[dict[str, Any]] = []
    cur_ws: dict[str, int] = {}
    cur_reads: set[str] = set()
    cur_writes: set[str] = set()

    def flush_cur() -> None:
        nonlocal cur_kernels, cur_ws, cur_reads, cur_writes
        if cur_kernels:
            segments.append(
                {
                    "kind": "program",
                    "kernels": cur_kernels,
                    "workspaces": cur_ws,
                    "reads": cur_reads,
                    "writes": cur_writes,
                }
            )
            cur_kernels = []
            cur_ws = {}
            cur_reads = set()
            cur_writes = set()

    for item in raw_items:
        if item["kind"] == "boundary":
            flush_cur()
            segments.append(item)
        else:
            cur_kernels.extend(item["kernels"])
            cur_ws.update(item["workspaces"])
            cur_reads |= item["reads"]
            cur_writes |= item["writes"]
    flush_cur()

    has_boundaries = any(seg["kind"] == "boundary" for seg in segments)
    if not has_boundaries:
        kernels = segments[0]["kernels"] if segments else []
        ws_ext = segments[0]["workspaces"] if segments else {}
        prog = _build_l3_segment(
            seg_name=base_name,
            lowered_kernels=kernels,
            record=record,
            values=values,
            labeled_inputs=labeled_inputs,
            labeled_buffer_state=labeled_buffer_state,
            rng_storages=rng_storages,
            model_outputs=model_outputs,
            model_state_after=model_state_after,
            earlier_written=prefix_writes,
            later_read=suffix_reads,
            workspace_extents=ws_ext,
            storage_labels=storage_labels,
            auto_label=auto_label,
            premised_intermediates=premised_intermediates,
            unpremised_storages=unpremised_storages,
        )
        return [prog] if allow_partition else prog

    # Build partitioned segments with accurate cross-boundary liveness
    result: list[ExportedProgram | ExternalOpBoundary] = []
    prog_idx = 0
    for s_i, seg in enumerate(segments):
        if seg["kind"] == "boundary":
            result.append(seg["boundary"])
            continue
        earlier_w = set(prefix_writes)
        for prev in segments[:s_i]:
            earlier_w |= prev["writes"]
        later_r = set(suffix_reads)
        for nxt in segments[s_i + 1 :]:
            later_r |= nxt["reads"]
        prog = _build_l3_segment(
            seg_name=f"{base_name}_seg{prog_idx}",
            lowered_kernels=seg["kernels"],
            record=record,
            values=values,
            labeled_inputs=labeled_inputs,
            labeled_buffer_state=labeled_buffer_state,
            rng_storages=rng_storages,
            model_outputs=model_outputs,
            model_state_after=model_state_after,
            earlier_written=earlier_w,
            later_read=later_r,
            workspace_extents=seg["workspaces"],
            storage_labels=storage_labels,
            auto_label=auto_label,
            premised_intermediates=premised_intermediates,
            unpremised_storages=unpremised_storages,
        )
        prog_idx += 1
        result.append(prog)
    return result
