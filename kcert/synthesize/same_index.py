"""Untrusted AST-level candidate generator for same-index fusion (flat & nest).

Operates STRICTLY on KCert's normalized JSON AST (ZERO regexes on MLIR text).
Supports multi-load T[i] substitution and dead internal scratch parameter pruning
/ parameter deduplication. Every synthesized candidate is submitted to the sealed
Coq checker (`program_same_index_fuse_check2`) for verification.
"""
from __future__ import annotations

import copy
import json
from typing import Any

from kcert.diagnostics import Rejected


def _clone_and_remap_region(
    region: dict[str, Any],
    ssa_map: dict[int, int],
    next_id: list[int],
    next_site: list[int],
    *,
    skip_op_indices: set[int] | None = None,
    replace_op_map: dict[int, list[dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    saved = dict(ssa_map)
    new_args = []
    for old_id, ty in region["arguments"]:
        nid = next_id[0]
        next_id[0] += 1
        ssa_map[old_id] = nid
        new_args.append([nid, ty])

    new_ops = _clone_and_remap_ops(
        region["operations"],
        ssa_map,
        next_id,
        next_site,
        skip_op_indices=skip_op_indices,
        replace_op_map=replace_op_map,
    )
    ssa_map.clear()
    ssa_map.update(saved)
    return {"arguments": new_args, "operations": new_ops}


def _clone_and_remap_ops(
    ops: list[dict[str, Any]],
    ssa_map: dict[int, int],
    next_id: list[int],
    next_site: list[int],
    *,
    skip_op_indices: set[int] | None = None,
    replace_op_map: dict[int, list[dict[str, Any]]] | None = None,
) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for idx, op in enumerate(ops):
        if skip_op_indices and idx in skip_op_indices:
            continue
        if replace_op_map and idx in replace_op_map:
            out.extend(replace_op_map[idx])
            continue
        new_operands = [[ssa_map[oid], ty] for oid, ty in op["operands"]]
        new_regions = [
            _clone_and_remap_region(reg, ssa_map, next_id, next_site)
            for reg in op["regions"]
        ]
        new_results = []
        for oid, ty in op["results"]:
            nid = next_id[0]
            next_id[0] += 1
            ssa_map[oid] = nid
            new_results.append([nid, ty])
        next_site[0] += 1
        out.append(
            {
                "name": op["name"],
                "operands": new_operands,
                "results": new_results,
                "attributes": copy.deepcopy(op["attributes"]),
                "regions": new_regions,
                "site": next_site[0],
            }
        )
    return out


def _collect_used_ssas(ops: list[dict[str, Any]]) -> set[int]:
    """Collect every SSA ID referenced as an operand anywhere in ops/subregions."""
    used: set[int] = set()
    for op in ops:
        for oid, _ty in op["operands"]:
            used.add(oid)
        for reg in op["regions"]:
            used.update(_collect_used_ssas(reg["operations"]))
    return used


def _arg_key(arg: dict[str, Any], ty: Any) -> str:
    return json.dumps({"arg": arg, "ty": ty}, sort_keys=True, separators=(",", ":"))


def _build_param_maps(
    params_a: list[list[Any]],
    params_b: list[list[Any]],
    args_a: list[dict[str, Any]] | None,
    args_b: list[dict[str, Any]] | None,
) -> tuple[list[list[Any]], list[dict[str, Any]] | None, dict[int, int], dict[int, int], list[int]]:
    """Build parameter list and SSA maps for A and B, deduplicating identical (arg, ty) pairs."""
    next_id = [0]
    a_map: dict[int, int] = {}
    b_map: dict[int, int] = {}
    fused_params: list[list[Any]] = []
    fused_args: list[dict[str, Any]] | None = [] if (args_a is not None and args_b is not None) else None
    seen_key_to_nid: dict[str, int] = {}

    for idx, (oid, ty) in enumerate(params_a):
        nid = next_id[0]
        next_id[0] += 1
        a_map[oid] = nid
        fused_params.append([nid, copy.deepcopy(ty)])
        if fused_args is not None and args_a is not None:
            arg = copy.deepcopy(args_a[idx])
            fused_args.append(arg)
            key = _arg_key(arg, ty)
            if key not in seen_key_to_nid:
                seen_key_to_nid[key] = nid

    for idx, (oid, ty) in enumerate(params_b):
        if fused_args is not None and args_b is not None:
            arg = copy.deepcopy(args_b[idx])
            key = _arg_key(arg, ty)
            existing = seen_key_to_nid.get(key)
            if existing is not None:
                b_map[oid] = existing
                continue
            nid = next_id[0]
            next_id[0] += 1
            b_map[oid] = nid
            fused_params.append([nid, copy.deepcopy(ty)])
            fused_args.append(arg)
            seen_key_to_nid[key] = nid
        else:
            nid = next_id[0]
            next_id[0] += 1
            b_map[oid] = nid
            fused_params.append([nid, copy.deepcopy(ty)])

    return fused_params, fused_args, a_map, b_map, next_id


def _prune_and_renumber_params(
    fused_params: list[list[Any]],
    fused_args: list[dict[str, Any]] | None,
    ops: list[dict[str, Any]],
) -> tuple[list[list[Any]], list[dict[str, Any]] | None, list[dict[str, Any]]]:
    """Drop unreferenced parameters (e.g. dead internal scratch buffers) and renumber SSA IDs contiguously."""
    used = _collect_used_ssas(ops)
    kept_indices = [i for i, (pid, _ty) in enumerate(fused_params) if pid in used]
    if len(kept_indices) == len(fused_params):
        return fused_params, fused_args, ops

    ssa_map: dict[int, int] = {}
    new_id = [0]
    new_site = [0]
    new_params: list[list[Any]] = []
    new_args: list[dict[str, Any]] | None = [] if fused_args is not None else None
    for i in kept_indices:
        old_pid, ty = fused_params[i]
        nid = new_id[0]
        new_id[0] += 1
        ssa_map[old_pid] = nid
        new_params.append([nid, copy.deepcopy(ty)])
        if new_args is not None and fused_args is not None:
            new_args.append(copy.deepcopy(fused_args[i]))

    new_ops = _clone_and_remap_ops(ops, ssa_map, new_id, new_site)
    return new_params, new_args, new_ops


def _find_single_flat_loop(
    norm: dict[str, Any], *, family: str = "same_index"
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Return (prefix_ops, scf_for_op) of a flat single-loop normalized stage."""
    ops = norm["body"]["operations"]
    for_indices = [i for i, op in enumerate(ops) if op["name"] == "scf.for"]
    if len(for_indices) != 1:
        raise Rejected(
            f"{family} synthesizer expects a single top-level scf.for in consumer/producer",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": family, "reason": "expected single top-level loop"},
        )
    fi = for_indices[0]
    if fi != len(ops) - 2 or ops[-1]["name"] != "gpu.return":
        raise Rejected(
            f"{family} synthesizer expects scf.for immediately followed by return",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": family, "reason": "trailing ops after loop"},
        )
    return ops[:fi], ops[fi]


def _locate_producer_store(for_op: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    """Detect whether producer's top-level scf.for is flat or a row/column output-fold nest.

    Returns ``(is_nest, target_store_op)`` where:
      - flat: ``for_op`` body ends in ``[memref.store, scf.yield]``
      - nest: ``for_op`` body ends in ``[inner_scf_for, scf.yield]`` whose body ends in ``[memref.store, scf.yield]``
    """
    body_ops = for_op["regions"][0]["operations"]
    if len(body_ops) >= 2 and body_ops[-1]["name"] == "scf.yield" and body_ops[-2]["name"] == "memref.store":
        return False, body_ops[-2]
    if len(body_ops) >= 2 and body_ops[-1]["name"] == "scf.yield" and body_ops[-2]["name"] == "scf.for":
        col_ops = body_ops[-2]["regions"][0]["operations"]
        if len(col_ops) >= 2 and col_ops[-1]["name"] == "scf.yield" and col_ops[-2]["name"] == "memref.store":
            return True, col_ops[-2]
    raise Rejected(
        "same_index producer loop body does not end in memref.store (flat or row/col nest)",
        code="template_refused",
        diagnostic={"code": "template_refused", "family": "same_index", "reason": "producer missing terminal store"},
    )


def synthesize_same_index_fusion(
    producer: dict[str, Any],
    consumer: dict[str, Any],
    *,
    fused_symbol: str,
    consumer_intermediate_param: int,
    mode: str,
    a_args: list[dict[str, Any]] | None = None,
    b_args: list[dict[str, Any]] | None = None,
) -> dict[str, Any] | tuple[dict[str, Any], list[dict[str, Any]]]:
    """Synthesize a candidate fused normalized-source/v1 AST from producer and consumer ASTs.

    Supports both flat producers and row/column output-fold nest producers,
    multi-load ``T[i]`` consumer bodies (replacing every load of ``T[i]`` with
    the producer's computed SSA value), and dead internal scratch parameter
    pruning + parameter deduplication when ``a_args`` and ``b_args`` are provided.

    Returns ``cand_norm`` when ``a_args is None``, or ``(cand_norm, fused_args)``
    when ``a_args`` and ``b_args`` are supplied.
    """
    if mode not in ("keep", "drop", "inplace"):
        raise Rejected(
            f"Unsupported same_index fusion mode {mode!r}",
            code="invalid_mode",
            diagnostic={"code": "invalid_mode", "detail": f"Expected keep, drop, or inplace, got {mode!r}"},
        )

    a_prefix, a_for = _find_single_flat_loop(producer, family="same_index")
    b_prefix, b_for = _find_single_flat_loop(consumer, family="same_index")
    is_nest, a_store = _locate_producer_store(a_for)

    b_body_ops = b_for["regions"][0]["operations"]
    if len(b_body_ops) < 2 or b_body_ops[-1]["name"] != "scf.yield" or b_body_ops[-2]["name"] != "memref.store":
        raise Rejected(
            "same_index consumer loop body must end in memref.store",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "same_index", "reason": "consumer missing terminal store"},
        )

    if not (0 <= consumer_intermediate_param < len(consumer["parameters"])):
        raise Rejected(
            "Invalid consumer intermediate parameter position",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "same_index", "reason": "bad intermediate param index"},
        )

    b_inter_ssa = consumer["parameters"][consumer_intermediate_param][0]
    b_iv_ssa = b_for["regions"][0]["arguments"][0][0]

    # Locate ALL consumer loads of intermediate at its induction index: memref.load %T[%i]
    load_indices = [
        i
        for i, op in enumerate(b_body_ops[:-1])
        if op["name"] == "memref.load"
        and len(op["operands"]) == 2
        and op["operands"][0][0] == b_inter_ssa
        and op["operands"][1][0] == b_iv_ssa
    ]
    if len(load_indices) < 1:
        raise Rejected(
            "Consumer must load the intermediate buffer at least once at its loop induction variable",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "same_index",
                "reason": f"expected >= 1 intermediate load at induction index, found {len(load_indices)}",
            },
        )
    load_idx_set = set(load_indices)
    b_loaded_ssas = [b_body_ops[li]["results"][0][0] for li in load_indices]

    # Build fused parameters (deduplicating identical args when a_args/b_args are supplied)
    fused_params, fused_args, a_map, b_map, next_id = _build_param_maps(
        producer["parameters"], consumer["parameters"], a_args, b_args
    )
    next_site = [0]

    # Clone producer prefix and consumer prefix into fused top-level prefix
    fused_prefix = _clone_and_remap_ops(a_prefix, a_map, next_id, next_site)
    fused_prefix.extend(_clone_and_remap_ops(b_prefix, b_map, next_id, next_site))

    def splice_consumer_into_store_block(
        store_block_ops: list[dict[str, Any]],
        cur_a_map: dict[int, int],
        store_op_orig: dict[str, Any],
    ) -> list[dict[str, Any]]:
        """Given producer's innermost loop ops ending in [memref.store, scf.yield],
        emit producer ops, optionally producer's store, then consumer body + store + yield."""
        inner_ops = _clone_and_remap_ops(store_block_ops[:-2], cur_a_map, next_id, next_site)
        stored_val_new = cur_a_map[store_op_orig["operands"][0][0]]
        a_view_new = cur_a_map[store_op_orig["operands"][1][0]]
        a_index_new = cur_a_map[store_op_orig["operands"][2][0]]

        if mode == "keep":
            inner_ops.extend(_clone_and_remap_ops([store_op_orig], cur_a_map, next_id, next_site))

        # Bind consumer's induction variable, EVERY loaded T[i] SSA, and (if inplace) intermediate view
        b_local_map = dict(b_map)
        b_local_map[b_iv_ssa] = a_index_new
        for loaded_ssa in b_loaded_ssas:
            b_local_map[loaded_ssa] = stored_val_new
        if mode == "inplace":
            b_local_map[b_inter_ssa] = a_view_new

        # Clone consumer body (skipping every eliminated intermediate load and consumer's scf.yield)
        cons_inner = _clone_and_remap_ops(
            b_body_ops[:-1],
            b_local_map,
            next_id,
            next_site,
            skip_op_indices=load_idx_set,
        )
        inner_ops.extend(cons_inner)
        next_site[0] += 1
        inner_ops.append(
            {
                "name": "scf.yield",
                "operands": [],
                "results": [],
                "attributes": {},
                "regions": [],
                "site": next_site[0],
            }
        )
        return inner_ops

    if not is_nest:
        a_for_operands = [[a_map[oid], ty] for oid, ty in a_for["operands"]]
        saved_a = dict(a_map)
        a_for_args = []
        for oid, ty in a_for["regions"][0]["arguments"]:
            nid = next_id[0]
            next_id[0] += 1
            a_map[oid] = nid
            a_for_args.append([nid, ty])
        fused_loop_ops = splice_consumer_into_store_block(a_for["regions"][0]["operations"], a_map, a_store)
        a_map.clear()
        a_map.update(saved_a)
        next_site[0] += 1
        fused_for = {
            "name": "scf.for",
            "operands": a_for_operands,
            "results": [],
            "attributes": copy.deepcopy(a_for["attributes"]),
            "regions": [{"arguments": a_for_args, "operations": fused_loop_ops}],
            "site": next_site[0],
        }
    else:
        # Row/column output-fold nest producer
        row_operands = [[a_map[oid], ty] for oid, ty in a_for["operands"]]
        saved_row = dict(a_map)
        row_args = []
        for oid, ty in a_for["regions"][0]["arguments"]:
            nid = next_id[0]
            next_id[0] += 1
            a_map[oid] = nid
            row_args.append([nid, ty])
        row_body_orig = a_for["regions"][0]["operations"]
        col_for_orig = row_body_orig[-2]
        row_ops = _clone_and_remap_ops(row_body_orig[:-2], a_map, next_id, next_site)
        col_operands = [[a_map[oid], ty] for oid, ty in col_for_orig["operands"]]
        saved_col = dict(a_map)
        col_args = []
        for oid, ty in col_for_orig["regions"][0]["arguments"]:
            nid = next_id[0]
            next_id[0] += 1
            a_map[oid] = nid
            col_args.append([nid, ty])
        col_ops = splice_consumer_into_store_block(col_for_orig["regions"][0]["operations"], a_map, a_store)
        a_map.clear()
        a_map.update(saved_col)
        next_site[0] += 1
        fused_col_for = {
            "name": "scf.for",
            "operands": col_operands,
            "results": [],
            "attributes": copy.deepcopy(col_for_orig["attributes"]),
            "regions": [{"arguments": col_args, "operations": col_ops}],
            "site": next_site[0],
        }
        row_ops.append(fused_col_for)
        next_site[0] += 1
        row_ops.append(
            {
                "name": "scf.yield",
                "operands": [],
                "results": [],
                "attributes": {},
                "regions": [],
                "site": next_site[0],
            }
        )
        a_map.clear()
        a_map.update(saved_row)
        next_site[0] += 1
        fused_for = {
            "name": "scf.for",
            "operands": row_operands,
            "results": [],
            "attributes": copy.deepcopy(a_for["attributes"]),
            "regions": [{"arguments": row_args, "operations": row_ops}],
            "site": next_site[0],
        }

    next_site[0] += 1
    ret_op = {
        "name": "gpu.return",
        "operands": [],
        "results": [],
        "attributes": {},
        "regions": [],
        "site": next_site[0],
    }

    fused_ops = fused_prefix + [fused_for, ret_op]
    if fused_args is not None:
        fused_params, fused_args, fused_ops = _prune_and_renumber_params(fused_params, fused_args, fused_ops)

    fused_body = {"arguments": fused_params, "operations": fused_ops}
    cand = {
        "schema": "kcert.normalized-source/v1",
        "gpu_symbol": producer.get("gpu_symbol", "device"),
        "kernel_symbol": fused_symbol,
        "parameters": fused_params,
        "body": fused_body,
        "declarations": {"gpu.kernel": {"kind": "unit"}},
        "text_binding": copy.deepcopy(producer.get("text_binding", {})),
    }
    if fused_args is not None:
        return cand, fused_args
    return cand
