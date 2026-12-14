"""Untrusted AST-level candidate generator for same-group fusion (#1639, ``fuse.same_group``).

Operates STRICTLY on KCert's normalized JSON AST (no MLIR text).

Producer ``A``: a row/column nest whose column body ends in stores of several intermediates
at the row-major group index ``o`` (for example a LayerNorm's ``mean[o]`` and ``denom[o]``).
Consumer ``B``: a flat loop over ``N = R*P*S`` elements whose body reads each intermediate
only at its group ``i divu S``.

The candidate ``F`` keeps ``A``'s nest; its column body is ``A``'s body (the intermediate stores
dropped in ``drop`` mode), a block computing ``b = o*S`` and ``e = b + S``, and a loop
``for i in [b, e)`` with ``B``'s body whose intermediate loads are replaced by ``A``'s stored SSA
values. Every candidate is submitted to the sealed Coq checker
(``program_same_group_fuse_check``), which re-derives and verifies all of this.

Keep mode (``mode="keep"``): the consumer ``B`` is a row/column nest over the same rows as ``A``
(``Q`` columns, for example LayerNorm-normalize inlined into a pooling nest). The candidate runs,
for each row and group ``d < D``, ``A``'s column iterations ``[KA*d, KA*d+KA)`` (stores kept) and
then ``B``'s column iterations ``[KB*d, KB*d+KB)`` (``P = D*KA``, ``Q = D*KB``). ``D`` is the largest
common divisor of ``P`` and ``Q`` for which every intermediate load of ``B``'s group ``d`` lies in
``A``'s columns ``[0, KA*d+KA)`` of the same row (found by evaluating ``B``'s index arithmetic;
the Coq checker re-proves it with slice facts).
"""
from __future__ import annotations

import copy
from typing import Any

from kcert.diagnostics import Rejected
from kcert.synthesize.same_index import (
    _arg_key,
    _build_param_maps,
    _clone_and_remap_ops,
    _find_single_flat_loop,
    _prune_and_renumber_params,
)

FAMILY = "same_group"


def _refuse(reason: str) -> Rejected:
    return Rejected(
        f"same_group synthesizer: {reason}",
        code="template_refused",
        diagnostic={"code": "template_refused", "family": FAMILY, "reason": reason},
    )


def _op(name: str, operands: list[list[Any]], results: list[list[Any]], site: list[int],
        attributes: dict[str, Any] | None = None, regions: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    site[0] += 1
    return {
        "name": name,
        "operands": [list(x) for x in operands],
        "results": [list(x) for x in results],
        "attributes": copy.deepcopy(attributes) if attributes else {},
        "regions": regions if regions is not None else [],
        "site": site[0],
    }


def _index_constants(ops: list[dict[str, Any]]) -> dict[int, int]:
    out: dict[int, int] = {}
    for op in ops:
        if op["name"] == "arith.constant" and op["results"]:
            v = op.get("attributes", {}).get("value", {})
            if v.get("kind") == "integer":
                out[int(op["results"][0][0])] = int(v["value"])
    return out


def _producer_stores(a_for: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]], int]:
    """Return (column loop, trailing intermediate stores, index SSA of the stores)."""
    row_ops = a_for["regions"][0]["operations"]
    if len(row_ops) < 2 or row_ops[-1]["name"] != "scf.yield" or row_ops[-2]["name"] != "scf.for":
        raise _refuse("producer row loop must end in a column loop")
    col_for = row_ops[-2]
    col_ops = col_for["regions"][0]["operations"]
    if len(col_ops) < 2 or col_ops[-1]["name"] != "scf.yield":
        raise _refuse("producer column body must end in scf.yield")
    stores: list[dict[str, Any]] = []
    k = len(col_ops) - 2
    index_ssa: int | None = None
    while k >= 0 and col_ops[k]["name"] == "memref.store" and len(col_ops[k]["operands"]) == 3:
        idx = col_ops[k]["operands"][2][0]
        if index_ssa is None:
            index_ssa = idx
        elif idx != index_ssa:
            break
        stores.insert(0, col_ops[k])
        k -= 1
    if not stores or index_ssa is None:
        raise _refuse("producer column body must end in stores at the group index")
    return col_for, stores, index_ssa


def synthesize_same_group_fusion(
    producer: dict[str, Any],
    consumer: dict[str, Any],
    *,
    fused_symbol: str,
    mode: str = "drop",
    a_args: list[dict[str, Any]] | None = None,
    b_args: list[dict[str, Any]] | None = None,
    consumer_intermediate_params: list[int] | None = None,
) -> dict[str, Any] | tuple[dict[str, Any], list[dict[str, Any]]]:
    """Synthesize a candidate fused normalized-source/v1 AST (see module docstring).

    The consumer's intermediate parameters are those bound to the same pipeline argument as one of
    the producer's stored views (``a_args``/``b_args``), or ``consumer_intermediate_params``.
    Returns ``cand`` when ``a_args is None``, else ``(cand, fused_args)``.
    """
    if mode not in ("drop", "keep"):
        raise Rejected(
            f"Unsupported same_group fusion mode {mode!r}",
            code="invalid_mode",
            diagnostic={"code": "invalid_mode", "detail": f"Expected drop or keep, got {mode!r}"},
        )
    if mode == "keep":
        return _synthesize_keep(producer, consumer, fused_symbol=fused_symbol, a_args=a_args, b_args=b_args)
    a_prefix, a_for = _find_single_flat_loop(producer, family=FAMILY)
    b_prefix, b_for = _find_single_flat_loop(consumer, family=FAMILY)
    col_for, a_stores, a_index_ssa = _producer_stores(a_for)

    a_param_ids = [pid for pid, _ty in producer["parameters"]]
    b_param_ids = [pid for pid, _ty in consumer["parameters"]]
    store_views = [st["operands"][1][0] for st in a_stores]
    store_values = [st["operands"][0][0] for st in a_stores]
    if any(v not in a_param_ids for v in store_views):
        raise _refuse("producer stores must target parameters")

    # Consumer view SSA -> producer store number.
    t_of_b: dict[int, int] = {}
    if consumer_intermediate_params is not None:
        for q in consumer_intermediate_params:
            pid, ty = consumer["parameters"][q]
            match = [n for n, v in enumerate(store_views)
                     if b_args is not None and a_args is not None
                     and _arg_key(a_args[a_param_ids.index(v)], producer["parameters"][a_param_ids.index(v)][1])
                     == _arg_key(b_args[q], ty)]
            if not match:
                raise _refuse("consumer intermediate parameter is not a producer store target")
            t_of_b[pid] = match[0]
    elif a_args is not None and b_args is not None:
        for q, (pid, ty) in enumerate(consumer["parameters"]):
            for n, v in enumerate(store_views):
                p = a_param_ids.index(v)
                if _arg_key(a_args[p], producer["parameters"][p][1]) == _arg_key(b_args[q], ty):
                    t_of_b[pid] = n
                    break
    else:
        raise _refuse("need a_args/b_args or consumer_intermediate_params to link the intermediates")
    if not t_of_b:
        raise _refuse("consumer reads none of the producer's intermediates")

    b_region = b_for["regions"][0]
    b_body_ops = b_region["operations"]
    b_iv = b_region["arguments"][0][0]
    index_ty = b_region["arguments"][0][1]
    consts = _index_constants(b_prefix) | _index_constants(b_body_ops)
    divs = {
        op["results"][0][0]: op["operands"][1][0]
        for op in b_body_ops
        if op["name"] == "arith.divui" and len(op["operands"]) == 2 and op["operands"][0][0] == b_iv
    }
    load_subst: dict[int, int] = {}  # consumer op index -> producer store number
    group_size: int | None = None
    for k, op in enumerate(b_body_ops):
        if op["name"] != "memref.load" or len(op["operands"]) != 2 or op["operands"][0][0] not in t_of_b:
            continue
        idx = op["operands"][1][0]
        if idx not in divs or divs[idx] not in consts:
            raise _refuse("consumer must read each intermediate at i divu S (S an index constant)")
        s = consts[divs[idx]]
        if group_size is None:
            group_size = s
        elif group_size != s:
            raise _refuse("consumer reads intermediates with different group sizes")
        load_subst[k] = t_of_b[op["operands"][0][0]]
    if group_size is None or group_size <= 0:
        raise _refuse("consumer has no top-level intermediate load at i divu S")
    for op in b_body_ops:
        for sub in op["regions"]:
            for inner in sub["operations"]:
                if inner["name"] == "memref.load" and inner["operands"] and inner["operands"][0][0] in t_of_b:
                    raise _refuse("intermediate loads must be top-level in the consumer body")

    fused_params, fused_args, a_map, b_map, next_id = _build_param_maps(
        producer["parameters"], consumer["parameters"], a_args, b_args
    )
    site = [0]
    fused_prefix = _clone_and_remap_ops(a_prefix, a_map, next_id, site)
    fused_prefix.extend(_clone_and_remap_ops(b_prefix, b_map, next_id, site))

    def fresh(ty: Any) -> list[Any]:
        r = [next_id[0], copy.deepcopy(ty)]
        next_id[0] += 1
        return r

    def bind_args(region: dict[str, Any], amap: dict[int, int]) -> list[list[Any]]:
        out = []
        for oid, ty in region["arguments"]:
            nid = next_id[0]
            next_id[0] += 1
            amap[oid] = nid
            out.append([nid, ty])
        return out

    # Row loop and its setup.
    saved_row = dict(a_map)
    row_operands = [[a_map[oid], ty] for oid, ty in a_for["operands"]]
    row_args = bind_args(a_for["regions"][0], a_map)
    row_ops = _clone_and_remap_ops(a_for["regions"][0]["operations"][:-2], a_map, next_id, site)
    # Column loop.
    saved_col = dict(a_map)
    col_operands = [[a_map[oid], ty] for oid, ty in col_for["operands"]]
    col_args = bind_args(col_for["regions"][0], a_map)
    col_src = col_for["regions"][0]["operations"]
    n_body = len(col_src) - 1 - len(a_stores)
    col_ops = _clone_and_remap_ops(col_src[:n_body], a_map, next_id, site)
    if mode == "keep":
        col_ops.extend(_clone_and_remap_ops(a_stores, a_map, next_id, site))
    # Group range: b = o*S, e = b + S, one = 1.
    o_new = [a_map[a_index_ssa], index_ty]
    c_s = fresh(index_ty)
    col_ops.append(_op("arith.constant", [], [c_s], site,
                       {"value": {"kind": "integer", "value": int(group_size), "type": "index"}}))
    b_lo = fresh(index_ty)
    col_ops.append(_op("arith.muli", [o_new, c_s], [b_lo], site))
    b_hi = fresh(index_ty)
    col_ops.append(_op("arith.addi", [b_lo, c_s], [b_hi], site))
    c_one = fresh(index_ty)
    col_ops.append(_op("arith.constant", [], [c_one], site,
                       {"value": {"kind": "integer", "value": 1, "type": "index"}}))
    # Group loop with the consumer's body.
    b_local = dict(b_map)
    i_new = fresh(index_ty)
    b_local[b_iv] = i_new[0]
    for k, n in load_subst.items():
        b_local[b_body_ops[k]["results"][0][0]] = a_map[store_values[n]]
    inner_ops = _clone_and_remap_ops(b_body_ops, b_local, next_id, site, skip_op_indices=set(load_subst))
    group_for = _op("scf.for", [b_lo, b_hi, c_one], [], site, copy.deepcopy(b_for["attributes"]),
                    [{"arguments": [i_new], "operations": inner_ops}])
    col_ops.append(group_for)
    col_ops.append(_op("scf.yield", [], [], site))
    a_map.clear()
    a_map.update(saved_col)
    fused_col = _op("scf.for", col_operands, [], site, copy.deepcopy(col_for["attributes"]),
                    [{"arguments": col_args, "operations": col_ops}])
    row_ops.append(fused_col)
    row_ops.append(_op("scf.yield", [], [], site))
    a_map.clear()
    a_map.update(saved_row)
    fused_row = _op("scf.for", row_operands, [], site, copy.deepcopy(a_for["attributes"]),
                    [{"arguments": row_args, "operations": row_ops}])
    ret = _op("gpu.return", [], [], site)

    fused_ops = fused_prefix + [fused_row, ret]
    if fused_args is not None:
        fused_params, fused_args, fused_ops = _prune_and_renumber_params(fused_params, fused_args, fused_ops)
    cand = {
        "schema": "kcert.normalized-source/v1",
        "gpu_symbol": producer.get("gpu_symbol", "device"),
        "kernel_symbol": fused_symbol,
        "parameters": fused_params,
        "body": {"arguments": fused_params, "operations": fused_ops},
        "declarations": {"gpu.kernel": {"kind": "unit"}},
        "text_binding": copy.deepcopy(producer.get("text_binding", {})),
    }
    if fused_args is not None:
        return cand, fused_args
    return cand


# ---------------------------------------------------------------------------------------------
# Keep mode: producer nest + consumer nest over the same rows, interleaved per group.

_INDEX_BINARY = {
    "arith.addi": lambda a, b: a + b,
    "arith.subi": lambda a, b: a - b,
    "arith.muli": lambda a, b: a * b,
    "arith.divui": lambda a, b: a // b if b > 0 else None,
    "arith.remui": lambda a, b: a % b if b > 0 else None,
}


class _NoEval(Exception):
    pass


def _eval_index_ops(ops: list[dict[str, Any]], env: dict[int, int], views: set[int], out: list[int],
                    budget: list[int]) -> None:
    """Evaluate the index arithmetic of ``ops`` (integer SSA values only) and record the indices of
    loads of ``views``. Non-index values are ignored; a load of ``views`` whose index is unknown, an
    unknown loop bound, or an exhausted budget raises ``_NoEval``."""
    for op in ops:
        budget[0] -= 1
        if budget[0] < 0:
            raise _NoEval()
        name = op["name"]
        if name == "arith.constant" and op["results"]:
            v = op.get("attributes", {}).get("value", {})
            if v.get("kind") == "integer":
                env[int(op["results"][0][0])] = int(v["value"])
        elif name in _INDEX_BINARY and len(op["operands"]) == 2 and op["results"]:
            a, b = (env.get(o[0]) for o in op["operands"])
            if a is not None and b is not None:
                r = _INDEX_BINARY[name](a, b)
                if r is not None:
                    env[int(op["results"][0][0])] = r
        elif name == "memref.load" and op["operands"] and op["operands"][0][0] in views:
            if len(op["operands"]) != 2 or env.get(op["operands"][1][0]) is None:
                raise _NoEval()
            out.append(env[op["operands"][1][0]])
        elif name == "scf.for":
            lo, hi, st = (env.get(o[0]) for o in op["operands"][:3])
            region = op["regions"][0]
            if lo is None or hi is None or st is None or st <= 0:
                if _region_loads(region["operations"], views):
                    raise _NoEval()
                continue
            iv = region["arguments"][0][0]
            for i in range(lo, hi, st):
                env[iv] = i
                _eval_index_ops(region["operations"], env, views, out, budget)
        elif op["regions"]:
            for region in op["regions"]:
                if _region_loads(region["operations"], views):
                    raise _NoEval()


def _region_loads(ops: list[dict[str, Any]], views: set[int]) -> bool:
    for op in ops:
        if op["name"] == "memref.load" and op["operands"] and op["operands"][0][0] in views:
            return True
        for region in op["regions"]:
            if _region_loads(region["operations"], views):
                return True
    return False


def _divisors_desc(n: int) -> list[int]:
    return sorted((d for d in range(1, n + 1) if n % d == 0), reverse=True)


def _keep_group_count(b_prefix: list[dict[str, Any]], b_for: dict[str, Any], b_col: dict[str, Any],
                      views: set[int], P: int, Q: int, rows: int | None) -> int:
    """The largest D dividing P and Q such that, in rows 0 (and 1), every load of ``views`` by
    consumer columns [KB*d, KB*d+KB) lies in [r*P, r*P + KA*d + KA)."""
    import math

    base_env: dict[int, int] = {}
    _eval_index_ops([op for op in b_prefix if op["name"] != "scf.for"], base_env, set(), [], [10**6])
    row_iv = b_for["regions"][0]["arguments"][0][0]
    row_ops = b_for["regions"][0]["operations"][:-2]
    col_iv = b_col["regions"][0]["arguments"][0][0]
    col_ops = b_col["regions"][0]["operations"]
    check_rows = [0] if rows is not None and rows <= 1 else [0, 1]
    # Per-column [min, max] of the intermediate indices, relative to the row's start r*P.
    spans: dict[int, list[tuple[int, int]]] = {}
    for r in check_rows:
        env = dict(base_env)
        env[row_iv] = r
        _eval_index_ops(row_ops, env, set(), [], [10**6])
        per_col: list[tuple[int, int]] = []
        budget = [50_000_000]
        for c in range(Q):
            env[col_iv] = c
            loads: list[int] = []
            _eval_index_ops(col_ops, dict(env), views, loads, budget)
            if loads:
                per_col.append((min(loads) - r * P, max(loads) - r * P))
            else:
                per_col.append((0, -1))
        spans[r] = per_col
    for D in _divisors_desc(math.gcd(P, Q)):
        KA, KB = P // D, Q // D
        ok = True
        for per_col in spans.values():
            for c, (lo, hi) in enumerate(per_col):
                if hi < lo:
                    continue
                d = c // KB
                if lo < 0 or hi >= KA * d + KA:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return D
    raise _refuse("no group count D places every intermediate load inside the producer's progress")


def _row_col_loops(for_op: dict[str, Any], what: str) -> dict[str, Any]:
    row_ops = for_op["regions"][0]["operations"]
    if len(row_ops) < 2 or row_ops[-1]["name"] != "scf.yield" or row_ops[-2]["name"] != "scf.for":
        raise _refuse(f"{what} row loop must end in a column loop")
    col = row_ops[-2]
    if len(col["operands"]) != 3 or col["results"]:
        raise _refuse(f"{what} column loop must not carry values")
    col_ops = col["regions"][0]["operations"]
    if not col_ops or col_ops[-1]["name"] != "scf.yield" or col_ops[-1]["operands"]:
        raise _refuse(f"{what} column body must end in an empty scf.yield")
    return col


def _synthesize_keep(
    producer: dict[str, Any],
    consumer: dict[str, Any],
    *,
    fused_symbol: str,
    a_args: list[dict[str, Any]] | None,
    b_args: list[dict[str, Any]] | None,
) -> dict[str, Any] | tuple[dict[str, Any], list[dict[str, Any]]]:
    if a_args is None or b_args is None:
        raise _refuse("keep mode needs a_args/b_args to link the intermediates")
    a_prefix, a_for = _find_single_flat_loop(producer, family=FAMILY)
    b_prefix, b_for = _find_single_flat_loop(consumer, family=FAMILY)
    a_col, a_stores, _a_index = _producer_stores(a_for)
    b_col = _row_col_loops(b_for, "consumer")

    a_param_ids = [pid for pid, _ty in producer["parameters"]]
    store_views = [st["operands"][1][0] for st in a_stores]
    if any(v not in a_param_ids for v in store_views):
        raise _refuse("producer stores must target parameters")
    keys = {
        _arg_key(a_args[a_param_ids.index(v)], producer["parameters"][a_param_ids.index(v)][1])
        for v in store_views
    }
    t_views = {pid for q, (pid, ty) in enumerate(consumer["parameters"]) if _arg_key(b_args[q], ty) in keys}
    if not t_views:
        raise _refuse("consumer reads none of the producer's intermediates")

    a_consts = _index_constants(a_prefix)
    b_consts = _index_constants(b_prefix)
    P = a_consts.get(a_col["operands"][1][0])
    Q = b_consts.get(b_col["operands"][1][0])
    if P is None or Q is None or P <= 0 or Q <= 0:
        raise _refuse("producer and consumer column counts must be index constants")
    rows = a_consts.get(a_for["operands"][1][0])
    D = _keep_group_count_safe(b_prefix, b_for, b_col, t_views, P, Q, rows)
    KA, KB = P // D, Q // D

    fused_params, fused_args, a_map, b_map, next_id = _build_param_maps(
        producer["parameters"], consumer["parameters"], a_args, b_args
    )
    site = [0]
    index_ty = a_for["regions"][0]["arguments"][0][1]

    def fresh() -> list[Any]:
        r = [next_id[0], copy.deepcopy(index_ty)]
        next_id[0] += 1
        return r

    def const(v: int, out: list[dict[str, Any]]) -> list[Any]:
        c = fresh()
        out.append(_op("arith.constant", [], [c], site, {"value": {"kind": "integer", "value": int(v), "type": "index"}}))
        return c

    fused_prefix = _clone_and_remap_ops(a_prefix, a_map, next_id, site)
    fused_prefix.extend(_clone_and_remap_ops(b_prefix, b_map, next_id, site))
    c_zero = const(0, fused_prefix)
    c_groups = const(D, fused_prefix)
    c_step = const(1, fused_prefix)

    row_operands = [[a_map[oid], ty] for oid, ty in a_for["operands"]]
    row_new = fresh()
    a_map[a_for["regions"][0]["arguments"][0][0]] = row_new[0]
    b_map[b_for["regions"][0]["arguments"][0][0]] = row_new[0]
    row_ops = _clone_and_remap_ops(a_for["regions"][0]["operations"][:-2], a_map, next_id, site)
    row_ops.extend(_clone_and_remap_ops(b_for["regions"][0]["operations"][:-2], b_map, next_id, site))

    d_new = fresh()
    group_ops: list[dict[str, Any]] = []
    c_ka = const(KA, group_ops)
    lo1 = fresh()
    group_ops.append(_op("arith.muli", [d_new, c_ka], [lo1], site))
    hi1 = fresh()
    group_ops.append(_op("arith.addi", [lo1, c_ka], [hi1], site))
    c_kb = const(KB, group_ops)
    lo2 = fresh()
    group_ops.append(_op("arith.muli", [d_new, c_kb], [lo2], site))
    hi2 = fresh()
    group_ops.append(_op("arith.addi", [lo2, c_kb], [hi2], site))
    c_one = const(1, group_ops)

    c_new = fresh()
    a_map[a_col["regions"][0]["arguments"][0][0]] = c_new[0]
    a_body = _clone_and_remap_ops(a_col["regions"][0]["operations"][:-1], a_map, next_id, site)
    a_body.append(_op("scf.yield", [], [], site))
    group_ops.append(_op("scf.for", [lo1, hi1, c_one], [], site, copy.deepcopy(a_col["attributes"]),
                         [{"arguments": [c_new], "operations": a_body}]))
    p_new = fresh()
    b_map[b_col["regions"][0]["arguments"][0][0]] = p_new[0]
    b_body = _clone_and_remap_ops(b_col["regions"][0]["operations"][:-1], b_map, next_id, site)
    b_body.append(_op("scf.yield", [], [], site))
    group_ops.append(_op("scf.for", [lo2, hi2, c_one], [], site, copy.deepcopy(b_col["attributes"]),
                         [{"arguments": [p_new], "operations": b_body}]))
    group_ops.append(_op("scf.yield", [], [], site))

    row_ops.append(_op("scf.for", [c_zero, c_groups, c_step], [], site, {},
                       [{"arguments": [d_new], "operations": group_ops}]))
    row_ops.append(_op("scf.yield", [], [], site))
    fused_row = _op("scf.for", row_operands, [], site, copy.deepcopy(a_for["attributes"]),
                    [{"arguments": [row_new], "operations": row_ops}])
    ret = _op("gpu.return", [], [], site)
    fused_ops = fused_prefix + [fused_row, ret]
    fused_params, fused_args, fused_ops = _prune_and_renumber_params(fused_params, fused_args, fused_ops)
    cand = {
        "schema": "kcert.normalized-source/v1",
        "gpu_symbol": producer.get("gpu_symbol", "device"),
        "kernel_symbol": fused_symbol,
        "parameters": fused_params,
        "body": {"arguments": fused_params, "operations": fused_ops},
        "declarations": {"gpu.kernel": {"kind": "unit"}},
        "text_binding": copy.deepcopy(producer.get("text_binding", {})),
    }
    return cand, fused_args


def _keep_group_count_safe(b_prefix, b_for, b_col, views, P, Q, rows) -> int:
    try:
        return _keep_group_count(b_prefix, b_for, b_col, views, P, Q, rows)
    except _NoEval:
        return 1
