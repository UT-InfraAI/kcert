"""Untrusted AST-level 1 -> K source-to-source expansion synthesizers.

Operates STRICTLY on KCert's normalized JSON AST (ZERO regexes on MLIR text).
Allocates strictly monotonic fresh InternalAlloc `alloc_id`s so `internal_alloc_ids`
remains `NoDup` across arbitrary `expand -> fuse -> prune_dead -> expand` sequences.
Every synthesized candidate is verified by the sealed Coq checker (`ProgramExpandCheck.v`).
"""
from __future__ import annotations

import copy
import struct
from typing import Any, Callable, Sequence

from kcert.diagnostics import Rejected


def _f32_bits(val: float) -> int:
    return struct.unpack("<I", struct.pack("<f", float(val)))[0]


def _next_internal_alloc_id(prog_ir: dict[str, Any]) -> int:
    """Strictly monotonic fresh alloc_id exceeding all existing internal buffers."""
    return max(
        (int(b["alloc_id"]) for b in prog_ir["buffers"] if b["kind"] == "internal"),
        default=-1,
    ) + 1


def _next_buffer_name(prog_ir: dict[str, Any], prefix: str) -> str:
    existing = {b["name"] for b in prog_ir["buffers"]}
    if prefix not in existing:
        return prefix
    i = 0
    while f"{prefix}_{i}" in existing:
        i += 1
    return f"{prefix}_{i}"


def _buf_extent(prog_ir: dict[str, Any], buf_idx: int) -> int:
    b = prog_ir["buffers"][buf_idx]
    return int(b["len"]) if b["kind"] == "subview" else int(b["extent"])


class _AstBuilder:
    """Pure normalized JSON AST builder (zero MLIR text / zero regex)."""

    def __init__(self, params: list[list[Any]]) -> None:
        self._params = [[i, ty] for i, ty in enumerate(params)]
        self._next_ssa = len(params)
        self._next_site = 0

    def param(self, idx: int) -> list[Any]:
        return list(self._params[idx])

    def fresh(self, ty: str) -> list[Any]:
        b = [self._next_ssa, ty]
        self._next_ssa += 1
        return b

    def _site(self) -> int:
        self._next_site += 1
        return self._next_site

    def op(
        self,
        name: str,
        operands: list[list[Any]],
        results: list[list[Any]],
        attributes: dict[str, Any] | None = None,
        regions: list[dict[str, Any]] | None = None,
    ) -> dict[str, Any]:
        return {
            "name": name,
            "operands": [list(x) for x in operands],
            "results": [list(x) for x in results],
            "attributes": copy.deepcopy(attributes) if attributes else {},
            "regions": regions if regions is not None else [],
            "site": self._site(),
        }

    def const_index(self, ops: list[dict[str, Any]], val: int) -> list[Any]:
        res = self.fresh("index")
        ops.append(
            self.op(
                "arith.constant",
                [],
                [res],
                {"value": {"kind": "integer", "value": int(val), "type": "index"}},
            )
        )
        return res

    def const_f32(self, ops: list[dict[str, Any]], val: float) -> list[Any]:
        res = self.fresh("f32")
        ops.append(
            self.op(
                "arith.constant",
                [],
                [res],
                {"value": {"kind": "floating", "raw": _f32_bits(val), "type": "f32"}},
            )
        )
        return res

    def bin(self, ops: list[dict[str, Any]], name: str, a: list[Any], b: list[Any], ty: str = "index") -> list[Any]:
        res = self.fresh(ty)
        ops.append(self.op(name, [a, b], [res]))
        return res

    def fma(self, ops: list[dict[str, Any]], a: list[Any], b: list[Any], c: list[Any]) -> list[Any]:
        res = self.fresh("f32")
        ops.append(self.op("math.fma", [a, b, c], [res]))
        return res

    def sqrt(self, ops: list[dict[str, Any]], a: list[Any]) -> list[Any]:
        res = self.fresh("f32")
        ops.append(self.op("math.sqrt", [a], [res]))
        return res

    def cmpi(self, ops: list[dict[str, Any]], pred: int, a: list[Any], b: list[Any]) -> list[Any]:
        res = self.fresh("i1")
        ops.append(
            self.op(
                "arith.cmpi",
                [a, b],
                [res],
                {"predicate": {"kind": "integer", "value": pred, "type": "i64"}},
            )
        )
        return res

    def cmpf(self, ops: list[dict[str, Any]], pred: int, a: list[Any], b: list[Any]) -> list[Any]:
        res = self.fresh("i1")
        ops.append(
            self.op(
                "arith.cmpf",
                [a, b],
                [res],
                {"predicate": {"kind": "floating_predicate", "value": pred}},
            )
        )
        return res

    def select(self, ops: list[dict[str, Any]], cond: list[Any], tval: list[Any], fval: list[Any], ty: str = "f32") -> list[Any]:
        res = self.fresh(ty)
        ops.append(self.op("arith.select", [cond, tval, fval], [res]))
        return res

    def load(self, ops: list[dict[str, Any]], mem: list[Any], idx: list[Any], elem: str = "f32") -> list[Any]:
        res = self.fresh(elem)
        ops.append(self.op("memref.load", [mem, idx], [res]))
        return res

    def store(self, ops: list[dict[str, Any]], val: list[Any], mem: list[Any], idx: list[Any]) -> None:
        ops.append(self.op("memref.store", [val, mem, idx], []))

    def scf_for(
        self,
        ops: list[dict[str, Any]],
        lo: list[Any],
        hi: list[Any],
        step: list[Any],
        body_fn: Callable[[list[Any], list[list[Any]], list[dict[str, Any]]], list[list[Any]]],
        *,
        iter_inits: list[list[Any]] | None = None,
        label: str | None = None,
    ) -> list[list[Any]]:
        inits = iter_inits or []
        iv = self.fresh("index")
        carries = [self.fresh(init[1]) for init in inits]
        body_ops: list[dict[str, Any]] = []
        yielded = body_fn(iv, carries, body_ops)
        body_ops.append(self.op("scf.yield", yielded, []))
        results = [self.fresh(init[1]) for init in inits]
        attrs = {"kcert.id": {"kind": "string", "value": label}} if label else {}
        ops.append(
            self.op(
                "scf.for",
                [lo, hi, step] + inits,
                results,
                attrs,
                [{"arguments": [iv] + carries, "operations": body_ops}],
            )
        )
        return results

    def build(self, symbol: str, ops: list[dict[str, Any]], template_norm: dict[str, Any]) -> dict[str, Any]:
        ops_with_ret = list(ops) + [self.op("gpu.return", [], [])]
        return {
            "schema": "kcert.normalized-source/v1",
            "gpu_symbol": "device",
            "kernel_symbol": symbol,
            "parameters": copy.deepcopy(self._params),
            "body": {"arguments": copy.deepcopy(self._params), "operations": ops_with_ret},
            "declarations": {
                "gpu.kernel": {"kind": "unit"},
                "known_grid_size": {"kind": "dimensions", "value": [1, 1, 1]},
                "known_block_size": {"kind": "dimensions", "value": [1, 1, 1]},
            },
            "text_binding": copy.deepcopy(template_norm["text_binding"]),
        }


# ---------------------------------------------------------------------------
# AST Geometry Inference Helpers (pure JSON AST, zero regex)
# ---------------------------------------------------------------------------

def _iter_ops(region: dict[str, Any]):
    for op in region.get("operations", []):
        yield op
        for sub in op.get("regions", []):
            yield from _iter_ops(sub)


def _index_consts_map(norm: dict[str, Any]) -> dict[int, int]:
    m: dict[int, int] = {}
    for op in _iter_ops(norm["body"]):
        if op["name"] == "arith.constant":
            v = op.get("attributes", {}).get("value", {})
            if v.get("kind") == "integer" and v.get("type") == "index" and op["results"]:
                m[int(op["results"][0][0])] = int(v["value"])
    return m


def _arg_const_or_upper(arg: dict[str, Any], contract: dict[str, Any] | None = None) -> int | None:
    if arg["kind"] != "index":
        return None
    if arg["index_kind"] == "const":
        return int(arg["value"])
    if contract is not None:
        p = int(arg["param"])
        for sc in contract.get("scalars", []):
            if int(sc["argument"]) == p:
                u = int(sc["upper"])
                return u * int(arg["stride"]) if arg["index_kind"] == "scaled" else u
    return None


def _resolve_loop_upper(
    ssa_id: int,
    norm: dict[str, Any],
    st_args: list[dict[str, Any]],
    consts: dict[int, int],
    contract: dict[str, Any] | None,
) -> int | None:
    if ssa_id in consts:
        return consts[ssa_id]
    for pos, (pid, _ty) in enumerate(norm["parameters"]):
        if int(pid) == ssa_id and pos < len(st_args):
            return _arg_const_or_upper(st_args[pos], contract)
    return None


def _find_nested_for_bounds(
    norm: dict[str, Any],
    st_args: list[dict[str, Any]],
    contract: dict[str, Any] | None,
) -> list[int | None]:
    consts = _index_consts_map(norm)
    bounds: list[int | None] = []
    cur_region = norm["body"]
    while True:
        found = None
        for op in cur_region.get("operations", []):
            if op["name"] == "scf.for":
                found = op
                break
        if found is None:
            break
        hi_ssa = int(found["operands"][1][0])
        bounds.append(_resolve_loop_upper(hi_ssa, norm, st_args, consts, contract))
        cur_region = found["regions"][0]
    return bounds


def _find_static_nested_for_bounds(norm: dict[str, Any]) -> list[tuple[int, int, int]] | None:
    """Extract a single nested chain of static-constant `scf.for` `(lo, hi, step)` triples.

    Returns `None` if any loop bound is dynamic (not an `arith.constant : index`), or if
    `scf.if`, `memref.dim`, or sibling `scf.for` loops are present.
    """
    def _walk(region: dict[str, Any], consts: dict[int, int]) -> list[tuple[int, int, int]] | None:
        local_consts = dict(consts)
        ops = region.get("operations", [])
        for idx, op in enumerate(ops):
            name = op["name"]
            if name == "arith.constant":
                v = op.get("attributes", {}).get("value", {})
                if v.get("kind") == "integer" and v.get("type") == "index" and op["results"]:
                    local_consts[int(op["results"][0][0])] = int(v["value"])
            elif name in ("scf.if", "memref.dim"):
                return None
            elif name == "scf.for":
                # Refuse sibling control flow after the loop.
                for tail_op in ops[idx + 1 :]:
                    if tail_op["name"] in ("scf.for", "scf.if", "memref.dim"):
                        return None
                lo_ssa = int(op["operands"][0][0])
                hi_ssa = int(op["operands"][1][0])
                st_ssa = int(op["operands"][2][0])
                if lo_ssa not in local_consts or hi_ssa not in local_consts or st_ssa not in local_consts:
                    return None
                body_region = op["regions"][0]
                inner_consts = dict(local_consts)
                for arg_ssa, _arg_ty in body_region.get("arguments", []):
                    inner_consts.pop(int(arg_ssa), None)
                inner = _walk(body_region, inner_consts)
                if inner is None:
                    return None
                return [(local_consts[lo_ssa], local_consts[hi_ssa], local_consts[st_ssa])] + inner
        return []

    return _walk(norm["body"], {})


def _stage_buf_args(stage_ir: dict[str, Any]) -> tuple[list[int], list[int]]:
    reads = [
        int(stage_ir["args"][p]["buf"])
        for p in stage_ir["reads"]
        if p < len(stage_ir["args"]) and stage_ir["args"][p]["kind"] == "buffer"
    ]
    writes = [
        int(stage_ir["args"][p]["buf"])
        for p in stage_ir["writes"]
        if p < len(stage_ir["args"]) and stage_ir["args"][p]["kind"] == "buffer"
    ]
    return reads, writes


# ---------------------------------------------------------------------------
# 1. split_k (1 -> 2: partials + reduce)
# ---------------------------------------------------------------------------

def synthesize_split_k(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    slices: int,
    names: Sequence[str] | None = None,
    body: str = "fma",
    transposed: bool = False,
    b_transposed: bool | None = None,
    m: int | None = None,
    n: int | None = None,
    k: int | None = None,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    slices = int(slices)
    if slices < 2:
        raise Rejected(
            f"split_k requires slices >= 2 (got {slices})",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "detail": f"slices={slices} < 2"},
        )
    norm = prog_ir["symbols"][stage_ir["symbol"]]
    non_memref = [ty for _pid, ty in norm.get("parameters", []) if not str(ty).startswith("memref<")]
    if non_memref:
        raise Rejected(
            f"split_k requires static loop bounds with no scalar parameters (found non-memref parameter types {non_memref})",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "split_k",
                "reason": "dynamic_bounds_unsupported",
            },
        )
    if len(norm.get("parameters", [])) != 3:
        raise Rejected(
            f"split_k expects a 3-memref GEMM stage (A, B, C), got {len(norm.get('parameters', []))} parameters",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "split_k",
                "reason": "unexpected_parameter_count",
            },
        )
    reads, writes = _stage_buf_args(stage_ir)
    if len(reads) < 2 or len(writes) < 1:
        raise Rejected(
            f"split_k expects a GEMM stage with >=2 read buffers and >=1 write buffer",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "split_k"},
        )
    buf_a, buf_b, buf_c = reads[0], reads[1], writes[0]
    ext_a = _buf_extent(prog_ir, buf_a)
    ext_b = _buf_extent(prog_ir, buf_b)
    ext_c = _buf_extent(prog_ir, buf_c)

    static_bounds = _find_static_nested_for_bounds(norm)
    if (
        static_bounds is None
        or len(static_bounds) != 3
        or any(lo != 0 or step != 1 for lo, _hi, step in static_bounds)
    ):
        raise Rejected(
            "split_k requires 3 nested scf.for loops with static constant bounds (0..m, 0..n, 0..k step 1); "
            "dynamic loop bounds are not supported",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "split_k",
                "reason": "dynamic_bounds_unsupported",
            },
        )
    s_m, s_n, s_k = static_bounds[0][1], static_bounds[1][1], static_bounds[2][1]
    if m is None:
        m = s_m
    if n is None:
        n = s_n
    if k is None:
        k = s_k
    m, n, k = int(m), int(n), int(k)
    if (m, n, k) != (s_m, s_n, s_k):
        raise Rejected(
            f"split_k requested dimensions ({m}, {n}, {k}) do not match static loop bounds ({s_m}, {s_n}, {s_k})",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "split_k",
                "reason": "loop_bound_mismatch",
            },
        )
    if k % slices != 0:
        raise Rejected(
            f"split_k requires slices ({slices}) to divide k ({k})",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "detail": f"k={k} not divisible by slices={slices}"},
        )
    if ext_a != m * k or ext_b != n * k or ext_c != m * n:
        raise Rejected(
            f"split_k memref extents ({ext_a}, {ext_b}, {ext_c}) do not match ({m*k}, {n*k}, {m*n})",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "split_k"},
        )

    # Detect whether B is indexed as B[col*K + kk] (transposed/Linear) or B[kk*N + col] (standard)
    if b_transposed is None:
        b_transposed = False
        consts = _index_consts_map(norm)
        # Check if B is multiplied by K (Linear) or N (standard) in inner loop
        b_param_ssa = None
        for pos, arg in enumerate(stage_ir["args"]):
            if arg["kind"] == "buffer" and int(arg["buf"]) == buf_b:
                b_param_ssa = int(norm["parameters"][pos][0])
                break
        if b_param_ssa is not None and m != n and k != n:
            for op in _iter_ops(norm["body"]):
                if op["name"] == "arith.muli":
                    for oid, _ in op["operands"]:
                        if consts.get(int(oid)) == k:
                            # Both A and B multiply by K -> likely B is [N, K]
                            pass
        # Default: inspect inner loop indexing of B via load operand producer
        b_transposed = _detect_b_transposed(norm, stage_ir["args"], buf_b, n, k)

    ks = k // slices
    ws_extent = slices * m * n
    alloc_id = _next_internal_alloc_id(prog_ir)
    ws_buf_idx = len(prog_ir["buffers"])
    ws_name = _next_buffer_name(prog_ir, f"{stage_ir['id']}_splitk_ws")
    new_buffers = [
        {"name": ws_name, "kind": "internal", "alloc_id": alloc_id, "elem": "f32", "extent": ws_extent}
    ]

    p_name = names[0] if (names and len(names) >= 1) else f"{stage_ir['id']}_partials"
    r_name = names[1] if (names and len(names) >= 2) else f"{stage_ir['id']}_reduce"

    # Stage 0: partials(A, B, W)
    # row in 0..slices*m, col in 0..n, kk in 0..ks
    b0 = _AstBuilder([f"memref<{ext_a}xf32>", f"memref<{ext_b}xf32>", f"memref<{ws_extent}xf32>"])
    ops0: list[dict[str, Any]] = []
    c0 = b0.const_index(ops0, 0)
    c1 = b0.const_index(ops0, 1)
    c_sm = b0.const_index(ops0, slices * m)
    c_m = b0.const_index(ops0, m)
    c_n = b0.const_index(ops0, n)
    c_k = b0.const_index(ops0, k)
    c_ks = b0.const_index(ops0, ks)
    f0 = b0.const_f32(ops0, 0.0)

    def p_row_body(row, _carries, rops):
        q = b0.bin(rops, "arith.divui", row, c_m)
        ar = b0.bin(rops, "arith.remui", row, c_m)
        k_off = b0.bin(rops, "arith.muli", q, c_ks)
        a_row = b0.bin(rops, "arith.muli", ar, c_k)
        a_base = b0.bin(rops, "arith.addi", a_row, k_off)
        w_base = b0.bin(rops, "arith.muli", row, c_n)

        def p_col_body(col, _cc, cops):
            def p_k_body(kk, kcarries, kops):
                a_idx = b0.bin(kops, "arith.addi", a_base, kk)
                if b_transposed:
                    b_row = b0.bin(kops, "arith.muli", col, c_k)
                    k_abs = b0.bin(kops, "arith.addi", k_off, kk)
                    b_idx = b0.bin(kops, "arith.addi", b_row, k_abs)
                else:
                    k_abs = b0.bin(kops, "arith.addi", k_off, kk)
                    b_row = b0.bin(kops, "arith.muli", k_abs, c_n)
                    b_idx = b0.bin(kops, "arith.addi", b_row, col)
                av = b0.load(kops, b0.param(0), a_idx)
                bv = b0.load(kops, b0.param(1), b_idx)
                nxt = b0.fma(kops, av, bv, kcarries[0])
                return [nxt]

            dot = b0.scf_for(cops, c0, c_ks, c1, p_k_body, iter_inits=[f0], label="k")[0]
            w_idx = b0.bin(cops, "arith.addi", w_base, col)
            b0.store(cops, dot, b0.param(2), w_idx)
            return []

        b0.scf_for(rops, c0, c_n, c1, p_col_body, label="col")
        return []

    b0.scf_for(ops0, c0, c_sm, c1, p_row_body, label="row")
    partials_norm = b0.build(p_name, ops0, norm)

    # Stage 1: reduce(W, C)
    b1 = _AstBuilder([f"memref<{ws_extent}xf32>", f"memref<{ext_c}xf32>"])
    ops1: list[dict[str, Any]] = []
    r_c0 = b1.const_index(ops1, 0)
    r_c1 = b1.const_index(ops1, 1)
    r_m = b1.const_index(ops1, m)
    r_n = b1.const_index(ops1, n)
    r_s = b1.const_index(ops1, slices)
    r_mn = b1.const_index(ops1, m * n)
    r_f0 = b1.const_f32(ops1, 0.0)

    def r_row_body(row, _carries, rops):
        c_base = b1.bin(rops, "arith.muli", row, r_n)

        def r_col_body(col, _cc, cops):
            off = b1.bin(cops, "arith.addi", c_base, col)

            def r_s_body(q, scarries, sops):
                q_off = b1.bin(sops, "arith.muli", q, r_mn)
                w_idx = b1.bin(sops, "arith.addi", q_off, off)
                wv = b1.load(sops, b1.param(0), w_idx)
                nxt = b1.bin(sops, "arith.addf", scarries[0], wv, "f32")
                return [nxt]

            total = b1.scf_for(cops, r_c0, r_s, r_c1, r_s_body, iter_inits=[r_f0], label="slice")[0]
            b1.store(cops, total, b1.param(1), off)
            return []

        b1.scf_for(rops, r_c0, r_n, r_c1, r_col_body, label="col")
        return []

    b1.scf_for(ops1, r_c0, r_m, r_c1, r_row_body, label="row")
    reduce_norm = b1.build(r_name, ops1, norm)

    candidates = [
        {
            "id": p_name,
            "symbol": p_name,
            "candidate": partials_norm,
            "args": [
                {"kind": "buffer", "buf": buf_a},
                {"kind": "buffer", "buf": buf_b},
                {"kind": "buffer", "buf": ws_buf_idx},
            ],
            "reads": [0, 1],
            "writes": [2],
        },
        {
            "id": r_name,
            "symbol": r_name,
            "candidate": reduce_norm,
            "args": [
                {"kind": "buffer", "buf": ws_buf_idx},
                {"kind": "buffer", "buf": buf_c},
            ],
            "reads": [0],
            "writes": [1],
        },
    ]
    checked_params = {"m": m, "n": n, "k": k, "slices": slices, "body": body, "transposed": bool(transposed)}
    return new_buffers, candidates, checked_params, "fp32-split-k/v1"


def _detect_b_transposed(
    norm: dict[str, Any],
    st_args: list[dict[str, Any]],
    buf_b: int,
    n: int,
    k: int,
) -> bool:
    """Detect B[col*K + kk] vs B[kk*N + col] from AST without regex."""
    b_ssa = None
    for pos, arg in enumerate(st_args):
        if arg["kind"] == "buffer" and int(arg["buf"]) == buf_b:
            b_ssa = int(norm["parameters"][pos][0])
            break
    if b_ssa is None:
        return False
    # Collect loop IVs at depth 0 (row), 1 (col), 2 (k)
    ivs: list[int] = []
    cur = norm["body"]
    for _ in range(3):
        found = next((op for op in cur["operations"] if op["name"] == "scf.for"), None)
        if found is None:
            break
        ivs.append(int(found["regions"][0]["arguments"][0][0]))
        cur = found["regions"][0]
    if len(ivs) < 3:
        return False
    col_iv, k_iv = ivs[1], ivs[2]
    # Trace definitions of each SSA id in inner region
    defs: dict[int, dict[str, Any]] = {}
    for op in _iter_ops(norm["body"]):
        for r in op["results"]:
            defs[int(r[0])] = op

    def uses_iv_in_mul(ssa: int, target_iv: int, depth: int = 4) -> bool:
        if depth <= 0 or ssa not in defs:
            return False
        op = defs[ssa]
        if op["name"] == "arith.muli":
            opnd_ids = [int(x[0]) for x in op["operands"]]
            if target_iv in opnd_ids:
                return True
        return any(uses_iv_in_mul(int(x[0]), target_iv, depth - 1) for x in op["operands"])

    for op in _iter_ops(norm["body"]):
        if op["name"] == "memref.load" and int(op["operands"][0][0]) == b_ssa:
            idx_ssa = int(op["operands"][1][0])
            if uses_iv_in_mul(idx_ssa, col_iv) and not uses_iv_in_mul(idx_ssa, k_iv):
                return True
    return False


# ---------------------------------------------------------------------------
# 2. nhwc_layout (1 -> 3 or 1 -> 4: NCHW -> NHWC/KRSC conv [+ NHWC->NCHW])
# ---------------------------------------------------------------------------

def _conv_out_dim(h: int, kh: int, stride: int, pad: int, dil: int) -> int:
    return (h + 2 * pad - dil * (kh - 1) - 1) // stride + 1


def synthesize_nhwc_layout(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    names: Sequence[str] | None = None,
    rounded: bool = False,
    keep_nhwc_output: bool = True,
    b: int | None = None,
    ic: int | None = None,
    oc: int | None = None,
    h: int | None = None,
    w: int | None = None,
    kh: int | None = None,
    kw: int | None = None,
    sh: int = 1,
    sw: int = 1,
    ph: int = 0,
    pw: int = 0,
    dh: int = 1,
    dw: int = 1,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reads, writes = _stage_buf_args(stage_ir)
    if len(reads) < 2 or len(writes) < 1:
        raise Rejected(
            "nhwc_layout expects a 2D Conv stage with >=2 read buffers (input, weight) and >=1 write buffer",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "nhwc_layout"},
        )
    buf_x, buf_w, buf_y = reads[0], reads[1], writes[0]
    ext_x = _buf_extent(prog_ir, buf_x)
    ext_w = _buf_extent(prog_ir, buf_w)
    ext_y = _buf_extent(prog_ir, buf_y)

    # Infer missing geometry from nested scf.for bounds if omitted: (b, oc, oh, ow, ic, kh, kw)
    loop_bounds = _find_nested_for_bounds(norm, stage_ir["args"], contract)
    if len(loop_bounds) >= 7:
        if b is None and loop_bounds[0]:
            b = loop_bounds[0]
        if oc is None and loop_bounds[1]:
            oc = loop_bounds[1]
        if ic is None and loop_bounds[4]:
            ic = loop_bounds[4]
        if kh is None and loop_bounds[5]:
            kh = loop_bounds[5]
        if kw is None and loop_bounds[6]:
            kw = loop_bounds[6]
    if any(v is None for v in (b, ic, oc, h, w, kh, kw)):
        raise Rejected(
            "nhwc_layout requires conv geometry (b, ic, oc, h, w, kh, kw)",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "family": "nhwc_layout"},
        )
    b, ic, oc, h, w, kh, kw = int(b), int(ic), int(oc), int(h), int(w), int(kh), int(kw)
    sh, sw, ph, pw, dh, dw = int(sh), int(sw), int(ph), int(pw), int(dh), int(dw)
    oh = _conv_out_dim(h, kh, sh, ph, dh)
    ow = _conv_out_dim(w, kw, sw, pw, dw)
    if ext_x != b * ic * h * w or ext_w != oc * ic * kh * kw or ext_y != b * oc * oh * ow:
        raise Rejected(
            f"nhwc_layout memref extents ({ext_x}, {ext_w}, {ext_y}) do not match ({b*ic*h*w}, {oc*ic*kh*kw}, {b*oc*oh*ow})",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "nhwc_layout"},
        )

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    x_nhwc_buf = base_buf
    w_krsc_buf = base_buf + 1
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_x_nhwc"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_x},
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_w_krsc"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_w},
    ]
    y_nhwc_buf = base_buf + 2 if keep_nhwc_output else buf_y
    if keep_nhwc_output:
        new_buffers.append(
            {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_y_nhwc"), "kind": "internal", "alloc_id": aid0 + 2, "elem": "f32", "extent": ext_y}
        )

    default_names = (
        [f"{stage_ir['id']}_x_nhwc", f"{stage_ir['id']}_w_krsc", f"{stage_ir['id']}_conv_nhwc", f"{stage_ir['id']}_y_nchw"]
        if keep_nhwc_output
        else [f"{stage_ir['id']}_x_nhwc", f"{stage_ir['id']}_w_krsc", f"{stage_ir['id']}_conv_nhwc"]
    )
    stage_names = list(names) if names else default_names
    if len(stage_names) != len(default_names):
        raise Rejected(
            f"nhwc_layout expects {len(default_names)} stage names, got {len(stage_names)}",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "family": "nhwc_layout"},
        )

    # Stage 0: NCHW -> NHWC flat transpose
    bx = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_x}xf32>"])
    opsx: list[dict[str, Any]] = []
    c0, c1, c_nx = bx.const_index(opsx, 0), bx.const_index(opsx, 1), bx.const_index(opsx, ext_x)
    c_ic, c_h, c_w = bx.const_index(opsx, ic), bx.const_index(opsx, h), bx.const_index(opsx, w)

    def x_body(i, _c, bops):
        ci = bx.bin(bops, "arith.remui", i, c_ic)
        t1 = bx.bin(bops, "arith.divui", i, c_ic)
        wi = bx.bin(bops, "arith.remui", t1, c_w)
        t2 = bx.bin(bops, "arith.divui", t1, c_w)
        hi = bx.bin(bops, "arith.remui", t2, c_h)
        bi = bx.bin(bops, "arith.divui", t2, c_h)
        bc = bx.bin(bops, "arith.addi", bx.bin(bops, "arith.muli", bi, c_ic), ci)
        bch = bx.bin(bops, "arith.addi", bx.bin(bops, "arith.muli", bc, c_h), hi)
        src = bx.bin(bops, "arith.addi", bx.bin(bops, "arith.muli", bch, c_w), wi)
        v = bx.load(bops, bx.param(0), src)
        bx.store(bops, v, bx.param(1), i)
        return []

    bx.scf_for(opsx, c0, c_nx, c1, x_body, label="outer")
    x_norm = bx.build(stage_names[0], opsx, norm)

    # Stage 1: OIHW -> KRSC flat transpose
    bw = _AstBuilder([f"memref<{ext_w}xf32>", f"memref<{ext_w}xf32>"])
    opsw: list[dict[str, Any]] = []
    w0, w1, w_nw = bw.const_index(opsw, 0), bw.const_index(opsw, 1), bw.const_index(opsw, ext_w)
    w_ic, w_kh, w_kw = bw.const_index(opsw, ic), bw.const_index(opsw, kh), bw.const_index(opsw, kw)

    def w_body(i, _c, bops):
        ci = bw.bin(bops, "arith.remui", i, w_ic)
        t1 = bw.bin(bops, "arith.divui", i, w_ic)
        kwi = bw.bin(bops, "arith.remui", t1, w_kw)
        t2 = bw.bin(bops, "arith.divui", t1, w_kw)
        khi = bw.bin(bops, "arith.remui", t2, w_kh)
        oi = bw.bin(bops, "arith.divui", t2, w_kh)
        oic = bw.bin(bops, "arith.addi", bw.bin(bops, "arith.muli", oi, w_ic), ci)
        oikh = bw.bin(bops, "arith.addi", bw.bin(bops, "arith.muli", oic, w_kh), khi)
        src = bw.bin(bops, "arith.addi", bw.bin(bops, "arith.muli", oikh, w_kw), kwi)
        v = bw.load(bops, bw.param(0), src)
        bw.store(bops, v, bw.param(1), i)
        return []

    bw.scf_for(opsw, w0, w_nw, w1, w_body, label="outer")
    w_norm = bw.build(stage_names[1], opsw, norm)

    # Stage 2: NHWC conv (writes NHWC if keep_nhwc_output else NCHW)
    bc = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_w}xf32>", f"memref<{ext_y}xf32>"])
    opsc: list[dict[str, Any]] = []
    cc0, cc1 = bc.const_index(opsc, 0), bc.const_index(opsc, 1)
    c_b, c_oc, c_oh, c_ow = bc.const_index(opsc, b), bc.const_index(opsc, oc), bc.const_index(opsc, oh), bc.const_index(opsc, ow)
    c_h2, c_w2, c_ic2 = bc.const_index(opsc, h), bc.const_index(opsc, w), bc.const_index(opsc, ic)
    c_kh2, c_kw2 = bc.const_index(opsc, kh), bc.const_index(opsc, kw)
    c_sh, c_sw, c_dh, c_dw = bc.const_index(opsc, sh), bc.const_index(opsc, sw), bc.const_index(opsc, dh), bc.const_index(opsc, dw)
    c_ph, c_pw = bc.const_index(opsc, ph), bc.const_index(opsc, pw)
    c_h_pad, c_w_pad = bc.const_index(opsc, h + ph), bc.const_index(opsc, w + pw)
    c_h_wrap, c_w_wrap = bc.const_index(opsc, h - (ph % h if h else 0)), bc.const_index(opsc, w - (pw % w if w else 0))
    cf0 = bc.const_f32(opsc, 0.0)
    c_out_rows = bc.const_index(opsc, b * oh * ow)

    def conv_row(row, _c, rops):
        ow_i = bc.bin(rops, "arith.remui", row, c_ow)
        t1 = bc.bin(rops, "arith.divui", row, c_ow)
        oh_i = bc.bin(rops, "arith.remui", t1, c_oh)
        bi = bc.bin(rops, "arith.divui", t1, c_oh)

        def conv_col(o, _c2, cops):
            def kh_loop(r, acc_r, krops):
                def kw_loop(s, acc_s, ksops):
                    ih_p = bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", oh_i, c_sh), bc.bin(ksops, "arith.muli", r, c_dh))
                    iw_p = bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", ow_i, c_sw), bc.bin(ksops, "arith.muli", s, c_dw))
                    in_h = bc.bin(ksops, "arith.andi", bc.cmpi(ksops, 9, ih_p, c_ph), bc.cmpi(ksops, 6, ih_p, c_h_pad), "i1")
                    in_w = bc.bin(ksops, "arith.andi", bc.cmpi(ksops, 9, iw_p, c_pw), bc.cmpi(ksops, 6, iw_p, c_w_pad), "i1")
                    inside = bc.bin(ksops, "arith.andi", in_h, in_w, "i1")
                    ih_safe = bc.bin(ksops, "arith.remui", bc.bin(ksops, "arith.addi", ih_p, c_h_wrap), c_h2)
                    iw_safe = bc.bin(ksops, "arith.remui", bc.bin(ksops, "arith.addi", iw_p, c_w_wrap), c_w2)
                    x_spatial = bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", bi, c_h2), ih_safe), c_w2), iw_safe)
                    x_base = bc.bin(ksops, "arith.muli", x_spatial, c_ic2)
                    w_spatial = bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", bc.bin(ksops, "arith.addi", bc.bin(ksops, "arith.muli", o, c_kh2), r), c_kw2), s)
                    w_base = bc.bin(ksops, "arith.muli", w_spatial, c_ic2)

                    def ic_loop(ci, acc_c, icops):
                        xv_raw = bc.load(icops, bc.param(0), bc.bin(icops, "arith.addi", x_base, ci))
                        xv = bc.select(icops, inside, xv_raw, cf0)
                        wv = bc.load(icops, bc.param(1), bc.bin(icops, "arith.addi", w_base, ci))
                        return [bc.fma(icops, xv, wv, acc_c[0])]

                    return bc.scf_for(ksops, cc0, c_ic2, cc1, ic_loop, iter_inits=acc_s, label="ic")

                return bc.scf_for(krops, cc0, c_kw2, cc1, kw_loop, iter_inits=acc_r, label="kw")

            res = bc.scf_for(cops, cc0, c_kh2, cc1, kh_loop, iter_inits=[cf0], label="kh")[0]
            if keep_nhwc_output:
                dst = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", row, c_oc), o)
            else:
                bo = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", bi, c_oc), o)
                boh = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", bo, c_oh), oh_i)
                dst = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", boh, c_ow), ow_i)
            bc.store(cops, res, bc.param(2), dst)
            return []

        bc.scf_for(rops, cc0, c_oc, cc1, conv_col, label="col")
        return []

    bc.scf_for(opsc, cc0, c_out_rows, cc1, conv_row, label="row")
    conv_norm = bc.build(stage_names[2], opsc, norm)

    candidates = [
        {
            "id": stage_names[0],
            "symbol": stage_names[0],
            "candidate": x_norm,
            "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": x_nhwc_buf}],
            "reads": [0],
            "writes": [1],
        },
        {
            "id": stage_names[1],
            "symbol": stage_names[1],
            "candidate": w_norm,
            "args": [{"kind": "buffer", "buf": buf_w}, {"kind": "buffer", "buf": w_krsc_buf}],
            "reads": [0],
            "writes": [1],
        },
        {
            "id": stage_names[2],
            "symbol": stage_names[2],
            "candidate": conv_norm,
            "args": [
                {"kind": "buffer", "buf": x_nhwc_buf},
                {"kind": "buffer", "buf": w_krsc_buf},
                {"kind": "buffer", "buf": y_nhwc_buf},
            ],
            "reads": [0, 1],
            "writes": [2],
        },
    ]

    if keep_nhwc_output:
        # Stage 3: NHWC -> NCHW flat transpose (fusible with downstream activation via s.fuse!)
        by = _AstBuilder([f"memref<{ext_y}xf32>", f"memref<{ext_y}xf32>"])
        opsy: list[dict[str, Any]] = []
        y0, y1, y_ny = by.const_index(opsy, 0), by.const_index(opsy, 1), by.const_index(opsy, ext_y)
        y_oc, y_oh, y_ow = by.const_index(opsy, oc), by.const_index(opsy, oh), by.const_index(opsy, ow)

        def y_body(i, _c, bops):
            owi = by.bin(bops, "arith.remui", i, y_ow)
            t1 = by.bin(bops, "arith.divui", i, y_ow)
            ohi = by.bin(bops, "arith.remui", t1, y_oh)
            t2 = by.bin(bops, "arith.divui", t1, y_oh)
            oi = by.bin(bops, "arith.remui", t2, y_oc)
            bi = by.bin(bops, "arith.divui", t2, y_oc)
            bh = by.bin(bops, "arith.addi", by.bin(bops, "arith.muli", bi, y_oh), ohi)
            bhw = by.bin(bops, "arith.addi", by.bin(bops, "arith.muli", bh, y_ow), owi)
            src = by.bin(bops, "arith.addi", by.bin(bops, "arith.muli", bhw, y_oc), oi)
            v = by.load(bops, by.param(0), src)
            by.store(bops, v, by.param(1), i)
            return []

        by.scf_for(opsy, y0, y_ny, y1, y_body, label="outer")
        y_norm = by.build(stage_names[3], opsy, norm)
        candidates.append(
            {
                "id": stage_names[3],
                "symbol": stage_names[3],
                "candidate": y_norm,
                "args": [{"kind": "buffer", "buf": y_nhwc_buf}, {"kind": "buffer", "buf": buf_y}],
                "reads": [0],
                "writes": [1],
            }
        )

    checked_params = {
        "b": b, "ic": ic, "oc": oc, "h": h, "w": w,
        "kh": kh, "kw": kw, "oh": oh, "ow": ow,
        "rounded": bool(rounded), "keep_nhwc_output": bool(keep_nhwc_output),
    }
    default_pol = "exact" if ic == 1 else "fp32-reassociated-conv/v1"
    return new_buffers, candidates, checked_params, default_pol


# ---------------------------------------------------------------------------
# 3. bn_split_stats (1 -> 2..5: channel-split BatchNorm stats)
# ---------------------------------------------------------------------------

def synthesize_bn_split_stats(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    split: int,
    moments: str = "two_pass",
    chunking: str = "contiguous",
    fused_update: bool = False,
    names: Sequence[str] | None = None,
    c: int | None = None,
    d: int | None = None,
    eps: float = 1e-5,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    split = int(split)
    if split < 2:
        raise Rejected(
            f"bn_split_stats requires split >= 2 (got {split})",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "detail": f"split={split} < 2"},
        )
    if moments not in ("two_pass", "shifted"):
        raise Rejected(f"Unknown bn_split_stats moments={moments!r}", code="invalid_params")
    if chunking not in ("contiguous", "strided"):
        raise Rejected(f"Unknown bn_split_stats chunking={chunking!r}", code="invalid_params")

    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reads, writes = _stage_buf_args(stage_ir)
    if len(reads) < 1 or len(writes) < 2:
        raise Rejected(
            "bn_split_stats expects a BatchNorm stats stage reading x and writing (save_mean, save_invstd)",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "bn_split_stats"},
        )
    buf_x = reads[0]
    buf_mean, buf_invstd = writes[0], writes[1]
    ext_x = _buf_extent(prog_ir, buf_x)
    ext_c = _buf_extent(prog_ir, buf_mean)
    if c is None:
        c = ext_c
    if d is None and ext_x % int(c) == 0:
        d = ext_x // int(c)
    if c is None or d is None or int(d) % split != 0:
        raise Rejected(
            f"bn_split_stats requires split ({split}) to divide spatial count d ({d})",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "family": "bn_split_stats"},
        )
    c, d = int(c), int(d)
    chunk_len = d // split
    ext_part = c * split

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    part_buf = base_buf
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_bn_part"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_part}
    ]
    part2_buf = base_buf + 1
    mean_tmp_buf = base_buf + 1
    if moments == "shifted":
        new_buffers.append(
            {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_bn_part2"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_part}
        )
    else:
        new_buffers.append(
            {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_bn_mean_tmp"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": c}
        )

    def _chunk_addr(builder: _AstBuilder, ops: list[dict[str, Any]], ch, s_idx, i_idx, c_c, c_d, c_s, c_l):
        if chunking == "contiguous":
            d_idx = builder.bin(ops, "arith.addi", builder.bin(ops, "arith.muli", s_idx, c_l), i_idx)
        else:
            d_idx = builder.bin(ops, "arith.addi", builder.bin(ops, "arith.muli", i_idx, c_s), s_idx)
        # Assume flattened [C, D] or [N, C, H, W] (here flattened channel-major [C * D] matching C*D)
        return builder.bin(ops, "arith.addi", builder.bin(ops, "arith.muli", ch, c_d), d_idx)

    candidates: list[dict[str, Any]] = []
    if moments == "two_pass":
        default_names = [
            f"{stage_ir['id']}_partial_sum",
            f"{stage_ir['id']}_reduce_mean",
            f"{stage_ir['id']}_partial_var",
            f"{stage_ir['id']}_reduce_invstd",
        ]
        snames = list(names) if names else default_names
        if len(snames) != 4:
            raise Rejected(f"bn_split_stats two_pass expects 4 stage names, got {len(snames)}", code="invalid_params")

        # 0. partial_sum(x, part)
        b0 = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_part}xf32>"])
        o0: list[dict[str, Any]] = []
        z0, u0 = b0.const_index(o0, 0), b0.const_index(o0, 1)
        cc, cd, cs, cl, ccs = b0.const_index(o0, c), b0.const_index(o0, d), b0.const_index(o0, split), b0.const_index(o0, chunk_len), b0.const_index(o0, ext_part)
        f0 = b0.const_f32(o0, 0.0)

        def ps_body(idx, _c, pops):
            ch = b0.bin(pops, "arith.divui", idx, cs)
            si = b0.bin(pops, "arith.remui", idx, cs)

            def inner(i, acc, iops):
                addr = _chunk_addr(b0, iops, ch, si, i, cc, cd, cs, cl)
                xv = b0.load(iops, b0.param(0), addr)
                return [b0.bin(iops, "arith.addf", acc[0], xv, "f32")]

            tot = b0.scf_for(pops, z0, cl, u0, inner, iter_inits=[f0], label="inner")[0]
            b0.store(pops, tot, b0.param(1), idx)
            return []

        b0.scf_for(o0, z0, ccs, u0, ps_body, label="outer")
        candidates.append({
            "id": snames[0], "symbol": snames[0], "candidate": b0.build(snames[0], o0, norm),
            "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": part_buf}],
            "reads": [0], "writes": [1],
        })

        # 1. reduce_mean(part, mean, mean_tmp)
        b1 = _AstBuilder([f"memref<{ext_part}xf32>", f"memref<{c}xf32>", f"memref<{c}xf32>"])
        o1: list[dict[str, Any]] = []
        z1, u1 = b1.const_index(o1, 0), b1.const_index(o1, 1)
        c1, s1 = b1.const_index(o1, c), b1.const_index(o1, split)
        f1, fd = b1.const_f32(o1, 0.0), b1.const_f32(o1, float(d))

        def rm_body(ch, _c, pops):
            base = b1.bin(pops, "arith.muli", ch, s1)

            def inner(si, acc, iops):
                pv = b1.load(iops, b1.param(0), b1.bin(iops, "arith.addi", base, si))
                return [b1.bin(iops, "arith.addf", acc[0], pv, "f32")]

            tot = b1.scf_for(pops, z1, s1, u1, inner, iter_inits=[f1], label="inner")[0]
            mn = b1.bin(pops, "arith.divf", tot, fd, "f32")
            b1.store(pops, mn, b1.param(1), ch)
            b1.store(pops, mn, b1.param(2), ch)
            return []

        b1.scf_for(o1, z1, c1, u1, rm_body, label="outer")
        candidates.append({
            "id": snames[1], "symbol": snames[1], "candidate": b1.build(snames[1], o1, norm),
            "args": [{"kind": "buffer", "buf": part_buf}, {"kind": "buffer", "buf": buf_mean}, {"kind": "buffer", "buf": mean_tmp_buf}],
            "reads": [0], "writes": [1, 2],
        })

        # 2. partial_var(x, mean_tmp, part)
        b2 = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{c}xf32>", f"memref<{ext_part}xf32>"])
        o2: list[dict[str, Any]] = []
        z2, u2 = b2.const_index(o2, 0), b2.const_index(o2, 1)
        cc2, cd2, cs2, cl2, ccs2 = b2.const_index(o2, c), b2.const_index(o2, d), b2.const_index(o2, split), b2.const_index(o2, chunk_len), b2.const_index(o2, ext_part)
        f2 = b2.const_f32(o2, 0.0)

        def pv_body(idx, _c, pops):
            ch = b2.bin(pops, "arith.divui", idx, cs2)
            si = b2.bin(pops, "arith.remui", idx, cs2)
            mn = b2.load(pops, b2.param(1), ch)

            def inner(i, acc, iops):
                addr = _chunk_addr(b2, iops, ch, si, i, cc2, cd2, cs2, cl2)
                xv = b2.load(iops, b2.param(0), addr)
                diff = b2.bin(iops, "arith.subf", xv, mn, "f32")
                return [b2.fma(iops, diff, diff, acc[0])]

            tot = b2.scf_for(pops, z2, cl2, u2, inner, iter_inits=[f2], label="inner")[0]
            b2.store(pops, tot, b2.param(2), idx)
            return []

        b2.scf_for(o2, z2, ccs2, u2, pv_body, label="outer")
        candidates.append({
            "id": snames[2], "symbol": snames[2], "candidate": b2.build(snames[2], o2, norm),
            "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": mean_tmp_buf}, {"kind": "buffer", "buf": part_buf}],
            "reads": [0, 1], "writes": [2],
        })

        # 3. reduce_invstd(part, invstd)
        b3 = _AstBuilder([f"memref<{ext_part}xf32>", f"memref<{c}xf32>"])
        o3: list[dict[str, Any]] = []
        z3, u3 = b3.const_index(o3, 0), b3.const_index(o3, 1)
        c3, s3 = b3.const_index(o3, c), b3.const_index(o3, split)
        f3, f1_3, fd3, feps = b3.const_f32(o3, 0.0), b3.const_f32(o3, 1.0), b3.const_f32(o3, float(d)), b3.const_f32(o3, float(eps))

        def ri_body(ch, _c, pops):
            base = b3.bin(pops, "arith.muli", ch, s3)

            def inner(si, acc, iops):
                pv = b3.load(iops, b3.param(0), b3.bin(iops, "arith.addi", base, si))
                return [b3.bin(iops, "arith.addf", acc[0], pv, "f32")]

            tot = b3.scf_for(pops, z3, s3, u3, inner, iter_inits=[f3], label="inner")[0]
            var = b3.bin(pops, "arith.divf", tot, fd3, "f32")
            denom = b3.sqrt(pops, b3.bin(pops, "arith.addf", var, feps, "f32"))
            invstd = b3.bin(pops, "arith.divf", f1_3, denom, "f32")
            b3.store(pops, invstd, b3.param(1), ch)
            return []

        b3.scf_for(o3, z3, c3, u3, ri_body, label="outer")
        candidates.append({
            "id": snames[3], "symbol": snames[3], "candidate": b3.build(snames[3], o3, norm),
            "args": [{"kind": "buffer", "buf": part_buf}, {"kind": "buffer", "buf": buf_invstd}],
            "reads": [0], "writes": [1],
        })
    else:
        # shifted one-pass (2 stages: partial_shifted, reduce_shifted)
        default_names = [f"{stage_ir['id']}_partial_shifted", f"{stage_ir['id']}_reduce_shifted"]
        snames = list(names) if names else default_names
        if len(snames) != 2:
            raise Rejected(f"bn_split_stats shifted expects 2 stage names, got {len(snames)}", code="invalid_params")

        b0 = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_part}xf32>", f"memref<{ext_part}xf32>"])
        o0: list[dict[str, Any]] = []
        z0, u0 = b0.const_index(o0, 0), b0.const_index(o0, 1)
        cc, cd, cs, cl, ccs = b0.const_index(o0, c), b0.const_index(o0, d), b0.const_index(o0, split), b0.const_index(o0, chunk_len), b0.const_index(o0, ext_part)
        f0 = b0.const_f32(o0, 0.0)

        def sh_body(idx, _c, pops):
            ch = b0.bin(pops, "arith.divui", idx, cs)
            si = b0.bin(pops, "arith.remui", idx, cs)
            anchor = b0.load(pops, b0.param(0), b0.bin(pops, "arith.muli", ch, cd))

            def inner(i, acc, iops):
                addr = _chunk_addr(b0, iops, ch, si, i, cc, cd, cs, cl)
                xv = b0.load(iops, b0.param(0), addr)
                df = b0.bin(iops, "arith.subf", xv, anchor, "f32")
                return [b0.bin(iops, "arith.addf", acc[0], df, "f32"), b0.fma(iops, df, df, acc[1])]

            t1, t2 = b0.scf_for(pops, z0, cl, u0, inner, iter_inits=[f0, f0], label="inner")
            b0.store(pops, t1, b0.param(1), idx)
            b0.store(pops, t2, b0.param(2), idx)
            return []

        b0.scf_for(o0, z0, ccs, u0, sh_body, label="outer")
        candidates.append({
            "id": snames[0], "symbol": snames[0], "candidate": b0.build(snames[0], o0, norm),
            "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": part_buf}, {"kind": "buffer", "buf": part2_buf}],
            "reads": [0], "writes": [1, 2],
        })

        b1 = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_part}xf32>", f"memref<{ext_part}xf32>", f"memref<{c}xf32>", f"memref<{c}xf32>"])
        o1: list[dict[str, Any]] = []
        z1, u1 = b1.const_index(o1, 0), b1.const_index(o1, 1)
        c1, d1, s1 = b1.const_index(o1, c), b1.const_index(o1, d), b1.const_index(o1, split)
        f0_1, f1_1, fd1, feps1 = b1.const_f32(o1, 0.0), b1.const_f32(o1, 1.0), b1.const_f32(o1, float(d)), b1.const_f32(o1, float(eps))

        def rsh_body(ch, _c, pops):
            anchor = b1.load(pops, b1.param(0), b1.bin(pops, "arith.muli", ch, d1))
            base = b1.bin(pops, "arith.muli", ch, s1)

            def inner(si, acc, iops):
                pidx = b1.bin(iops, "arith.addi", base, si)
                v1 = b1.load(iops, b1.param(1), pidx)
                v2 = b1.load(iops, b1.param(2), pidx)
                return [b1.bin(iops, "arith.addf", acc[0], v1, "f32"), b1.bin(iops, "arith.addf", acc[1], v2, "f32")]

            s_t1, s_t2 = b1.scf_for(pops, z1, s1, u1, inner, iter_inits=[f0_1, f0_1], label="inner")
            m1 = b1.bin(pops, "arith.divf", s_t1, fd1, "f32")
            mean = b1.bin(pops, "arith.addf", anchor, m1, "f32")
            raw_var = b1.bin(pops, "arith.subf", b1.bin(pops, "arith.divf", s_t2, fd1, "f32"), b1.bin(pops, "arith.mulf", m1, m1, "f32"), "f32")
            pos_var = b1.select(pops, b1.cmpf(pops, 5, raw_var, f0_1), f0_1, raw_var)
            invstd = b1.bin(pops, "arith.divf", f1_1, b1.sqrt(pops, b1.bin(pops, "arith.addf", pos_var, feps1, "f32")), "f32")
            b1.store(pops, mean, b1.param(3), ch)
            b1.store(pops, invstd, b1.param(4), ch)
            return []

        b1.scf_for(o1, z1, c1, u1, rsh_body, label="outer")
        candidates.append({
            "id": snames[1], "symbol": snames[1], "candidate": b1.build(snames[1], o1, norm),
            "args": [
                {"kind": "buffer", "buf": buf_x},
                {"kind": "buffer", "buf": part_buf},
                {"kind": "buffer", "buf": part2_buf},
                {"kind": "buffer", "buf": buf_mean},
                {"kind": "buffer", "buf": buf_invstd},
            ],
            "reads": [0, 1, 2], "writes": [3, 4],
        })

    checked_params = {"c": c, "d": d, "split": split, "moments": moments, "chunking": chunking, "fused_update": bool(fused_update)}
    return new_buffers, candidates, checked_params, "fp32-reassociated-stats/v1"


# ---------------------------------------------------------------------------
# 4. space_to_depth (1 -> 3: strided conv -> stride-1 unpadded conv)
# ---------------------------------------------------------------------------

def synthesize_space_to_depth(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    names: Sequence[str] | None = None,
    b: int,
    ic: int,
    oc: int,
    h: int,
    w: int,
    kh: int,
    kw: int,
    s: int = 2,
    ph: int = 0,
    pw: int = 0,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    b, ic, oc, h, w, kh, kw, s, ph, pw = (int(x) for x in (b, ic, oc, h, w, kh, kw, s, ph, pw))
    if s < 2:
        raise Rejected(f"space_to_depth requires stride s >= 2 (got {s})", code="invalid_params")
    oh = _conv_out_dim(h, kh, s, ph, 1)
    ow = _conv_out_dim(w, kw, s, pw, 1)
    h2 = (h + 2 * ph + s - 1) // s
    w2 = (w + 2 * pw + s - 1) // s
    kh2 = (kh + s - 1) // s
    kw2 = (kw + s - 1) // s
    if (h2 - kh2 + 1, w2 - kw2 + 1) != (oh, ow):
        raise Rejected(
            f"space_to_depth output mismatch: regrouped ({h2-kh2+1}, {w2-kw2+1}) != ({oh}, {ow})",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "space_to_depth"},
        )

    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reads, writes = _stage_buf_args(stage_ir)
    if len(reads) < 2 or len(writes) < 1:
        raise Rejected("space_to_depth expects a 2D Conv stage", code="template_refused")
    buf_x, buf_w, buf_y = reads[0], reads[1], writes[0]
    ext_x, ext_w, ext_y = _buf_extent(prog_ir, buf_x), _buf_extent(prog_ir, buf_w), _buf_extent(prog_ir, buf_y)
    ic2 = ic * s * s
    ext_x2 = b * ic2 * h2 * w2
    ext_w2 = oc * ic2 * kh2 * kw2

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    x2_buf, w2_buf = base_buf, base_buf + 1
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_s2d_x"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_x2},
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_s2d_w"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_w2},
    ]
    default_names = [f"{stage_ir['id']}_s2d_input", f"{stage_ir['id']}_s2d_weight", f"{stage_ir['id']}_conv_s1"]
    snames = list(names) if names else default_names
    if len(snames) != 3:
        raise Rejected(f"space_to_depth expects 3 stage names, got {len(snames)}", code="invalid_params")

    # Stage 0: s2d_input
    bx = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_x2}xf32>"])
    ox: list[dict[str, Any]] = []
    c0, c1, c_nx2 = bx.const_index(ox, 0), bx.const_index(ox, 1), bx.const_index(ox, ext_x2)
    c_w2, c_h2, c_s = bx.const_index(ox, w2), bx.const_index(ox, h2), bx.const_index(ox, s)
    c_h, c_w, c_hw = bx.const_index(ox, h), bx.const_index(ox, w), bx.const_index(ox, h * w)
    c_ph, c_pw, c_hp, c_wp = bx.const_index(ox, ph), bx.const_index(ox, pw), bx.const_index(ox, h + ph), bx.const_index(ox, w + pw)
    c_hwrap, c_wwrap = bx.const_index(ox, h - (ph % h)), bx.const_index(ox, w - (pw % w))
    f0 = bx.const_f32(ox, 0.0)

    def x2_body(i, _c, pops):
        j = bx.bin(pops, "arith.remui", i, c_w2)
        r1 = bx.bin(pops, "arith.divui", i, c_w2)
        ii = bx.bin(pops, "arith.remui", r1, c_h2)
        r2 = bx.bin(pops, "arith.divui", r1, c_h2)
        pw_i = bx.bin(pops, "arith.remui", r2, c_s)
        r3 = bx.bin(pops, "arith.divui", r2, c_s)
        ph_i = bx.bin(pops, "arith.remui", r3, c_s)
        bc = bx.bin(pops, "arith.divui", r3, c_s)
        hh = bx.bin(pops, "arith.addi", bx.bin(pops, "arith.muli", ii, c_s), ph_i)
        ww = bx.bin(pops, "arith.addi", bx.bin(pops, "arith.muli", j, c_s), pw_i)
        inh = bx.bin(pops, "arith.andi", bx.cmpi(pops, 9, hh, c_ph), bx.cmpi(pops, 6, hh, c_hp), "i1")
        inw = bx.bin(pops, "arith.andi", bx.cmpi(pops, 9, ww, c_pw), bx.cmpi(pops, 6, ww, c_wp), "i1")
        inside = bx.bin(pops, "arith.andi", inh, inw, "i1")
        ch = bx.bin(pops, "arith.remui", bx.bin(pops, "arith.addi", hh, c_hwrap), c_h)
        cw = bx.bin(pops, "arith.remui", bx.bin(pops, "arith.addi", ww, c_wwrap), c_w)
        addr = bx.bin(pops, "arith.addi", bx.bin(pops, "arith.addi", bx.bin(pops, "arith.muli", bc, c_hw), bx.bin(pops, "arith.muli", ch, c_w)), cw)
        v = bx.select(pops, inside, bx.load(pops, bx.param(0), addr), f0)
        bx.store(pops, v, bx.param(1), i)
        return []

    bx.scf_for(ox, c0, c_nx2, c1, x2_body, label="outer")

    # Stage 1: s2d_weight
    bw = _AstBuilder([f"memref<{ext_w}xf32>", f"memref<{ext_w2}xf32>"])
    ow_ops: list[dict[str, Any]] = []
    w0, w1, c_nw2 = bw.const_index(ow_ops, 0), bw.const_index(ow_ops, 1), bw.const_index(ow_ops, ext_w2)
    c_kw2, c_kh2, ws = bw.const_index(ow_ops, kw2), bw.const_index(ow_ops, kh2), bw.const_index(ow_ops, s)
    c_kh, c_kw, c_khkw = bw.const_index(ow_ops, kh), bw.const_index(ow_ops, kw), bw.const_index(ow_ops, kh * kw)
    wf0 = bw.const_f32(ow_ops, 0.0)

    def w2_body(i, _c, pops):
        kj = bw.bin(pops, "arith.remui", i, c_kw2)
        r1 = bw.bin(pops, "arith.divui", i, c_kw2)
        ki = bw.bin(pops, "arith.remui", r1, c_kh2)
        r2 = bw.bin(pops, "arith.divui", r1, c_kh2)
        pw_i = bw.bin(pops, "arith.remui", r2, ws)
        r3 = bw.bin(pops, "arith.divui", r2, ws)
        ph_i = bw.bin(pops, "arith.remui", r3, ws)
        occ = bw.bin(pops, "arith.divui", r3, ws)
        kh_i = bw.bin(pops, "arith.addi", bw.bin(pops, "arith.muli", ki, ws), ph_i)
        kw_i = bw.bin(pops, "arith.addi", bw.bin(pops, "arith.muli", kj, ws), pw_i)
        inside = bw.bin(pops, "arith.andi", bw.cmpi(pops, 6, kh_i, c_kh), bw.cmpi(pops, 6, kw_i, c_kw), "i1")
        kh_s = bw.bin(pops, "arith.remui", kh_i, c_kh)
        kw_s = bw.bin(pops, "arith.remui", kw_i, c_kw)
        addr = bw.bin(pops, "arith.addi", bw.bin(pops, "arith.addi", bw.bin(pops, "arith.muli", occ, c_khkw), bw.bin(pops, "arith.muli", kh_s, c_kw)), kw_s)
        v = bw.select(pops, inside, bw.load(pops, bw.param(0), addr), wf0)
        bw.store(pops, v, bw.param(1), i)
        return []

    bw.scf_for(ow_ops, w0, c_nw2, w1, w2_body, label="outer")

    # Stage 2: stride-1 unpadded NCHW conv on (s2d_x, s2d_w) -> y
    bc = _AstBuilder([f"memref<{ext_x2}xf32>", f"memref<{ext_w2}xf32>", f"memref<{ext_y}xf32>"])
    oc_ops: list[dict[str, Any]] = []
    cc0, cc1 = bc.const_index(oc_ops, 0), bc.const_index(oc_ops, 1)
    c_ny = bc.const_index(oc_ops, ext_y)
    c_oc, c_oh, c_ow = bc.const_index(oc_ops, oc), bc.const_index(oc_ops, oh), bc.const_index(oc_ops, ow)
    c_ic2, c_h2_, c_w2_ = bc.const_index(oc_ops, ic2), bc.const_index(oc_ops, h2), bc.const_index(oc_ops, w2)
    c_kh2_, c_kw2_ = bc.const_index(oc_ops, kh2), bc.const_index(oc_ops, kw2)
    cf0 = bc.const_f32(oc_ops, 0.0)

    def s1_body(out_i, _c, pops):
        ow_i = bc.bin(pops, "arith.remui", out_i, c_ow)
        t1 = bc.bin(pops, "arith.divui", out_i, c_ow)
        oh_i = bc.bin(pops, "arith.remui", t1, c_oh)
        t2 = bc.bin(pops, "arith.divui", t1, c_oh)
        o_i = bc.bin(pops, "arith.remui", t2, c_oc)
        b_i = bc.bin(pops, "arith.divui", t2, c_oc)

        def ic_loop(ci, acc_c, icops):
            bc_i = bc.bin(icops, "arith.addi", bc.bin(icops, "arith.muli", b_i, c_ic2), ci)
            oc_i = bc.bin(icops, "arith.addi", bc.bin(icops, "arith.muli", o_i, c_ic2), ci)

            def kh_loop(r, acc_r, krops):
                ih = bc.bin(krops, "arith.addi", oh_i, r)
                x_row = bc.bin(krops, "arith.addi", bc.bin(krops, "arith.muli", bc_i, c_h2_), ih)
                w_row = bc.bin(krops, "arith.addi", bc.bin(krops, "arith.muli", oc_i, c_kh2_), r)

                def kw_loop(q, acc_q, kqops):
                    iw = bc.bin(kqops, "arith.addi", ow_i, q)
                    x_idx = bc.bin(kqops, "arith.addi", bc.bin(kqops, "arith.muli", x_row, c_w2_), iw)
                    w_idx = bc.bin(kqops, "arith.addi", bc.bin(kqops, "arith.muli", w_row, c_kw2_), q)
                    xv = bc.load(kqops, bc.param(0), x_idx)
                    wv = bc.load(kqops, bc.param(1), w_idx)
                    return [bc.fma(kqops, xv, wv, acc_q[0])]

                return bc.scf_for(krops, cc0, c_kw2_, cc1, kw_loop, iter_inits=acc_r, label="kw")

            return bc.scf_for(icops, cc0, c_kh2_, cc1, kh_loop, iter_inits=acc_c, label="kh")

        res = bc.scf_for(pops, cc0, c_ic2, cc1, ic_loop, iter_inits=[cf0], label="ic")[0]
        bc.store(pops, res, bc.param(2), out_i)
        return []

    bc.scf_for(oc_ops, cc0, c_ny, cc1, s1_body, label="outer")

    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": bx.build(snames[0], ox, norm), "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": x2_buf}], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": bw.build(snames[1], ow_ops, norm), "args": [{"kind": "buffer", "buf": buf_w}, {"kind": "buffer", "buf": w2_buf}], "reads": [0], "writes": [1]},
        {"id": snames[2], "symbol": snames[2], "candidate": bc.build(snames[2], oc_ops, norm), "args": [{"kind": "buffer", "buf": x2_buf}, {"kind": "buffer", "buf": w2_buf}, {"kind": "buffer", "buf": buf_y}], "reads": [0, 1], "writes": [2]},
    ]
    checked_params = {"b": b, "ic": ic, "oc": oc, "h": h, "w": w, "kh": kh, "kw": kw, "s": s, "ph": ph, "pw": pw, "oh": oh, "ow": ow}
    return new_buffers, candidates, checked_params, "fp32-reassociated-conv/v1"


# ---------------------------------------------------------------------------
# 5. winograd_f2x2 (mode="gemm": 1 -> 4 [U, V, M, Y]; mode="direct": Coq-synthesized)
# ---------------------------------------------------------------------------

def synthesize_winograd_f2x2(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    mode: str = "gemm",
    names: Sequence[str] | None = None,
    b: int | None = None,
    ic: int | None = None,
    oc: int | None = None,
    h: int | None = None,
    w: int | None = None,
    ph: int = 0,
    pw: int = 0,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]] | None, dict[str, Any], str]:
    if mode == "direct":
        return [], None, {"mode": "direct"}, "fp32-winograd-f2x2/v1"
    if mode != "gemm":
        raise Rejected(f"Unknown winograd_f2x2 mode {mode!r} (expected 'direct' or 'gemm')", code="invalid_params")
    if any(v is None for v in (b, ic, oc, h, w)):
        raise Rejected("winograd_f2x2 mode='gemm' requires (b, ic, oc, h, w)", code="invalid_params")

    b, ic, oc, h, w, ph, pw = (int(x) for x in (b, ic, oc, h, w, ph, pw))
    if h < 2 or w < 2 or ph > 1 or pw > 1:
        raise Rejected("winograd_f2x2 requires h, w >= 2 and ph, pw <= 1", code="template_refused")
    oh, ow = h + 2 * ph - 2, w + 2 * pw - 2
    th, tw = (oh + 1) // 2, (ow + 1) // 2
    tiles = b * th * tw

    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reads, writes = _stage_buf_args(stage_ir)
    if len(reads) < 2 or len(writes) < 1:
        raise Rejected("winograd_f2x2 expects a 3x3 2D Conv stage", code="template_refused")
    buf_x, buf_w, buf_y = reads[0], reads[1], writes[0]
    ext_x, ext_w, ext_y = _buf_extent(prog_ir, buf_x), _buf_extent(prog_ir, buf_w), _buf_extent(prog_ir, buf_y)
    ext_u, ext_v, ext_m = 16 * oc * ic, 16 * ic * tiles, 16 * oc * tiles

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    u_buf, v_buf, m_buf = base_buf, base_buf + 1, base_buf + 2
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_wg_u"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_u},
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_wg_v"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_v},
        {"name": _next_buffer_name(prog_ir, f"{stage_ir['id']}_wg_m"), "kind": "internal", "alloc_id": aid0 + 2, "elem": "f32", "extent": ext_m},
    ]
    default_names = [f"{stage_ir['id']}_wg_u", f"{stage_ir['id']}_wg_v", f"{stage_ir['id']}_wg_m", f"{stage_ir['id']}_wg_y"]
    snames = list(names) if names else default_names
    if len(snames) != 4:
        raise Rejected(f"winograd_f2x2 mode='gemm' expects 4 stage names, got {len(snames)}", code="invalid_params")

    # Stage 0: U_xi[oc, ic] = (G g G^T)[a, b]
    bu = _AstBuilder([f"memref<{ext_w}xf32>", f"memref<{ext_u}xf32>"])
    ou: list[dict[str, Any]] = []
    u0, u1, u_n = bu.const_index(ou, 0), bu.const_index(ou, 1), bu.const_index(ou, oc * ic)
    u9 = bu.const_index(ou, 9)
    half = bu.const_f32(ou, 0.5)
    u_consts = [bu.const_index(ou, k) for k in range(1, 9)]
    u_slices = [bu.const_index(ou, xi * oc * ic) for xi in range(16)]

    def u_body(i, _c, pops):
        wb = bu.bin(pops, "arith.muli", i, u9)
        g = [[None] * 3 for _ in range(3)]
        for k in range(3):
            for l in range(3):
                off = 3 * k + l
                addr = wb if off == 0 else bu.bin(pops, "arith.addi", wb, u_consts[off - 1])
                g[k][l] = bu.load(pops, bu.param(0), addr)
        # t = G @ g (4x3)
        t = [[None] * 3 for _ in range(4)]
        for l in range(3):
            t[0][l] = g[0][l]
            s02 = bu.bin(pops, "arith.addf", g[0][l], g[2][l], "f32")
            t[1][l] = bu.bin(pops, "arith.mulf", half, bu.bin(pops, "arith.addf", s02, g[1][l], "f32"), "f32")
            t[2][l] = bu.bin(pops, "arith.mulf", half, bu.bin(pops, "arith.subf", s02, g[1][l], "f32"), "f32")
            t[3][l] = g[2][l]
        # u = t @ G^T (4x4)
        for a in range(4):
            s02 = bu.bin(pops, "arith.addf", t[a][0], t[a][2], "f32")
            row_u = [
                t[a][0],
                bu.bin(pops, "arith.mulf", half, bu.bin(pops, "arith.addf", s02, t[a][1], "f32"), "f32"),
                bu.bin(pops, "arith.mulf", half, bu.bin(pops, "arith.subf", s02, t[a][1], "f32"), "f32"),
                t[a][2],
            ]
            for bb in range(4):
                xi = 4 * a + bb
                dst = i if xi == 0 else bu.bin(pops, "arith.addi", u_slices[xi], i)
                bu.store(pops, row_u[bb], bu.param(1), dst)
        return []

    bu.scf_for(ou, u0, u_n, u1, u_body, label="outer")

    # Stage 1: V_xi[ic, t] = (B^T d B)[a, b]
    bv = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_v}xf32>"])
    ov: list[dict[str, Any]] = []
    v0, v1, v_n = bv.const_index(ov, 0), bv.const_index(ov, 1), bv.const_index(ov, ic * tiles)
    v_t, v_tw, v_th, v_ic = bv.const_index(ov, tiles), bv.const_index(ov, tw), bv.const_index(ov, th), bv.const_index(ov, ic)
    v_h, v_w, v_hw, v_2 = bv.const_index(ov, h), bv.const_index(ov, w), bv.const_index(ov, h * w), bv.const_index(ov, 2)
    v_ph, v_pw, v_hp, v_wp = bv.const_index(ov, ph), bv.const_index(ov, pw), bv.const_index(ov, h + ph), bv.const_index(ov, w + pw)
    v_hwrap, v_wwrap = bv.const_index(ov, h - (ph % h)), bv.const_index(ov, w - (pw % w))
    v_f0 = bv.const_f32(ov, 0.0)
    v_offsets = [bv.const_index(ov, k) for k in range(4)]
    v_slices = [bv.const_index(ov, xi * ic * tiles) for xi in range(16)]

    def v_body(i, _c, pops):
        ti = bv.bin(pops, "arith.remui", i, v_t)
        ci = bv.bin(pops, "arith.divui", i, v_t)
        twi = bv.bin(pops, "arith.remui", ti, v_tw)
        r1 = bv.bin(pops, "arith.divui", ti, v_tw)
        thi = bv.bin(pops, "arith.remui", r1, v_th)
        bi = bv.bin(pops, "arith.divui", r1, v_th)
        bc_base = bv.bin(pops, "arith.muli", bv.bin(pops, "arith.addi", bv.bin(pops, "arith.muli", bi, v_ic), ci), v_hw)
        h0 = bv.bin(pops, "arith.muli", thi, v_2)
        w0 = bv.bin(pops, "arith.muli", twi, v_2)
        d = [[None] * 4 for _ in range(4)]
        for r in range(4):
            hr = bv.bin(pops, "arith.addi", h0, v_offsets[r])
            inh = bv.bin(pops, "arith.andi", bv.cmpi(pops, 9, hr, v_ph), bv.cmpi(pops, 6, hr, v_hp), "i1")
            hs = bv.bin(pops, "arith.remui", bv.bin(pops, "arith.addi", hr, v_hwrap), v_h)
            row_off = bv.bin(pops, "arith.addi", bc_base, bv.bin(pops, "arith.muli", hs, v_w))
            for s_ in range(4):
                ws_ = bv.bin(pops, "arith.addi", w0, v_offsets[s_])
                inw = bv.bin(pops, "arith.andi", bv.cmpi(pops, 9, ws_, v_pw), bv.cmpi(pops, 6, ws_, v_wp), "i1")
                inside = bv.bin(pops, "arith.andi", inh, inw, "i1")
                ws_safe = bv.bin(pops, "arith.remui", bv.bin(pops, "arith.addi", ws_, v_wwrap), v_w)
                d[r][s_] = bv.select(pops, inside, bv.load(pops, bv.param(0), bv.bin(pops, "arith.addi", row_off, ws_safe)), v_f0)
        # B^T @ d (4x4): rows (0-2, 1+2, 2-1, 1-3)
        bt = [[None] * 4 for _ in range(4)]
        for s_ in range(4):
            bt[0][s_] = bv.bin(pops, "arith.subf", d[0][s_], d[2][s_], "f32")
            bt[1][s_] = bv.bin(pops, "arith.addf", d[1][s_], d[2][s_], "f32")
            bt[2][s_] = bv.bin(pops, "arith.subf", d[2][s_], d[1][s_], "f32")
            bt[3][s_] = bv.bin(pops, "arith.subf", d[1][s_], d[3][s_], "f32")
        # (B^T @ d) @ B
        for a in range(4):
            row_v = [
                bv.bin(pops, "arith.subf", bt[a][0], bt[a][2], "f32"),
                bv.bin(pops, "arith.addf", bt[a][1], bt[a][2], "f32"),
                bv.bin(pops, "arith.subf", bt[a][2], bt[a][1], "f32"),
                bv.bin(pops, "arith.subf", bt[a][1], bt[a][3], "f32"),
            ]
            for bb in range(4):
                xi = 4 * a + bb
                dst = i if xi == 0 else bv.bin(pops, "arith.addi", v_slices[xi], i)
                bv.store(pops, row_v[bb], bv.param(1), dst)
        return []

    bv.scf_for(ov, v0, v_n, v1, v_body, label="outer")

    # Stage 2: batched GEMM M_xi[oc, t] = sum_ic U_xi[oc, ic] * V_xi[ic, t]
    bm = _AstBuilder([f"memref<{ext_u}xf32>", f"memref<{ext_v}xf32>", f"memref<{ext_m}xf32>"])
    om: list[dict[str, Any]] = []
    m0, m1 = bm.const_index(om, 0), bm.const_index(om, 1)
    m_rows, m_t, m_ic, m_oc = bm.const_index(om, 16 * oc), bm.const_index(om, tiles), bm.const_index(om, ic), bm.const_index(om, oc)
    m_vstride = bm.const_index(om, ic * tiles)
    m_f0 = bm.const_f32(om, 0.0)

    def m_row_body(row, _c, rops):
        xi = bm.bin(rops, "arith.divui", row, m_oc)
        u_base = bm.bin(rops, "arith.muli", row, m_ic)
        v_batch = bm.bin(rops, "arith.muli", xi, m_vstride)
        m_base = bm.bin(rops, "arith.muli", row, m_t)

        def m_col_body(ti, _c2, cops):
            def m_k_body(ci, acc, kops):
                uv = bm.load(kops, bm.param(0), bm.bin(kops, "arith.addi", u_base, ci))
                v_idx = bm.bin(kops, "arith.addi", v_batch, bm.bin(kops, "arith.addi", bm.bin(kops, "arith.muli", ci, m_t), ti))
                vv = bm.load(kops, bm.param(1), v_idx)
                return [bm.fma(kops, uv, vv, acc[0])]

            dot = bm.scf_for(cops, m0, m_ic, m1, m_k_body, iter_inits=[m_f0], label="k")[0]
            bm.store(cops, dot, bm.param(2), bm.bin(cops, "arith.addi", m_base, ti))
            return []

        bm.scf_for(rops, m0, m_t, m1, m_col_body, label="col")
        return []

    bm.scf_for(om, m0, m_rows, m1, m_row_body, label="row")

    # Stage 3: Y[b, oc, oh, ow] = (A^T M A)[oh mod 2, ow mod 2]
    by = _AstBuilder([f"memref<{ext_m}xf32>", f"memref<{ext_y}xf32>"])
    oy: list[dict[str, Any]] = []
    y0, y1, y_n = by.const_index(oy, 0), by.const_index(oy, 1), by.const_index(oy, ext_y)
    y_ow, y_oh, y_oc = by.const_index(oy, ow), by.const_index(oy, oh), by.const_index(oy, oc)
    y_tw, y_th, y_t, y_2 = by.const_index(oy, tw), by.const_index(oy, th), by.const_index(oy, tiles), by.const_index(oy, 2)
    y_slices = [by.const_index(oy, xi * oc * tiles) for xi in range(16)]

    def y_body(out_i, _c, pops):
        owi = by.bin(pops, "arith.remui", out_i, y_ow)
        r1 = by.bin(pops, "arith.divui", out_i, y_ow)
        ohi = by.bin(pops, "arith.remui", r1, y_oh)
        r2 = by.bin(pops, "arith.divui", r1, y_oh)
        oi = by.bin(pops, "arith.remui", r2, y_oc)
        bi = by.bin(pops, "arith.divui", r2, y_oc)
        thi = by.bin(pops, "arith.divui", ohi, y_2)
        twi = by.bin(pops, "arith.divui", owi, y_2)
        ry = by.bin(pops, "arith.remui", ohi, y_2)
        rx = by.bin(pops, "arith.remui", owi, y_2)
        ti = by.bin(pops, "arith.addi", by.bin(pops, "arith.muli", by.bin(pops, "arith.addi", by.bin(pops, "arith.muli", bi, y_th), thi), y_tw), twi)
        ot = by.bin(pops, "arith.addi", by.bin(pops, "arith.muli", oi, y_t), ti)
        m = [[by.load(pops, by.param(0), ot if (4 * a + bb) == 0 else by.bin(pops, "arith.addi", y_slices[4 * a + bb], ot)) for bb in range(4)] for a in range(4)]
        # A^T @ M (2x4): row 0 = m0+m1+m2, row 1 = m1-m2-m3
        at = [[None] * 4 for _ in range(2)]
        for bb in range(4):
            at[0][bb] = by.bin(pops, "arith.addf", by.bin(pops, "arith.addf", m[0][bb], m[1][bb], "f32"), m[2][bb], "f32")
            at[1][bb] = by.bin(pops, "arith.subf", by.bin(pops, "arith.subf", m[1][bb], m[2][bb], "f32"), m[3][bb], "f32")
        # (A^T M) @ A (2x2)
        y00 = by.bin(pops, "arith.addf", by.bin(pops, "arith.addf", at[0][0], at[0][1], "f32"), at[0][2], "f32")
        y01 = by.bin(pops, "arith.subf", by.bin(pops, "arith.subf", at[0][1], at[0][2], "f32"), at[0][3], "f32")
        y10 = by.bin(pops, "arith.addf", by.bin(pops, "arith.addf", at[1][0], at[1][1], "f32"), at[1][2], "f32")
        y11 = by.bin(pops, "arith.subf", by.bin(pops, "arith.subf", at[1][1], at[1][2], "f32"), at[1][3], "f32")
        is_r0 = by.cmpi(pops, 0, ry, y0)
        is_c0 = by.cmpi(pops, 0, rx, y0)
        r0_val = by.select(pops, is_c0, y00, y01)
        r1_val = by.select(pops, is_c0, y10, y11)
        val = by.select(pops, is_r0, r0_val, r1_val)
        by.store(pops, val, by.param(1), out_i)
        return []

    by.scf_for(oy, y0, y_n, y1, y_body, label="outer")

    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": bu.build(snames[0], ou, norm), "args": [{"kind": "buffer", "buf": buf_w}, {"kind": "buffer", "buf": u_buf}], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": bv.build(snames[1], ov, norm), "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": v_buf}], "reads": [0], "writes": [1]},
        {"id": snames[2], "symbol": snames[2], "candidate": bm.build(snames[2], om, norm), "args": [{"kind": "buffer", "buf": u_buf}, {"kind": "buffer", "buf": v_buf}, {"kind": "buffer", "buf": m_buf}], "reads": [0, 1], "writes": [2]},
        {"id": snames[3], "symbol": snames[3], "candidate": by.build(snames[3], oy, norm), "args": [{"kind": "buffer", "buf": m_buf}, {"kind": "buffer", "buf": buf_y}], "reads": [0], "writes": [1]},
    ]
    checked_params = {"mode": "gemm", "b": b, "ic": ic, "oc": oc, "h": h, "w": w, "ph": ph, "pw": pw, "oh": oh, "ow": ow}
    return new_buffers, candidates, checked_params, "fp32-winograd-f2x2/v1"


# ---------------------------------------------------------------------------
# 6. round_tf32_rna (1 -> 1, Coq-synthesized; #1618)
# ---------------------------------------------------------------------------

def synthesize_round_tf32_rna(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    names: Sequence[str] | None = None,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]] | None, dict[str, Any], str]:
    """Opt one strict-FP32 GEMM stage into `tf32-rna/v1` operand rounding.

    The worker's Coq `rna_prepare_auto` finds the stage's FMA, rounds both loaded
    operands to TF32 (round-to-nearest, ties away), and checks the result against
    the FP32 stage (`rna_stage_refinement`, budget `rna_gemm_budget`). The stage
    must carry `finite-magnitude` premises of power <= 54 on A and B and a
    contract bound with `kact <= 2^16`. Lower the rounded stage with
    `contraction.tf32_mma_gemm` under `a100-tf32-mma/v1` to compose the budgets.
    """
    return [], None, {}, "tf32-rna/v1"


# ---------------------------------------------------------------------------
# 7. collapse_conv_transpose_mean (2 -> 3: ConvTranspose3d + mean(dim=D); #1636)
# ---------------------------------------------------------------------------

def _ct_out_dim(n: int, k: int, s: int, p: int, dl: int, op: int) -> int:
    return (n - 1) * s + dl * (k - 1) + op + 1 - 2 * p


def synthesize_collapse_conv_transpose_mean(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    names: Sequence[str] | None = None,
    through_ir: dict[str, Any] | None = None,
    b: int,
    ic: int,
    oc: int,
    d: int,
    h: int,
    w: int,
    kd: int,
    kh: int,
    kw: int,
    sd: int = 1,
    sh: int = 1,
    sw: int = 1,
    pd: int = 0,
    ph: int = 0,
    pw: int = 0,
    dd: int = 1,
    dh: int = 1,
    dw: int = 1,
    opd: int = 0,
    oph: int = 0,
    opw: int = 0,
    bias: bool = True,
    batches: str | None = None,
    form: str = "auto",
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    """Replace `ConvTranspose3d -> mean(dim=D)` by depth planes, weights and a 2-D transposed conv.

    `form="serial"` emits the three reference stages below.  `form="gpu"` (the default
    `"auto"` picks it when the 2-D axes have unit stride and dilation, no output padding,
    and `batches` names the pipeline's index parameter holding `B`) emits four stages
    that the existing GPU passes lower: reversed zero-halo planes (`loop.parallelize`),
    weights `[OC, C, KH, KW]` (`loop.parallelize`), the strict direct convolution of
    `contraction.ordered_fp32_conv` over them in the original tap order (same FMA chain as
    the serial form, written reversed), and an elementwise un-reversing `/ O + bias`.
    `form="tf32"` (explicit; same conditions as `"gpu"`) emits three stages under
    `fp32-collapse-tf32-conv/v1`: natural-layout planes (`loop.map_output_folds[_tiled]`), weights
    `[C, OC, KH, KW]` divided by `O` (`loop.parallelize`), and the TF32-faithful gather form of the stride-1
    transposed convolution with the bias, which `contraction.tf32_mma` lowers to A100 tensor cores (bound:
    `DepthCollapseTf32.dct_collapse_cropped_tf32_error` / `dct_collapse_tf32_error`).

    `stage_ir` is the transposed convolution (reads x `[B, IC, D, H, W]`, weight
    `[IC, OC, KD, KH, KW]` and, with `bias`, the bias `[OC]`; writes `[B, OC, OD, OH, OW]`),
    `through_ir` the depth mean (reads that buffer, writes `[B, OC, OH, OW]`).  The three
    candidates are proved in forms/collapse_conv_transpose_mean: without cropped depth taps
    (`ct_no_crop_b`) the planes are the depth sums and the weights the tap sums
    (`dc_collapse_fp32_error`); otherwise channel `c * KD + kd` is the depth sum kept by tap
    `kd` with the original weights (`dc_collapse_cropped_fp32_error`).
    """
    vals = [int(x) for x in (b, ic, oc, d, h, w, kd, kh, kw, sd, sh, sw, pd, ph, pw, dd, dh, dw, opd, oph, opw)]
    b, ic, oc, d, h, w, kd, kh, kw, sd, sh, sw, pd, ph, pw, dd, dh, dw, opd, oph, opw = vals
    has_bias = bool(bias)
    if through_ir is None:
        raise Rejected(
            "collapse_conv_transpose_mean needs the mean stage: expand(conv, via=..., through=mean)",
            code="invalid_params",
        )
    if min(b, ic, oc, d, h, w, kd, kh, kw, sd, sh, sw, dd, dh, dw) <= 0 or min(pd, ph, pw, opd, oph, opw) < 0:
        raise Rejected("collapse_conv_transpose_mean: non-positive extent, stride or dilation", code="invalid_params")
    od, oh, ow = _ct_out_dim(d, kd, sd, pd, dd, opd), _ct_out_dim(h, kh, sh, ph, dh, oph), _ct_out_dim(w, kw, sw, pw, dw, opw)
    if min(od, oh, ow) <= 0:
        raise Rejected("collapse_conv_transpose_mean: empty output", code="invalid_params")
    if od > 1 << 24:
        raise Rejected("collapse_conv_transpose_mean: output depth above 2^24 is not an exact FP32 word", code="invalid_params")
    no_crop = pd == 0 and (d - 1) * sd + (kd - 1) * dd < od
    cpl = 1 if no_crop else kd          # planes per input channel
    c2 = ic * cpl                       # channels of the 2-D problem

    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reads, writes = _stage_buf_args(stage_ir)
    m_reads, m_writes = _stage_buf_args(through_ir)
    if len(reads) != (3 if has_bias else 2) or len(writes) != 1 or len(m_reads) != 1 or len(m_writes) != 1:
        raise Rejected(
            "collapse_conv_transpose_mean expects conv(x, w[, bias]) -> t and mean(t) -> y",
            code="template_refused",
            diagnostic={"code": "template_refused", "family": "collapse_conv_transpose_mean"},
        )
    buf_x, buf_w = reads[0], reads[1]
    buf_bias = reads[2] if has_bias else None
    buf_t, buf_y = writes[0], m_writes[0]
    if m_reads[0] != buf_t:
        raise Rejected("collapse_conv_transpose_mean: the mean does not read the convolution output", code="template_refused")
    ext_x, ext_w = b * ic * d * h * w, ic * oc * kd * kh * kw
    ext_t, ext_y = b * oc * od * oh * ow, b * oc * oh * ow
    expected = [(buf_x, ext_x), (buf_w, ext_w), (buf_t, ext_t), (buf_y, ext_y)] + ([(buf_bias, oc)] if has_bias else [])
    for buf, ext in expected:
        if _buf_extent(prog_ir, buf) != ext:
            raise Rejected(
                f"collapse_conv_transpose_mean: buffer {buf} has extent {_buf_extent(prog_ir, buf)}, expected {ext}",
                code="template_refused",
                diagnostic={"code": "template_refused", "family": "collapse_conv_transpose_mean"},
            )
    ext_x2, ext_w2 = b * c2 * h * w, c2 * oc * kh * kw

    gpu_ok = sh == sw == dh == dw == 1 and oph == opw == 0 and ph < kh and pw < kw
    if form not in ("auto", "serial", "gpu", "tf32"):
        raise Rejected(f"collapse_conv_transpose_mean: unknown form {form!r}", code="invalid_params")
    if form in ("gpu", "tf32") and not (gpu_ok and batches):
        raise Rejected(
            f"collapse_conv_transpose_mean form={form!r} needs unit 2-D stride and dilation, no 2-D output padding, "
            "padding below the kernel, and batches=<index parameter holding B>",
            code="invalid_params",
        )
    checked = dict(b=b, ic=ic, oc=oc, d=d, h=h, w=w, kd=kd, kh=kh, kw=kw, sd=sd, sh=sh, sw=sw, pd=pd, ph=ph, pw=pw,
                   dd=dd, dh=dh, dw=dw, opd=opd, oph=oph, opw=opw, bias=has_bias, od=od, oh=oh, ow=ow, planes=cpl)
    if form == "tf32":
        return _ctm_tf32_form(
            stage_ir, prog_ir, names=names, buf_x=buf_x, buf_w=buf_w, buf_bias=buf_bias, buf_y=buf_y,
            batches=batches, b=b, ic=ic, oc=oc, d=d, h=h, w=w, kd=kd, kh=kh, kw=kw, sd=sd, pd=pd, dd=dd,
            od=od, oh=oh, ow=ow, ph=ph, pw=pw, cpl=cpl, no_crop=no_crop, checked=checked)
    if form != "serial" and gpu_ok and batches:
        return _ctm_gpu_form(
            stage_ir, prog_ir, names=names, buf_x=buf_x, buf_w=buf_w, buf_bias=buf_bias, buf_y=buf_y,
            batches=batches, b=b, ic=ic, oc=oc, d=d, h=h, w=w, kd=kd, kh=kh, kw=kw, sd=sd, pd=pd, dd=dd,
            od=od, oh=oh, ow=ow, ph=ph, pw=pw, cpl=cpl, no_crop=no_crop, checked=dict(
                b=b, ic=ic, oc=oc, d=d, h=h, w=w, kd=kd, kh=kh, kw=kw, sd=sd, sh=sh, sw=sw, pd=pd, ph=ph, pw=pw,
                dd=dd, dh=dh, dw=dw, opd=opd, oph=oph, opw=opw, bias=has_bias, od=od, oh=oh, ow=ow, planes=cpl),
        )

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    x2_buf, w2_buf = base_buf, base_buf + 1
    sid = stage_ir["id"]
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_planes"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_x2},
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_weights"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_w2},
    ]
    snames = list(names) if names else [f"{sid}_ctm_planes", f"{sid}_ctm_weights", f"{sid}_ctm_conv2d"]
    if len(snames) != 3:
        raise Rejected(f"collapse_conv_transpose_mean expects 3 stage names, got {len(snames)}", code="invalid_params")

    # Stage 0: depth planes x2[b, c*cpl + k, h, w] = FP32 sum from +0 over depth (masked by tap k when cropped).
    bx = _AstBuilder([f"memref<{ext_x}xf32>", f"memref<{ext_x2}xf32>"])
    ox: list[dict[str, Any]] = []
    x0, x1 = bx.const_index(ox, 0), bx.const_index(ox, 1)
    c_nx2, c_w, c_h, c_c2 = bx.const_index(ox, ext_x2), bx.const_index(ox, w), bx.const_index(ox, h), bx.const_index(ox, c2)
    c_cpl, c_ic, c_d, c_hw = bx.const_index(ox, cpl), bx.const_index(ox, ic), bx.const_index(ox, d), bx.const_index(ox, h * w)
    c_sd, c_dd, c_pd, c_odpd = bx.const_index(ox, sd), bx.const_index(ox, dd), bx.const_index(ox, pd), bx.const_index(ox, od + pd)
    xf0 = bx.const_f32(ox, 0.0)

    def planes_body(i, _c, pops):
        vv = bx.bin(pops, "arith.remui", i, c_w)
        r1 = bx.bin(pops, "arith.divui", i, c_w)
        hh = bx.bin(pops, "arith.remui", r1, c_h)
        r2 = bx.bin(pops, "arith.divui", r1, c_h)
        ch = bx.bin(pops, "arith.remui", r2, c_c2)
        bi = bx.bin(pops, "arith.divui", r2, c_c2)
        k = bx.bin(pops, "arith.remui", ch, c_cpl)
        c = bx.bin(pops, "arith.divui", ch, c_cpl)
        col = bx.bin(pops, "arith.addi", bx.bin(pops, "arith.muli", hh, c_w), vv)
        row = bx.bin(pops, "arith.muli", bx.bin(pops, "arith.addi", bx.bin(pops, "arith.muli", bi, c_ic), c), c_d)
        kdd = bx.bin(pops, "arith.muli", k, c_dd)

        def depth(di, acc, dops):
            addr = bx.bin(dops, "arith.addi", bx.bin(dops, "arith.muli", bx.bin(dops, "arith.addi", row, di), c_hw), col)
            xv = bx.load(dops, bx.param(0), addr)
            if not no_crop:
                reach = bx.bin(dops, "arith.addi", bx.bin(dops, "arith.muli", di, c_sd), kdd)
                inr = bx.bin(dops, "arith.andi", bx.cmpi(dops, 9, reach, c_pd), bx.cmpi(dops, 6, reach, c_odpd), "i1")
                xv = bx.select(dops, inr, xv, xf0)
            return [bx.bin(dops, "arith.addf", acc[0], xv, "f32")]

        total = bx.scf_for(pops, x0, c_d, x1, depth, iter_inits=[xf0], label="depth")[0]
        bx.store(pops, total, bx.param(1), i)
        return []

    bx.scf_for(ox, x0, c_nx2, x1, planes_body, label="outer")

    # Stage 1: weights w2[c*cpl + k, o, kh, kw]: the tap sum (uncropped) or tap k (cropped).
    bw = _AstBuilder([f"memref<{ext_w}xf32>", f"memref<{ext_w2}xf32>"])
    ow_ops: list[dict[str, Any]] = []
    w0, w1, c_nw2 = bw.const_index(ow_ops, 0), bw.const_index(ow_ops, 1), bw.const_index(ow_ops, ext_w2)
    c_khkw, c_oc, c_wcpl, c_kd = bw.const_index(ow_ops, kh * kw), bw.const_index(ow_ops, oc), bw.const_index(ow_ops, cpl), bw.const_index(ow_ops, kd)
    wf0 = bw.const_f32(ow_ops, 0.0)

    def weights_body(i, _c, pops):
        tap = bw.bin(pops, "arith.remui", i, c_khkw)
        r1 = bw.bin(pops, "arith.divui", i, c_khkw)
        o = bw.bin(pops, "arith.remui", r1, c_oc)
        ch = bw.bin(pops, "arith.divui", r1, c_oc)
        k = bw.bin(pops, "arith.remui", ch, c_wcpl)
        c = bw.bin(pops, "arith.divui", ch, c_wcpl)
        base = bw.bin(pops, "arith.muli", bw.bin(pops, "arith.addi", bw.bin(pops, "arith.muli", c, c_oc), o), c_kd)

        def addr_of(kk, aops):
            return bw.bin(aops, "arith.addi", bw.bin(aops, "arith.muli", bw.bin(aops, "arith.addi", base, kk), c_khkw), tap)

        if no_crop:
            def taps(kk, acc, tops):
                return [bw.bin(tops, "arith.addf", acc[0], bw.load(tops, bw.param(0), addr_of(kk, tops)), "f32")]
            val = bw.scf_for(pops, w0, c_kd, w1, taps, iter_inits=[wf0], label="taps")[0]
        else:
            val = bw.load(pops, bw.param(0), addr_of(k, pops))
        bw.store(pops, val, bw.param(1), i)
        return []

    bw.scf_for(ow_ops, w0, c_nw2, w1, weights_body, label="outer")

    # Stage 2: 2-D transposed convolution, FMA chain from +0 over (channel, kh, kw), then / O and + bias.
    cparams = [f"memref<{ext_x2}xf32>", f"memref<{ext_w2}xf32>"] + ([f"memref<{oc}xf32>"] if has_bias else []) + [f"memref<{ext_y}xf32>"]
    bc = _AstBuilder(cparams)
    y_param = len(cparams) - 1
    oc_ops: list[dict[str, Any]] = []
    k0, k1 = bc.const_index(oc_ops, 0), bc.const_index(oc_ops, 1)
    c_ny, c_ow_, c_oh_, c_oc_ = bc.const_index(oc_ops, ext_y), bc.const_index(oc_ops, ow), bc.const_index(oc_ops, oh), bc.const_index(oc_ops, oc)
    c_c2_, c_kh_, c_kw_ = bc.const_index(oc_ops, c2), bc.const_index(oc_ops, kh), bc.const_index(oc_ops, kw)
    c_h_, c_w_, c_nx2_ = bc.const_index(oc_ops, h), bc.const_index(oc_ops, w), bc.const_index(oc_ops, ext_x2)
    c_sh, c_sw, c_dh, c_dw = bc.const_index(oc_ops, sh), bc.const_index(oc_ops, sw), bc.const_index(oc_ops, dh), bc.const_index(oc_ops, dw)
    # Shifted gather: with M = s*ceil((K-1)*dl/s) >= (K-1)*dl, o + p + M - k*dl never wraps; the
    # input coordinate is i' - M/s for i' = (o + p + M - k*dl)/s, present when the division is exact
    # and M/s <= i' < n + M/s.  The shifts M/s are folded into the gather address modulo its extent.
    mh_q, mw_q = -(-(kh - 1) * dh // sh), -(-(kw - 1) * dw // sw)
    c_ph, c_pw = bc.const_index(oc_ops, ph + sh * mh_q), bc.const_index(oc_ops, pw + sw * mw_q)
    c_qh, c_qw = bc.const_index(oc_ops, mh_q), bc.const_index(oc_ops, mw_q)
    c_qhn, c_qwn = bc.const_index(oc_ops, h + mh_q), bc.const_index(oc_ops, w + mw_q)
    shift = mh_q * w + mw_q
    c_unshift = bc.const_index(oc_ops, (shift // ext_x2 + 1) * ext_x2 - shift)
    cf0, c_od = bc.const_f32(oc_ops, 0.0), bc.const_f32(oc_ops, float(od))

    def gather(o_i, kk, c_s, c_dl, c_p, c_q, c_qn, gops):
        """Shifted input coordinate i' (= i + M/s) with i*s + k*dl = o + p, and whether i exists."""
        diff = bc.bin(gops, "arith.subi", bc.bin(gops, "arith.addi", o_i, c_p), bc.bin(gops, "arith.muli", kk, c_dl))
        ii = bc.bin(gops, "arith.divui", diff, c_s)
        exact = bc.cmpi(gops, 0, bc.bin(gops, "arith.remui", diff, c_s), k0)
        inside = bc.bin(gops, "arith.andi", bc.cmpi(gops, 9, ii, c_q), bc.cmpi(gops, 6, ii, c_qn), "i1")
        return ii, bc.bin(gops, "arith.andi", exact, inside, "i1")

    def out_body(out_i, _c, pops):
        ow_i = bc.bin(pops, "arith.remui", out_i, c_ow_)
        r1 = bc.bin(pops, "arith.divui", out_i, c_ow_)
        oh_i = bc.bin(pops, "arith.remui", r1, c_oh_)
        r2 = bc.bin(pops, "arith.divui", r1, c_oh_)
        o_i = bc.bin(pops, "arith.remui", r2, c_oc_)
        b_i = bc.bin(pops, "arith.divui", r2, c_oc_)

        def ch_loop(ci, acc_c, cops):
            plane = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", b_i, c_c2_), ci)
            wrow = bc.bin(cops, "arith.addi", bc.bin(cops, "arith.muli", ci, c_oc_), o_i)

            def kh_loop(r, acc_r, rops):
                ih, vh = gather(oh_i, r, c_sh, c_dh, c_ph, c_qh, c_qhn, rops)
                xrow = bc.bin(rops, "arith.addi", bc.bin(rops, "arith.muli", plane, c_h_), ih)
                wr = bc.bin(rops, "arith.addi", bc.bin(rops, "arith.muli", wrow, c_kh_), r)

                def kw_loop(q, acc_q, qops):
                    iw, vw = gather(ow_i, q, c_sw, c_dw, c_pw, c_qw, c_qwn, qops)
                    valid = bc.bin(qops, "arith.andi", vh, vw, "i1")
                    xi = bc.bin(qops, "arith.addi", bc.bin(qops, "arith.muli", xrow, c_w_), iw)
                    safe = bc.bin(qops, "arith.remui", bc.bin(qops, "arith.addi", xi, c_unshift), c_nx2_)
                    xv = bc.select(qops, valid, bc.load(qops, bc.param(0), safe), cf0)
                    wi = bc.bin(qops, "arith.addi", bc.bin(qops, "arith.muli", wr, c_kw_), q)
                    wv = bc.load(qops, bc.param(1), wi)
                    return [bc.fma(qops, xv, wv, acc_q[0])]

                return bc.scf_for(rops, k0, c_kw_, k1, kw_loop, iter_inits=acc_r, label="kw")

            return bc.scf_for(cops, k0, c_kh_, k1, kh_loop, iter_inits=acc_c, label="kh")

        acc = bc.scf_for(pops, k0, c_c2_, k1, ch_loop, iter_inits=[cf0], label="ic")[0]
        res = bc.bin(pops, "arith.divf", acc, c_od, "f32")
        if has_bias:
            res = bc.bin(pops, "arith.addf", res, bc.load(pops, bc.param(2), o_i), "f32")
        bc.store(pops, res, bc.param(y_param), out_i)
        return []

    bc.scf_for(oc_ops, k0, c_ny, k1, out_body, label="outer")

    conv_args = [{"kind": "buffer", "buf": x2_buf}, {"kind": "buffer", "buf": w2_buf}]
    if has_bias:
        conv_args.append({"kind": "buffer", "buf": buf_bias})
    conv_args.append({"kind": "buffer", "buf": buf_y})
    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": bx.build(snames[0], ox, norm),
         "args": [{"kind": "buffer", "buf": buf_x}, {"kind": "buffer", "buf": x2_buf}], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": bw.build(snames[1], ow_ops, norm),
         "args": [{"kind": "buffer", "buf": buf_w}, {"kind": "buffer", "buf": w2_buf}], "reads": [0], "writes": [1]},
        {"id": snames[2], "symbol": snames[2], "candidate": bc.build(snames[2], oc_ops, norm),
         "args": conv_args, "reads": list(range(len(conv_args) - 1)), "writes": [len(conv_args) - 1]},
    ]
    checked_params = {
        "b": b, "ic": ic, "oc": oc, "d": d, "h": h, "w": w, "kd": kd, "kh": kh, "kw": kw,
        "sd": sd, "sh": sh, "sw": sw, "pd": pd, "ph": ph, "pw": pw, "dd": dd, "dh": dh, "dw": dw,
        "opd": opd, "oph": oph, "opw": opw, "bias": has_bias,
        "od": od, "oh": oh, "ow": ow, "planes": cpl,
    }
    return new_buffers, candidates, checked_params, "fp32-reassociated-conv/v1"


def _ctm_gpu_form(stage_ir, prog_ir, *, names, buf_x, buf_w, buf_bias, buf_y, batches, b, ic, oc, d, h, w, kd, kh, kw,
                  sd, pd, dd, od, oh, ow, ph, pw, cpl, no_crop, checked):
    """The four GPU-form stages of `collapse_conv_transpose_mean` (see its docstring).

    With `P = K - 1 - p` on each 2-D axis, reversed plane word `R[u, v]` is the collapsed plane word at
    `(H - 1 + Ph - u, W - 1 + Pw - v)` (+0 outside the plane).  For unit stride and dilation, the direct
    convolution of `R` at output `(OH - 1 - oh, OW - 1 - ow)` and tap `(kh, kw)` reads the plane word at
    `(oh + ph - kh, ow + pw - kw)`: the transposed tap of the serial form, in the same `(c, kh, kw)` order.
    """
    from kcert.program import parse_single_stage_mlir

    params = prog_ir.get("public_params", [])
    batch_param = next((pp["param"] for pp in params if pp.get("kind") == "index" and pp.get("name") == batches), None)
    if batch_param is None:
        raise Rejected(f"collapse_conv_transpose_mean: no index parameter named {batches!r}", code="invalid_params")
    c2, taps = ic * cpl, kh * kw
    pdh, pdw = kh - 1 - ph, kw - 1 - pw
    hp, wp = h + 2 * pdh, w + 2 * pdw
    hw, ohw = h * w, oh * ow
    ext_x, ext_w = b * ic * d * hw, ic * oc * kd * taps
    ext_x2, ext_w2, ext_y = b * c2 * hp * wp, c2 * oc * taps, b * oc * ohw
    has_bias = buf_bias is not None
    sid = stage_ir["id"]
    snames = list(names) if names else [f"{sid}_ctm_planes", f"{sid}_ctm_weights", f"{sid}_ctm_conv2d", f"{sid}_ctm_epilogue"]
    if len(snames) != 4:
        raise Rejected(f"collapse_conv_transpose_mean form='gpu' expects 4 stage names, got {len(snames)}", code="invalid_params")

    def idx(v):
        return f"arith.constant {v} : index"

    # Stage 0: reversed zero-halo planes.
    shift = pdh * w + pdw
    unshift = (shift // hw + 1) * hw - shift
    mask = "" if no_crop else f"""
          %reach0 = arith.muli %d, %sdc : index
          %reach = arith.addi %reach0, %kdd : index
          %rlo = arith.cmpi uge, %reach, %pdc : index
          %rhi = arith.cmpi ult, %reach, %odpd : index
          %rin = arith.andi %rlo, %rhi : i1
          %xm = arith.select %rin, %xl, %fz : f32"""
    xv = "%xl" if no_crop else "%xm"
    planes = f"""func.func @{snames[0]}(%x: memref<{ext_x}xf32>, %x2: memref<{ext_x2}xf32>, %prows: index) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %wpc = {idx(wp)}
    %hpc = {idx(hp)}
    %c2c = {idx(c2)}
    %cplc = {idx(cpl)}
    %icc = {idx(ic)}
    %depth = {idx(d)}
    %hwc = {idx(hw)}
    %wc = {idx(w)}
    %hlast = {idx(hp - 1)}
    %wlast = {idx(wp - 1)}
    %hlo = {idx(pdh)}
    %hhi = {idx(h + pdh)}
    %wlo = {idx(pdw)}
    %whi = {idx(w + pdw)}
    %unshift = {idx(unshift)}
    %sdc = {idx(sd)}
    %ddc = {idx(dd)}
    %pdc = {idx(pd)}
    %odpd = {idx(od + pd)}
    %fz = arith.constant 0.0 : f32
    scf.for %r = %zero to %prows step %one {{
      %u = arith.remui %r, %hpc : index
      %r2 = arith.divui %r, %hpc : index
      %ch = arith.remui %r2, %c2c : index
      %bi = arith.divui %r2, %c2c : index
      %k = arith.remui %ch, %cplc : index
      %c = arith.divui %ch, %cplc : index
      %ihs = arith.subi %hlast, %u : index
      %vh0 = arith.cmpi uge, %ihs, %hlo : index
      %vh1 = arith.cmpi ult, %ihs, %hhi : index
      %vh = arith.andi %vh0, %vh1 : i1
      %colh = arith.muli %ihs, %wc : index
      %bic = arith.muli %bi, %icc : index
      %bc = arith.addi %bic, %c : index
      %row = arith.muli %bc, %depth : index
      %kdd = arith.muli %k, %ddc : index
      %out_base = arith.muli %r, %wpc : index
      scf.for %v = %zero to %wpc step %one {{
        %iws = arith.subi %wlast, %v : index
        %vw0 = arith.cmpi uge, %iws, %wlo : index
        %vw1 = arith.cmpi ult, %iws, %whi : index
        %vw = arith.andi %vw0, %vw1 : i1
        %valid = arith.andi %vh, %vw : i1
        %col0 = arith.addi %colh, %iws : index
        %col1 = arith.addi %col0, %unshift : index
        %col = arith.remui %col1, %hwc : index
        %total = scf.for %d = %zero to %depth step %one iter_args(%acc = %fz) -> (f32) {{
          %rd = arith.addi %row, %d : index
          %plane = arith.muli %rd, %hwc : index
          %addr = arith.addi %plane, %col : index
          %xl = memref.load %x[%addr] : memref<{ext_x}xf32>{mask}
          %nacc = arith.addf %acc, {xv} : f32
          scf.yield %nacc : f32
        }} {{kcert.id = "k"}}
        %val = arith.select %valid, %total, %fz : f32
        %out_index = arith.addi %out_base, %v : index
        memref.store %val, %x2[%out_index] : memref<{ext_x2}xf32>
      }} {{kcert.id = "col"}}
    }} {{kcert.id = "row"}}
    return
  }}"""

    # Stage 1: weights w2[o, c*cpl + k, kh, kw]: tap k (cropped) or the FP32 tap sum from +0 (uncropped).
    if no_crop:
        # The FP32 tap sum from +0 in kd order, unrolled so the stage stays flat elementwise.
        lines, prev = [], "%fz"
        for q in range(kd):
            lines += [f"%wq0_{q} = arith.addi %wrow, %kq{q} : index",
                      f"%wq1_{q} = arith.muli %wq0_{q}, %tapsc : index",
                      f"%wq_{q} = arith.addi %wq1_{q}, %tap : index",
                      f"%wl_{q} = memref.load %w[%wq_{q}] : memref<{ext_w}xf32>",
                      f"%ws_{q} = arith.addf {prev}, %wl_{q} : f32"]
            prev = f"%ws_{q}"
        wval = "\n      ".join(lines)
        wres = prev
    else:
        wval = f"""%wq0 = arith.addi %wrow, %k : index
      %wq1 = arith.muli %wq0, %tapsc : index
      %wq = arith.addi %wq1, %tap : index
      %wl = memref.load %w[%wq] : memref<{ext_w}xf32>"""
        wres = "%wl"
    kq_consts = "\n    ".join(f"%kq{q} = {idx(q)}" for q in range(kd)) if no_crop else ""
    weights = f"""func.func @{snames[1]}(%w: memref<{ext_w}xf32>, %w2: memref<{ext_w2}xf32>) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %count = {idx(ext_w2)}
    %tapsc = {idx(taps)}
    %c2c = {idx(c2)}
    %cplc = {idx(cpl)}
    %occ = {idx(oc)}
    %kdc = {idx(kd)}
    {kq_consts}
    %fz = arith.constant 0.0 : f32
    scf.for %i = %zero to %count step %one {{
      %tap = arith.remui %i, %tapsc : index
      %r1 = arith.divui %i, %tapsc : index
      %ch = arith.remui %r1, %c2c : index
      %o = arith.divui %r1, %c2c : index
      %k = arith.remui %ch, %cplc : index
      %c = arith.divui %ch, %cplc : index
      %co = arith.muli %c, %occ : index
      %co1 = arith.addi %co, %o : index
      %wrow = arith.muli %co1, %kdc : index
      {wval}
      memref.store {wres}, %w2[%i] : memref<{ext_w2}xf32>
    }} {{kcert.id = "elem"}}
    return
  }}"""

    # Stage 2: the strict direct convolution template of contraction.ordered_fp32_conv (#434).
    conv = f"""func.func @{snames[2]}(%input: memref<{ext_x2}xf32>, %weight: memref<{ext_w2}xf32>, %output: memref<{ext_y}xf32>, %rows: index) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %out_channels = {idx(oc)}
    %plane = {idx(hp * wp)}
    %batch_stride = {idx(c2 * hp * wp)}
    %out_length = {idx(ohw)}
    %terms = {idx(c2 * taps)}
    %taps = {idx(taps)}
    %kernel_w = {idx(kw)}
    %out_w = {idx(ow)}
    %stride_h = {idx(wp)}
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {{
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {{
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {{
          %ic = arith.divui %t, %taps : index
          %tap = arith.remui %t, %taps : index
          %row = arith.muli %ic, %plane : index
          %kw = arith.remui %tap, %kernel_w : index
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<{ext_x2}xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<{ext_w2}xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        }} {{kcert.id = "k"}}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<{ext_y}xf32>
      }} {{kcert.id = "col"}}
    }} {{kcert.id = "row"}}
    return
  }}"""

    # Stage 3: y[r, p] = fl(fl(acc[r, OHW - 1 - p] / O) + bias[r % OC]).
    bias_param = f", %bias: memref<{oc}xf32>" if has_bias else ""
    bias_ops = f"""
      %o = arith.remui %r, %occ : index
      %bv = memref.load %bias[%o] : memref<{oc}xf32>
      %res = arith.addf %q, %bv : f32""" if has_bias else ""
    res = "%res" if has_bias else "%q"
    epi = f"""func.func @{snames[3]}(%acc: memref<{ext_y}xf32>{bias_param}, %y: memref<{ext_y}xf32>) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %count = {idx(ext_y)}
    %ohwc = {idx(ohw)}
    %last = {idx(ohw - 1)}
    %occ = {idx(oc)}
    %depth = arith.constant {float(od)!r} : f32
    scf.for %i = %zero to %count step %one {{
      %r = arith.divui %i, %ohwc : index
      %p = arith.remui %i, %ohwc : index
      %rb = arith.muli %r, %ohwc : index
      %rl = arith.addi %rb, %last : index
      %src = arith.subi %rl, %p : index
      %a = memref.load %acc[%src] : memref<{ext_y}xf32>
      %q = arith.divf %a, %depth : f32{bias_ops}
      memref.store {res}, %y[%i] : memref<{ext_y}xf32>
    }} {{kcert.id = "elem"}}
    return
  }}"""

    norms = []
    for text in (planes, weights, conv, epi):
        _sym, norm, *_ = parse_single_stage_mlir("module {\n  " + text + "\n}\n")
        norms.append(norm)

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    x2_buf, w2_buf, acc_buf = base_buf, base_buf + 1, base_buf + 2
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_planes"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_x2},
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_weights"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_w2},
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_acc"), "kind": "internal", "alloc_id": aid0 + 2, "elem": "f32", "extent": ext_y},
    ]
    buf = lambda i: {"kind": "buffer", "buf": i}  # noqa: E731

    def scaled(stride):
        if stride == 1:
            return {"kind": "index", "index_kind": "arg", "param": batch_param}
        return {"kind": "index", "index_kind": "scaled", "param": batch_param, "stride": stride}
    epi_args = [buf(acc_buf)] + ([buf(buf_bias)] if has_bias else []) + [buf(buf_y)]
    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": norms[0],
         "args": [buf(buf_x), buf(x2_buf), scaled(c2 * hp)], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": norms[1], "args": [buf(buf_w), buf(w2_buf)], "reads": [0], "writes": [1]},
        {"id": snames[2], "symbol": snames[2], "candidate": norms[2],
         "args": [buf(x2_buf), buf(w2_buf), buf(acc_buf), scaled(oc)],
         "reads": [0, 1], "writes": [2]},
        {"id": snames[3], "symbol": snames[3], "candidate": norms[3], "args": epi_args,
         "reads": list(range(len(epi_args) - 1)), "writes": [len(epi_args) - 1]},
    ]
    return new_buffers, candidates, dict(checked, form="gpu"), "fp32-reassociated-conv/v1"


_CTM_RNA = (
    "            %{v}b = arith.bitcast %{v} : f32 to i32\n"
    "            %{v}m = arith.andi %{v}b, %magnitude : i32\n"
    "            %{v}n = arith.cmpi ugt, %{v}m, %infinity : i32\n"
    "            %{v}a = arith.addi %{v}b, %half : i32\n"
    "            %{v}k = arith.andi %{v}a, %keep : i32\n"
    "            %{v}s = arith.select %{v}n, %canonical, %{v}k : i32\n"
    "            %{v}r = arith.bitcast %{v}s : i32 to f32\n"
)


def _ctm_tf32_conv_text(name, *, rows_bound_name="rows", b_inputs, weights, outputs, oc, c2, h, w, kh, kw, oh, ow,
                        ph, pw, has_bias):
    """The TF32-faithful gather form of a stride-1 ConvTranspose2d (flipped weight `[C2, OC, KH*KW]`, padded
    window `P = K - 1 - p`), instruction for instruction the source of
    `bench/kernelbench/l1/conv/conv_transpose_common/workload.py` (`source(g, rounded=True)`), with the
    template's bias tail (`analyses/tf32conv/Tf32ConvTemplate.v`)."""
    taps = kh * kw
    i = lambda v: f"arith.constant {v} : index"  # noqa: E731
    consts = [("zero", i(0)), ("one", i(1)), ("out_channels", i(oc)), ("plane", i(h * w)),
              ("batch_stride", i(c2 * h * w)), ("out_length", i(oh * ow)), ("terms", i(c2 * taps)),
              ("taps", i(taps)), ("kernel_w", i(kw)), ("out_w", i(ow)), ("stride_h", i(w))]
    pads = {"h": kh - 1 - ph, "w": kw - 1 - pw}
    sizes = {"h": h, "w": w}
    for a in ("h", "w"):
        P, s = pads[a], sizes[a]
        if P:
            shift = -(-P // s) * s - P
            consts += [(f"pad_{a}", i(P)), (f"limit_{a}", i(s + P - 1)), (f"extent_{a}", i(s)), (f"shift_{a}", i(shift))]
    consts += [("last_tap", i(taps - 1)), ("weight_stride", i(oc * taps)), ("zero_float", "arith.constant 0.0 : f32"),
               ("magnitude", "arith.constant 2147483647 : i32"), ("infinity", "arith.constant 2139095040 : i32"),
               ("half", "arith.constant 4096 : i32"), ("keep", "arith.constant -8192 : i32"),
               ("canonical", "arith.constant 2143289344 : i32")]
    body = []
    op = lambda r, text: body.append(f"            %{r} = {text}\n")  # noqa: E731
    op("ic", "arith.divui %t, %taps : index")
    op("tap", "arith.remui %t, %taps : index")
    op("row", "arith.muli %ic, %plane : index")
    op("kw", "arith.remui %tap, %kernel_w : index")
    op("kh", "arith.divui %tap, %kernel_w : index")
    op("ow", "arith.remui %position, %out_w : index")
    op("oh", "arith.divui %position, %out_w : index")
    inside = []
    for a in ("h", "w"):
        if pads[a]:
            op(f"padded_{a}", f"arith.addi %o{a}, %k{a} : index")
            op(f"low_{a}", f"arith.cmpi uge, %padded_{a}, %pad_{a} : index")
            op(f"high_{a}", f"arith.cmpi ule, %padded_{a}, %limit_{a} : index")
            op(f"inside_{a}", f"arith.andi %low_{a}, %high_{a} : i1")
            inside.append(f"inside_{a}")
            op(f"shifted_{a}", f"arith.addi %padded_{a}, %shift_{a} : index")
            op(f"c{a}", f"arith.remui %shifted_{a}, %extent_{a} : index")
        else:
            op(f"c{a}", f"arith.addi %o{a}, %k{a} : index")
    if len(inside) == 2:
        op("inside", f"arith.andi %{inside[0]}, %{inside[1]} : i1")
        inside = ["inside"]
    op("offset_h", "arith.muli %ch, %stride_h : index")
    op("column", "arith.addi %offset_h, %cw : index")
    op("local", "arith.addi %row, %column : index")
    op("address", "arith.addi %base, %local : index")
    op("x", f"memref.load %input[%address] : memref<{b_inputs}xf32>")
    op("weight_row", "arith.muli %ic, %weight_stride : index")
    op("tap_next", "arith.addi %tap, %one : index")
    op("flip_product", "arith.muli %tap_next, %last_tap : index")
    op("flipped", "arith.remui %flip_product, %taps : index")
    op("weight_local", "arith.addi %weight_row, %flipped : index")
    op("weight_index", "arith.addi %weight_base, %weight_local : index")
    op("w", f"memref.load %weight[%weight_index] : memref<{weights}xf32>")
    text = "".join(body) + _CTM_RNA.format(v="w") + _CTM_RNA.format(v="x")
    if inside:
        text += "            %product = math.fma %wr, %xr, %acc : f32\n"
        text += f"            %next = arith.select %{inside[0]}, %product, %acc : f32\n"
    else:
        text += "            %next = math.fma %wr, %xr, %acc : f32\n"
    if has_bias:
        tail = (f"          %bias_value = memref.load %bias[%channel] : memref<{oc}xf32>\n"
                "          %biased = arith.addf %sum, %bias_value : f32\n"
                "          %out_index = arith.addi %out_base, %position : index\n"
                f"          memref.store %biased, %output[%out_index] : memref<{outputs}xf32>\n")
    else:
        tail = ("          %out_index = arith.addi %out_base, %position : index\n"
                f"          memref.store %sum, %output[%out_index] : memref<{outputs}xf32>\n")
    root = "".join(f"      %{n} = {v}\n" for n, v in consts)
    bias_param = f", %bias: memref<{oc}xf32>" if has_bias else ""
    return (f"func.func @{name}(%input: memref<{b_inputs}xf32>, %weight: memref<{weights}xf32>{bias_param}, "
            f"%output: memref<{outputs}xf32>, %{rows_bound_name}: index) {{\n"
            f"{root}      scf.for %r = %zero to %{rows_bound_name} step %one {{\n"
            "        %batch = arith.divui %r, %out_channels : index\n"
            "        %channel = arith.remui %r, %out_channels : index\n"
            "        %base = arith.muli %batch, %batch_stride : index\n"
            "        %weight_base = arith.muli %channel, %taps : index\n"
            "        %out_base = arith.muli %r, %out_length : index\n"
            "        scf.for %position = %zero to %out_length step %one {\n"
            "          %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {\n"
            f"{text}            scf.yield %next : f32\n"
            "          }\n"
            f"{tail}        }}\n"
            "      }\n"
            "      return\n"
            "  }")


def _ctm_tf32_form(stage_ir, prog_ir, *, names, buf_x, buf_w, buf_bias, buf_y, batches, b, ic, oc, d, h, w, kd, kh,
                   kw, sd, pd, dd, od, oh, ow, ph, pw, cpl, no_crop, checked):
    """The three `fp32-collapse-tf32-conv/v1` stages of `collapse_conv_transpose_mean` (see its docstring).

    planes `x2[b, c*cpl + k, h, w]`: the FP32 sum from +0 over depth (masked by tap `k` when cropped), rows
    `(b, c, k)` with the depth fold inside (`loop.map_output_folds[_tiled]`); weights
    `w2[c*cpl + k, o, kh, kw] = fl(w / O)` (or the FP32 tap sum from +0, then `/ O`), flat
    (`loop.parallelize`, `loop.vectorize`); the TF32-faithful gather form of the stride-1 transposed
    convolution with the bias (`contraction.tf32_mma`).  Bound: forms/collapse_conv_transpose_mean/
    DepthCollapseTf32.v.
    """
    from kcert.program import parse_single_stage_mlir

    params = prog_ir.get("public_params", [])
    batch_param = next((pp["param"] for pp in params if pp.get("kind") == "index" and pp.get("name") == batches), None)
    if batch_param is None:
        raise Rejected(f"collapse_conv_transpose_mean: no index parameter named {batches!r}", code="invalid_params")
    c2, taps, hw = ic * cpl, kh * kw, h * w
    ext_x, ext_w = b * ic * d * hw, ic * oc * kd * taps
    ext_x2, ext_w2, ext_y = b * c2 * hw, c2 * oc * taps, b * oc * oh * ow
    has_bias = buf_bias is not None
    sid = stage_ir["id"]
    snames = list(names) if names else [f"{sid}_ctm_planes", f"{sid}_ctm_weights", f"{sid}_ctm_conv2d"]
    if len(snames) != 3:
        raise Rejected(f"collapse_conv_transpose_mean form='tf32' expects 3 stage names, got {len(snames)}",
                       code="invalid_params")

    def idx(v):
        return f"arith.constant {v} : index"

    mask = "" if no_crop else """
          %reach0 = arith.muli %d, %sdc : index
          %reach = arith.addi %reach0, %kdd : index
          %rlo = arith.cmpi uge, %reach, %pdc : index
          %rhi = arith.cmpi ult, %reach, %odpd : index
          %rin = arith.andi %rlo, %rhi : i1
          %xm = arith.select %rin, %xl, %fz : f32"""
    xv = "%xl" if no_crop else "%xm"
    planes = f"""func.func @{snames[0]}(%x: memref<{ext_x}xf32>, %x2: memref<{ext_x2}xf32>, %prows: index) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %hwc = {idx(hw)}
    %depth = {idx(d)}
    %cplc = {idx(cpl)}
    %sdc = {idx(sd)}
    %ddc = {idx(dd)}
    %pdc = {idx(pd)}
    %odpd = {idx(od + pd)}
    %fz = arith.constant 0.0 : f32
    scf.for %r = %zero to %prows step %one {{
      %k = arith.remui %r, %cplc : index
      %bc = arith.divui %r, %cplc : index
      %row = arith.muli %bc, %depth : index
      %kdd = arith.muli %k, %ddc : index
      %out_base = arith.muli %r, %hwc : index
      scf.for %v = %zero to %hwc step %one {{
        %total = scf.for %d = %zero to %depth step %one iter_args(%acc = %fz) -> (f32) {{
          %rd = arith.addi %row, %d : index
          %plane = arith.muli %rd, %hwc : index
          %addr = arith.addi %plane, %v : index
          %xl = memref.load %x[%addr] : memref<{ext_x}xf32>{mask}
          %nacc = arith.addf %acc, {xv} : f32
          scf.yield %nacc : f32
        }} {{kcert.id = "k"}}
        %out_index = arith.addi %out_base, %v : index
        memref.store %total, %x2[%out_index] : memref<{ext_x2}xf32>
      }} {{kcert.id = "col"}}
    }} {{kcert.id = "row"}}
    return
  }}"""

    if no_crop:
        lines, prev = [], "%fz"
        for q in range(kd):
            lines += [f"%wq0_{q} = arith.addi %wrow, %kq{q} : index",
                      f"%wq1_{q} = arith.muli %wq0_{q}, %tapsc : index",
                      f"%wq_{q} = arith.addi %wq1_{q}, %tap : index",
                      f"%wl_{q} = memref.load %w[%wq_{q}] : memref<{ext_w}xf32>",
                      f"%ws_{q} = arith.addf {prev}, %wl_{q} : f32"]
            prev = f"%ws_{q}"
        wval, wres = "\n      ".join(lines), prev
    else:
        wval = f"""%wq0 = arith.addi %wrow, %k : index
      %wq1 = arith.muli %wq0, %tapsc : index
      %wq = arith.addi %wq1, %tap : index
      %wl = memref.load %w[%wq] : memref<{ext_w}xf32>"""
        wres = "%wl"
    kq_consts = "\n    ".join(f"%kq{q} = {idx(q)}" for q in range(kd)) if no_crop else ""
    weights = f"""func.func @{snames[1]}(%w: memref<{ext_w}xf32>, %w2: memref<{ext_w2}xf32>) {{
    %zero = {idx(0)}
    %one = {idx(1)}
    %count = {idx(ext_w2)}
    %tapsc = {idx(taps)}
    %occ = {idx(oc)}
    %cplc = {idx(cpl)}
    %kdc = {idx(kd)}
    {kq_consts}
    %fz = arith.constant 0.0 : f32
    %depthf = arith.constant {float(od)!r} : f32
    scf.for %i = %zero to %count step %one {{
      %tap = arith.remui %i, %tapsc : index
      %r1 = arith.divui %i, %tapsc : index
      %o = arith.remui %r1, %occ : index
      %ch = arith.divui %r1, %occ : index
      %k = arith.remui %ch, %cplc : index
      %c = arith.divui %ch, %cplc : index
      %co = arith.muli %c, %occ : index
      %co1 = arith.addi %co, %o : index
      %wrow = arith.muli %co1, %kdc : index
      {wval}
      %wd = arith.divf {wres}, %depthf : f32
      memref.store %wd, %w2[%i] : memref<{ext_w2}xf32>
    }} {{kcert.id = "elem"}}
    return
  }}"""

    conv = _ctm_tf32_conv_text(snames[2], b_inputs=ext_x2, weights=ext_w2, outputs=ext_y, oc=oc, c2=c2, h=h, w=w,
                               kh=kh, kw=kw, oh=oh, ow=ow, ph=ph, pw=pw, has_bias=has_bias)

    norms = []
    for text in (planes, weights, conv):
        _sym, norm, *_ = parse_single_stage_mlir("module {\n  " + text + "\n}\n")
        norms.append(norm)

    aid0 = _next_internal_alloc_id(prog_ir)
    base_buf = len(prog_ir["buffers"])
    x2_buf, w2_buf = base_buf, base_buf + 1
    new_buffers = [
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_planes"), "kind": "internal", "alloc_id": aid0, "elem": "f32", "extent": ext_x2},
        {"name": _next_buffer_name(prog_ir, f"{sid}_ctm_weights"), "kind": "internal", "alloc_id": aid0 + 1, "elem": "f32", "extent": ext_w2},
    ]
    buf = lambda i: {"kind": "buffer", "buf": i}  # noqa: E731

    def scaled(stride):
        if stride == 1:
            return {"kind": "index", "index_kind": "arg", "param": batch_param}
        return {"kind": "index", "index_kind": "scaled", "param": batch_param, "stride": stride}
    conv_args = [buf(x2_buf), buf(w2_buf)] + ([buf(buf_bias)] if has_bias else []) + [buf(buf_y), scaled(oc)]
    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": norms[0],
         "args": [buf(buf_x), buf(x2_buf), scaled(c2)], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": norms[1], "args": [buf(buf_w), buf(w2_buf)], "reads": [0], "writes": [1]},
        {"id": snames[2], "symbol": snames[2], "candidate": norms[2], "args": conv_args,
         "reads": list(range(len(conv_args) - 2)), "writes": [len(conv_args) - 2]},
    ]
    return new_buffers, candidates, dict(checked, form="tf32"), "fp32-collapse-tf32-conv/v1"


# ---------------------------------------------------------------------------
# 8. pack_phase_weights (1 -> 2: block-tap weight permutation + packed phase conv)
# ---------------------------------------------------------------------------

def _norm_max_ids(norm: dict[str, Any]) -> tuple[int, int]:
    """The largest SSA identity and static site of a normalized function."""
    max_id, max_site = max((int(p[0]) for p in norm["parameters"]), default=0), 0

    def region(reg: dict[str, Any]) -> None:
        nonlocal max_id, max_site
        for a in reg.get("arguments", []):
            max_id = max(max_id, int(a[0]))
        for op in reg.get("operations", []):
            for v in list(op.get("operands", [])) + list(op.get("results", [])):
                max_id = max(max_id, int(v[0]))
            max_site = max(max_site, int(op.get("site", 0)))
            for r in op.get("regions", []):
                region(r)

    region(norm["body"])
    return max_id, max_site


def _pk_index_constants(ops: list[dict[str, Any]]) -> dict[int, int]:
    return {
        int(op["results"][0][0]): int(op["attributes"]["value"]["value"])
        for op in ops
        if op["name"] == "arith.constant" and op["attributes"].get("value", {}).get("kind") == "integer"
    }


def synthesize_pack_phase_weights(
    stage_ir: dict[str, Any],
    prog_ir: dict[str, Any],
    *,
    names: Sequence[str] | None = None,
    contract: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], str]:
    """Split a TF32 phase convolution into the block-tap weight permutation and the packed convolution.

    The stage must be the phase-template source of `contraction.tf32_phase_staged` (#442) on a block-tap
    shape (`tb_shape_validb`: steps 2, dilation 1, outputs twice the inputs, `IC % 8 == 0`,
    `OC % 64 == 0`, input width a multiple of 16). The two candidates
    (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md) are
    - `pack_weights(weight, packed)`: `packed[j] = weight[src(j)]` for `j < N = IC*OC*TAPS`, a pure
      permutation with `packed[tb_pack(ic, oc, u)] = weight[(ic*OC + oc)*TAPS + u]`, one serial gather loop
      that `loop.parallelize` lowers;
    - `packed_conv(input, packed, output, rows)`: the source with six root constants after `%canonical`
      and the weight address `tb_pack(ic, channel, flipped)` in place of the six-instruction flipped
      address; the load and its seven tf32-rna/v1 ops are unchanged.
    Policy `exact`. The worker's Coq checker (core/ProgramExpandPhasePack.v) rebuilds `packed_conv` from
    the decoded source and checks the pack with the verified gather checker; the new identities are the
    source's largest identity plus 1 .. 21.
    """
    norm = prog_ir["symbols"][stage_ir["symbol"]]
    reject = lambda why: Rejected(  # noqa: E731
        f"pack_phase_weights: {why}", code="template_refused",
        diagnostic={"code": "template_refused", "family": "pack_phase_weights"})
    root_ops = norm["body"]["operations"]
    consts = _pk_index_constants(root_ops)
    canonical = next((int(op["results"][0][0]) for op in root_ops if op["name"] == "arith.constant"
                      and op["attributes"].get("value", {}).get("value") == 2143289344
                      and op["attributes"]["value"].get("type") == "i32"), None)
    row_loop = next((op for op in root_ops if op["name"] == "scf.for"), None)
    if canonical is None or row_loop is None:
        raise reject("the stage is not a TF32 phase-template source")
    row_ops = row_loop["regions"][0]["operations"]
    col_loop = next((op for op in row_ops if op["name"] == "scf.for"), None)
    term_loop = next((op for op in col_loop["regions"][0]["operations"] if op["name"] == "scf.for"), None) if col_loop else None
    if term_loop is None:
        raise reject("the stage is not a TF32 phase-template source")
    body = term_loop["regions"][0]["operations"]
    loads = [k for k, op in enumerate(body) if op["name"] == "memref.load"]
    if len(loads) != 2 or loads[1] < 6:
        raise reject("the term loop does not have the input and weight loads")
    k = loads[1]
    old = body[k - 6:k]
    if [op["name"] for op in old] != ["arith.muli", "arith.addi", "arith.muli", "arith.remui", "arith.addi", "arith.addi"]:
        raise reject("the weight address is not the six-instruction flipped address")
    weight_row, tap_next, flip_product, flipped, weight_local, weight_index = old
    ic_id = int(weight_row["operands"][0][0])
    stride = consts.get(int(weight_row["operands"][1][0]))
    taps = consts.get(int(flipped["operands"][1][0]))
    weight_base = int(weight_index["operands"][0][0])
    base_op = next((op for op in row_ops if op["results"] and int(op["results"][0][0]) == weight_base), None)
    if stride is None or taps is None or base_op is None or base_op["name"] != "arith.muli":
        raise reject("the weight address is not the six-instruction flipped address")
    channel_id = int(base_op["operands"][0][0])
    weight_param = int(body[k]["operands"][0][0])
    params = [int(p[0]) for p in norm["parameters"]]
    if weight_param not in params:
        raise reject("the weight load does not read a parameter")
    wpos = params.index(weight_param)
    n = _buf_extent(prog_ir, int(stage_ir["args"][wpos]["buf"]))
    oc = stride // taps
    ic = n // stride if stride else 0
    if taps <= 0 or oc <= 0 or ic <= 0 or ic * oc * taps != n or ic % 8 or oc % 8:
        raise reject(f"weights {n} words, taps {taps}, OC*TAPS {stride}: need IC and OC multiples of 8")
    kc, nt = ic // 8, oc // 8

    m, site = _norm_max_ids(norm)
    sites = iter(range(site + 1, site + 64))

    def op(name, operands, results, attributes=None):
        return {"name": name, "operands": operands, "results": results,
                "attributes": attributes or {}, "regions": [], "site": next(sites)}

    def idx(i):
        return [i, "index"]

    def const(i, v):
        return op("arith.constant", [], [idx(i)], {"value": {"kind": "integer", "value": int(v), "type": "index"}})

    def binop(name, r, a, b):
        return op(name, [idx(a), idx(b)], [idx(r)])

    # packed_conv: the source with six root constants after %canonical and the packed weight address.
    conv = copy.deepcopy(norm)
    croot = conv["body"]["operations"]
    at = next(i for i, o in enumerate(croot) if o["results"] and int(o["results"][0][0]) == canonical)
    croot[at + 1:at + 1] = [const(m + 1, 8), const(m + 2, 4), const(m + 3, 2), const(m + 4, 32),
                            const(m + 5, kc), const(m + 6, nt)]
    cbody = (next(o for o in next(o for o in next(o for o in croot if o["name"] == "scf.for")["regions"][0]["operations"]
                                  if o["name"] == "scf.for")["regions"][0]["operations"] if o["name"] == "scf.for")
             ["regions"][0]["operations"])
    flip = int(flipped["results"][0][0])
    widx = int(weight_index["results"][0][0])
    new_address = [
        binop("arith.divui", m + 7, ic_id, m + 1), binop("arith.divui", m + 8, channel_id, m + 1),
        binop("arith.remui", m + 9, channel_id, m + 1), binop("arith.remui", m + 10, ic_id, m + 1),
        binop("arith.remui", m + 11, m + 10, m + 2), binop("arith.divui", m + 12, m + 10, m + 2),
        binop("arith.muli", m + 13, flip, m + 5), binop("arith.addi", m + 14, m + 13, m + 7),
        binop("arith.muli", m + 15, m + 14, m + 6), binop("arith.addi", m + 16, m + 15, m + 8),
        binop("arith.muli", m + 17, m + 16, m + 4), binop("arith.muli", m + 18, m + 9, m + 2),
        binop("arith.addi", m + 19, m + 17, m + 18), binop("arith.addi", m + 20, m + 19, m + 11),
        binop("arith.muli", m + 21, m + 20, m + 3), binop("arith.addi", widx, m + 21, m + 12),
    ]
    cbody[k - 6:k] = [copy.deepcopy(tap_next), copy.deepcopy(flip_product), copy.deepcopy(flipped)] + new_address

    sid = stage_ir["id"]
    snames = list(names) if names else [f"{sid}_pack_weights", f"{sid}_packed"]
    if len(snames) != 2:
        raise Rejected(f"pack_phase_weights expects 2 stage names, got {len(snames)}", code="invalid_params")
    conv["kernel_symbol"] = snames[1]

    # pack_weights: for j < N: packed[j] = weight[((8*kc + lane%4 + 4*e)*OC + 8*nt + lane/4)*TAPS + u].
    bp = _AstBuilder([f"memref<{n}xf32>", f"memref<{n}xf32>"])
    pops: list[dict[str, Any]] = []
    c0, c1, cn = bp.const_index(pops, 0), bp.const_index(pops, 1), bp.const_index(pops, n)
    c2, c32, cnt, ckc = bp.const_index(pops, 2), bp.const_index(pops, 32), bp.const_index(pops, nt), bp.const_index(pops, kc)
    c4, c8, coc, ctaps = bp.const_index(pops, 4), bp.const_index(pops, 8), bp.const_index(pops, oc), bp.const_index(pops, taps)

    def pack_body(j, _c, lops):
        e = bp.bin(lops, "arith.remui", j, c2)
        q = bp.bin(lops, "arith.divui", j, c2)
        lane = bp.bin(lops, "arith.remui", q, c32)
        r = bp.bin(lops, "arith.divui", q, c32)
        ntv = bp.bin(lops, "arith.remui", r, cnt)
        r2 = bp.bin(lops, "arith.divui", r, cnt)
        kcv = bp.bin(lops, "arith.remui", r2, ckc)
        u = bp.bin(lops, "arith.divui", r2, ckc)
        lo = bp.bin(lops, "arith.remui", lane, c4)
        hi = bp.bin(lops, "arith.divui", lane, c4)
        icv = bp.bin(lops, "arith.addi", bp.bin(lops, "arith.addi", bp.bin(lops, "arith.muli", kcv, c8), lo),
                     bp.bin(lops, "arith.muli", e, c4))
        ocv = bp.bin(lops, "arith.addi", bp.bin(lops, "arith.muli", ntv, c8), hi)
        src = bp.bin(lops, "arith.addi",
                     bp.bin(lops, "arith.muli", bp.bin(lops, "arith.addi", bp.bin(lops, "arith.muli", icv, coc), ocv), ctaps), u)
        bp.store(lops, bp.load(lops, bp.param(0), src), bp.param(1), j)
        return []

    bp.scf_for(pops, c0, cn, c1, pack_body, label="elem")
    pack = bp.build(snames[0], pops, norm)

    aid = _next_internal_alloc_id(prog_ir)
    wp_buf = len(prog_ir["buffers"])
    new_buffers = [{"name": _next_buffer_name(prog_ir, f"{sid}_packed_weights"), "kind": "internal",
                    "alloc_id": aid, "elem": "f32", "extent": n}]
    conv_args = copy.deepcopy(stage_ir["args"])
    conv_args[wpos] = {"kind": "buffer", "buf": wp_buf}
    candidates = [
        {"id": snames[0], "symbol": snames[0], "candidate": pack,
         "args": [copy.deepcopy(stage_ir["args"][wpos]), {"kind": "buffer", "buf": wp_buf}], "reads": [0], "writes": [1]},
        {"id": snames[1], "symbol": snames[1], "candidate": conv, "args": conv_args,
         "reads": list(stage_ir["reads"]), "writes": list(stage_ir["writes"])},
    ]
    return new_buffers, candidates, {"ic": ic, "oc": oc, "taps": taps, "words": n}, "exact"


EXPANDERS: dict[str, Callable[..., Any]] = {
    "split_k": synthesize_split_k,
    "nhwc_layout": synthesize_nhwc_layout,
    "bn_split_stats": synthesize_bn_split_stats,
    "space_to_depth": synthesize_space_to_depth,
    "winograd_f2x2": synthesize_winograd_f2x2,
    "round_tf32_rna": synthesize_round_tf32_rna,
    "collapse_conv_transpose_mean": synthesize_collapse_conv_transpose_mean,
    "pack_phase_weights": synthesize_pack_phase_weights,
}
