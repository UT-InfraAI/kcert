"""Untrusted AST-level candidate generator for producer inlining (``fuse.inline_producer``, #1638).

A flat elementwise producer ``A`` (one ``scf.for`` from the index constant 0 by the index constant 1, a
straight-line body ending in its only store ``store v, T[i]``) is inlined into any consumer ``B`` that reads ``T``:
every ``x = memref.load TB[e]`` of ``B`` (at any index ``e``, in any loop nest) becomes

    c = arith.cmpi slt, e, N              (N: A's loop bound, as a parameter of the fused kernel)
    x = scf.if c -> (t) { A's body at i := e ; scf.yield v }
                   else { y = memref.load TB[e] ; scf.yield y }

so ``A``'s loop bound may be a runtime value (form F3g); when ``A`` covers every word ``B`` can read, the else
branch is dead at run time but keeps the relation exact. The fused kernel's parameters are ``A``'s followed by
``B``'s (no deduplication: the checker matches the bindings positionally) and its body is ``A``'s prefix followed by
``B``'s whole body. The fused stage no longer writes ``T``; the relation is ``bitwise-outside/v1`` on ``T``'s
allocation (mode ``drop`` only).

Operates strictly on the normalized JSON AST. The output is checked by the sealed Coq checker
(``program_same_index_fuse_check2``, form F3g of ``analyses/samefusion/InlineGuardForm.v``); nothing here is trusted.
"""
from __future__ import annotations

import copy
from typing import Any

from kcert.diagnostics import Rejected

_PREDICATE_SLT = 2  # arith.cmpi predicate encoding: eq 0, ne 1, slt 2


def _refuse(reason: str) -> Rejected:
    return Rejected(
        f"inline_producer: {reason}",
        code="template_refused",
        diagnostic={"code": "template_refused", "family": "inline_producer", "reason": reason},
    )


def _op(name: str, operands: list, results: list, attributes: dict | None = None, regions: list | None = None) -> dict:
    return {"name": name, "operands": operands, "results": results, "attributes": attributes or {},
            "regions": regions or [], "site": 0}


class _Ids:
    def __init__(self) -> None:
        self.next = 0

    def fresh(self) -> int:
        nid = self.next
        self.next += 1
        return nid


def _producer_parts(producer: dict[str, Any]) -> tuple[list, dict, list, dict]:
    """(prefix ops, scf.for op, straight-line body ops, terminal store op) of a flat producer."""
    ops = producer["body"]["operations"]
    loops = [i for i, op in enumerate(ops) if op["name"] == "scf.for"]
    if len(loops) != 1 or loops[0] != len(ops) - 2 or ops[-1]["name"] != "gpu.return":
        raise _refuse("producer is not one flat top-level loop followed by return")
    prefix, loop = ops[: loops[0]], ops[loops[0]]
    if any(op["regions"] for op in prefix):
        raise _refuse("producer prefix has a nested region")
    if loop["results"] or len(loop["operands"]) != 3 or len(loop["regions"]) != 1:
        raise _refuse("producer loop carries values")
    body = loop["regions"][0]["operations"]
    if len(body) < 2 or body[-1]["name"] != "scf.yield" or body[-2]["name"] != "memref.store":
        raise _refuse("producer loop body does not end in its only store")
    straight = body[:-2]
    if any(op["regions"] or op["name"] == "memref.store" for op in straight):
        raise _refuse("producer loop body is not straight-line")
    store = body[-2]
    induction = loop["regions"][0]["arguments"][0][0]
    if len(store["operands"]) != 3 or store["operands"][2][0] != induction:
        raise _refuse("producer does not store at its induction index")
    target = store["operands"][1][0]
    if any(op["name"] == "memref.load" and op["operands"][0][0] == target for op in straight):
        raise _refuse("producer reads its own output")
    return prefix, loop, straight, store


def producer_intermediate_position(producer: dict[str, Any]) -> int:
    """Position of the intermediate ``T`` (the producer's only store target) among the producer's parameters."""
    _prefix, _loop, _body, store = _producer_parts(producer)
    target = store["operands"][1][0]
    params = [pid for pid, _ in producer["parameters"]]
    if target not in params:
        raise _refuse("producer does not store into a kernel parameter")
    return params.index(target)


def _clone(ops: list[dict], ids: _Ids, env: dict[int, int], site_load) -> list[dict]:
    """Clone ``ops`` renaming operands through ``env`` and results fresh; ``site_load(op, env)`` returns the
    replacement of a load of the intermediate (or None to clone it)."""
    out = []
    for op in ops:
        replaced = site_load(op, env)
        if replaced is not None:
            out.extend(replaced)
            continue
        operands = [[env[oid], ty] for oid, ty in op["operands"]]
        regions = []
        for region in op["regions"]:
            inner = dict(env)
            arguments = []
            for oid, ty in region["arguments"]:
                nid = ids.fresh()
                inner[oid] = nid
                arguments.append([nid, ty])
            regions.append({"arguments": arguments, "operations": _clone(region["operations"], ids, inner, site_load)})
        results = []
        for oid, ty in op["results"]:
            nid = ids.fresh()
            env[oid] = nid
            results.append([nid, ty])
        out.append(_op(op["name"], operands, results, copy.deepcopy(op["attributes"]), regions))
    return out


def _number_sites(ops: list[dict], counter: list[int]) -> None:
    for op in ops:
        for region in op["regions"]:
            _number_sites(region["operations"], counter)
        counter[0] += 1
        op["site"] = counter[0]


def synthesize_inline_producer(
    producer: dict[str, Any],
    consumer: dict[str, Any],
    *,
    fused_symbol: str,
    consumer_intermediate_param: int,
    mode: str,
    a_args: list[dict[str, Any]] | None = None,
    b_args: list[dict[str, Any]] | None = None,
    guard: bool = True,
) -> dict[str, Any] | tuple[dict[str, Any], list[dict[str, Any]]]:
    """The inline candidate (normalized-source/v1 AST) of ``producer`` into ``consumer``.

    ``guard=True``: form F3g, every load ``T[e]`` becomes ``e < N ? A(e) : T[e]``. ``guard=False``: form F3 at a
    runtime bound, every load becomes ``A(e)`` with no branch and no load of ``T``; the checker must prove ``e < N``
    (``range_fusable``, from the pipeline's scaled-argument table).

    Returns ``cand`` when ``a_args is None``, else ``(cand, a_args + b_args)``.
    """
    if mode != "drop":
        raise Rejected(
            f"inline_producer supports mode='drop' only, got {mode!r}",
            code="invalid_mode",
            diagnostic={"code": "invalid_mode", "family": "inline_producer",
                        "detail": "the intermediate must be internal and read by no later stage; list every consumer "
                                  "(fuse([producer, c1, c2, ...])) to inline into all of them and drop the producer "
                                  "(see docs/passes/fuse.inline_producer.md)"},
        )
    prefix_a, loop_a, body_a, store_a = _producer_parts(producer)
    params_a, params_b = producer["parameters"], consumer["parameters"]
    if not 0 <= consumer_intermediate_param < len(params_b):
        raise _refuse("bad consumer intermediate parameter position")
    t_b = params_b[consumer_intermediate_param][0]
    upper_a = loop_a["operands"][1][0]
    if upper_a not in {pid for pid, _ in params_a}:
        raise _refuse("producer loop bound is not a kernel parameter")
    induction_a = loop_a["regions"][0]["arguments"][0][0]
    stored_a = store_a["operands"][0][0]
    element_ty = next((ty for oid, ty in [r for op in body_a for r in op["results"]] if oid == stored_a), None)
    if element_ty is None:
        raise _refuse("producer stores a value its body does not compute")

    ids = _Ids()
    env_a: dict[int, int] = {}
    env_b: dict[int, int] = {}
    fused_params = []
    for oid, ty in params_a:
        env_a[oid] = ids.fresh()
        fused_params.append([env_a[oid], copy.deepcopy(ty)])
    for oid, ty in params_b:
        env_b[oid] = ids.fresh()
        fused_params.append([env_b[oid], copy.deepcopy(ty)])

    no_site = lambda op, env: None  # noqa: E731
    fused_ops = _clone(prefix_a, ids, env_a, no_site)
    sites = [0]

    def site_load(op: dict, env: dict[int, int]):
        if op["name"] != "memref.load" or op["operands"][0][0] != t_b:
            if any(oid == t_b for oid, _ in op["operands"]):
                raise _refuse(f"consumer uses the intermediate other than by a load ({op['name']})")
            return None
        if len(op["operands"]) != 2:
            raise _refuse("consumer reads the intermediate with more than one index")
        sites[0] += 1
        index = env[op["operands"][1][0]]
        if not guard:
            inner = dict(env_a)
            inner[induction_a] = index
            block = _clone(body_a, ids, inner, no_site)
            env[op["results"][0][0]] = inner[stored_a]
            return block
        compare = ids.fresh()
        out = [_op("arith.cmpi", [[index, "index"], [env_a[upper_a], "index"]], [[compare, "i1"]],
                   {"predicate": {"kind": "integer", "value": _PREDICATE_SLT, "type": "i64"}})]
        inner = dict(env_a)
        inner[induction_a] = index
        yes = _clone(body_a, ids, inner, no_site)
        yes.append(_op("scf.yield", [[inner[stored_a], element_ty]], []))
        fallback = ids.fresh()
        no = [_op("memref.load", [[env[t_b], op["operands"][0][1]], [index, "index"]], [[fallback, element_ty]]),
              _op("scf.yield", [[fallback, element_ty]], [])]
        loaded = ids.fresh()
        env[op["results"][0][0]] = loaded
        out.append(_op("scf.if", [[compare, "i1"]], [[loaded, op["results"][0][1]]], {},
                       [{"arguments": [], "operations": yes}, {"arguments": [], "operations": no}]))
        return out

    fused_ops.extend(_clone(consumer["body"]["operations"], ids, env_b, site_load))
    if sites[0] == 0:
        raise _refuse("consumer does not load the intermediate")
    _number_sites(fused_ops, [0])
    cand = {
        "schema": "kcert.normalized-source/v1",
        "gpu_symbol": consumer.get("gpu_symbol", "device"),
        "kernel_symbol": fused_symbol,
        "parameters": fused_params,
        "body": {"arguments": copy.deepcopy(fused_params), "operations": fused_ops},
        "declarations": {"gpu.kernel": {"kind": "unit"}},
        "text_binding": copy.deepcopy(consumer.get("text_binding", {})),
    }
    if a_args is not None:
        return cand, copy.deepcopy(list(a_args)) + copy.deepcopy(list(b_args or []))
    return cand
