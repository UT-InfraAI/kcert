"""Untrusted AST-level candidate generator for horizontal sibling loop fusion.

Operates STRICTLY on KCert's normalized JSON AST (ZERO regexes on MLIR text).
Supports arbitrary multi-store primitive loop bodies so multi-way horizontal
fusion (`s.fuse([s1, s2, s3], via="horizontal")`) chains cleanly. Every
synthesized candidate is submitted to the sealed Coq checker
(`program_horizontal_fuse_check`) for verification.
"""
from __future__ import annotations

import copy
from typing import Any

from kcert.diagnostics import Rejected
from kcert.synthesize.same_index import (
    _build_param_maps,
    _clone_and_remap_ops,
    _find_single_flat_loop,
    _prune_and_renumber_params,
)


def _check_primitive_loop_body(ops: list[dict[str, Any]], label: str) -> list[dict[str, Any]]:
    """Verify loop body ends in scf.yield and contains no nested regions/control flow."""
    if len(ops) < 1 or ops[-1]["name"] != "scf.yield":
        raise Rejected(
            f"horizontal fusion {label} loop body must end in scf.yield",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "horizontal",
                "reason": f"{label} loop missing scf.yield",
            },
        )
    body = ops[:-1]
    for op in body:
        if op.get("regions"):
            raise Rejected(
                f"horizontal fusion requires flat primitive loop bodies (found nested {op['name']})",
                code="template_refused",
                diagnostic={
                    "code": "template_refused",
                    "family": "horizontal",
                    "reason": f"{label} loop contains nested {op['name']}",
                },
            )
    return body


def synthesize_horizontal_fusion(
    stage_a: dict[str, Any],
    stage_b: dict[str, Any],
    *,
    fused_symbol: str,
    a_args: list[dict[str, Any]] | None = None,
    b_args: list[dict[str, Any]] | None = None,
    **_unused: Any,
) -> dict[str, Any] | tuple[dict[str, Any], list[dict[str, Any]]]:
    """Synthesize a candidate horizontally fused normalized-source/v1 AST from two sibling loops.

    Returns ``cand_norm`` when ``a_args is None``, or ``(cand_norm, fused_args)``
    when ``a_args`` and ``b_args`` are supplied.
    """
    a_prefix, a_for = _find_single_flat_loop(stage_a, family="horizontal")
    b_prefix, b_for = _find_single_flat_loop(stage_b, family="horizontal")

    if len(a_for["regions"][0]["arguments"]) != 1 or len(b_for["regions"][0]["arguments"]) != 1:
        raise Rejected(
            "horizontal fusion requires flat loops with no iter_args",
            code="template_refused",
            diagnostic={
                "code": "template_refused",
                "family": "horizontal",
                "reason": "loops must have single induction argument and no iter_args",
            },
        )

    a_body = _check_primitive_loop_body(a_for["regions"][0]["operations"], "first")
    b_body = _check_primitive_loop_body(b_for["regions"][0]["operations"], "second")

    a_iv_ssa, a_iv_ty = a_for["regions"][0]["arguments"][0]
    b_iv_ssa, _b_iv_ty = b_for["regions"][0]["arguments"][0]

    fused_params, fused_args, a_map, b_map, next_id = _build_param_maps(
        stage_a["parameters"], stage_b["parameters"], a_args, b_args
    )
    next_site = [0]

    # Prefix: a_prefix ++ b_prefix (matches HorizontalFusion.v exact length split)
    fused_prefix = _clone_and_remap_ops(a_prefix, a_map, next_id, next_site)
    fused_prefix.extend(_clone_and_remap_ops(b_prefix, b_map, next_id, next_site))

    # Fused loop: A's bounds/step, shared induction variable iF, bodyA ++ bodyB ++ [scf.yield]
    for_operands = [[a_map[oid], ty] for oid, ty in a_for["operands"]]
    iv_new = next_id[0]
    next_id[0] += 1
    for_args = [[iv_new, copy.deepcopy(a_iv_ty)]]

    a_local = dict(a_map)
    a_local[a_iv_ssa] = iv_new
    b_local = dict(b_map)
    b_local[b_iv_ssa] = iv_new

    fused_loop_ops = _clone_and_remap_ops(a_body, a_local, next_id, next_site)
    fused_loop_ops.extend(_clone_and_remap_ops(b_body, b_local, next_id, next_site))
    next_site[0] += 1
    fused_loop_ops.append(
        {
            "name": "scf.yield",
            "operands": [],
            "results": [],
            "attributes": {},
            "regions": [],
            "site": next_site[0],
        }
    )

    next_site[0] += 1
    fused_for = {
        "name": "scf.for",
        "operands": for_operands,
        "results": [],
        "attributes": copy.deepcopy(a_for["attributes"]),
        "regions": [{"arguments": for_args, "operations": fused_loop_ops}],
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
        "gpu_symbol": stage_a.get("gpu_symbol", "device"),
        "kernel_symbol": fused_symbol,
        "parameters": fused_params,
        "body": fused_body,
        "declarations": {"gpu.kernel": {"kind": "unit"}},
        "text_binding": copy.deepcopy(stage_a.get("text_binding", {})),
    }
    if fused_args is not None:
        return cand, fused_args
    return cand
