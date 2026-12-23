"""Neuron NKI Beta 2 backend: AST subset validator, zero-spill NEFF inspector, and compile driver.

Enforces the deterministic NKI Beta 2 subset targeting AWS Trainium (NCv2 / trn1@v0):
- Strict NKI Beta 2 imports only (`nki`, `nki.language as nl`, `nki.isa as nisa`); rejects
  deprecated `neuronxcc.nki`.
- Explicit `@nki.jit` kernel entry point(s).
- Explicit constant `address=(p_off, f_byte_off)` on every `nl.sbuf` and `nl.psum` allocation
  with compile-time bounds verification against the target NeuronCore architecture.
- Hardware safety rules for NCv2 (`trn1`): rejects `nisa.tensor_copy(..., engine=nisa.engine.scalar)`
  and rejects `nisa.nc_transpose(..., engine=nisa.engine.tensor)` unless explicitly opted into
  non-bit-exact mode.
- Zero-spill enforcement on Neuron compiler metrics / NEFF companion dumps.
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import py_compile
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

from runtime import profiles

__all__ = [
    "NkiValidationError",
    "NkiSpillError",
    "validate_nki_source",
    "verify_nki_lifecycle_manifest",
    "inspect_neff_spills",
    "compile_nki_source",
]


class NkiValidationError(ValueError):
    """Raised when NKI Beta 2 source violates the deterministic subset or hardware bounds."""


class NkiSpillError(RuntimeError):
    """Raised when Neuron compiler metrics report non-zero SBUF/PSUM spill traffic."""

    def __init__(self, message: str, *, spill_save_bytes: int = 0, spill_reload_bytes: int = 0) -> None:
        super().__init__(message)
        self.spill_save_bytes = spill_save_bytes
        self.spill_reload_bytes = spill_reload_bytes


_ARCH_LIMITS: dict[str, dict[str, int]] = {
    "nc_v2": {
        "sbuf_partitions": 128,
        "sbuf_partition_bytes": 196608,
        "psum_banks": 8,
        "psum_bank_fp32_elems": 512,
        "psum_bank_bytes": 512 * 4,
    },
    "nc_v3": {
        "sbuf_partitions": 128,
        "sbuf_partition_bytes": 229376,
        "psum_banks": 8,
        "psum_bank_fp32_elems": 512,
        "psum_bank_bytes": 512 * 4,
    },
}

_DTYPE_BYTES: dict[str, int] = {
    "float32": 4,
    "fp32": 4,
    "bfloat16": 2,
    "bf16": 2,
    "float16": 2,
    "fp16": 2,
    "int32": 4,
    "uint32": 4,
    "int16": 2,
    "uint16": 2,
    "int8": 1,
    "uint8": 1,
    "float8_e4m3": 1,
    "float8_e4m3fn": 1,
    "float8_e5m2": 1,
    "bool_": 1,
}

_FORBIDDEN_CALLS: frozenset[str] = frozenset({
    "eval", "exec", "__import__", "compile", "open", "getattr", "setattr",
    "delattr", "globals", "locals", "vars", "breakpoint", "input",
})

_SAFE_BUILTINS: frozenset[str] = frozenset({
    "range", "len", "min", "max", "int", "float", "bool", "tuple", "list",
    "enumerate", "zip", "abs", "sum", "divmod",
})


def _attr_chain(node: ast.AST) -> str | None:
    """Return dotted attribute chain like 'nisa.engine.scalar', or None."""
    parts: list[str] = []
    cur: ast.AST | None = node
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        return ".".join(reversed(parts))
    return None


def _normalize_chain(chain: str | None) -> str | None:
    """Normalize nki.language.* -> nl.* and nki.isa.* -> nisa.* so fully-qualified calls cannot bypass checks."""
    if chain is None:
        return None
    if chain.startswith("nki.language."):
        return "nl." + chain[len("nki.language."):]
    if chain.startswith("nki.isa."):
        return "nisa." + chain[len("nki.isa."):]
    return chain


_VALID_BUFFERS: frozenset[str] = frozenset({"nl.sbuf", "nl.psum", "nl.hbm", "nl.shared_hbm"})
_ENGINE_ALIASES: dict[str, str] = {
    "nisa.vector_engine": "nisa.engine.vector",
    "nisa.tensor_engine": "nisa.engine.tensor",
    "nisa.scalar_engine": "nisa.engine.scalar",
    "nisa.gpsimd_engine": "nisa.engine.gpsimd",
    "nisa.dma_engine": "nisa.engine.dma",
    "nisa.unknown_engine": "nisa.engine.unknown",
}
_VALID_ENGINES: frozenset[str] = frozenset({
    "nisa.engine.vector",
    "nisa.engine.tensor",
    "nisa.engine.scalar",
    "nisa.engine.gpsimd",
    "nisa.engine.dma",
    "nisa.engine.unknown",
})


def _normalize_engine(chain: str | None) -> str | None:
    norm = _normalize_chain(chain)
    if norm is None:
        return None
    return _ENGINE_ALIASES.get(norm, norm)


def _eval_const_int(node: ast.AST, env: dict[str, int]) -> int | None:
    """Safely evaluate a constant integer expression using literal/constant env."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        val = _eval_const_int(node.operand, env)
        if val is None:
            return None
        if isinstance(node.op, ast.UAdd):
            return +val
        if isinstance(node.op, ast.USub):
            return -val
        return None
    if isinstance(node, ast.BinOp):
        left = _eval_const_int(node.left, env)
        right = _eval_const_int(node.right, env)
        if left is None or right is None:
            return None
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.FloorDiv) and right != 0:
            return left // right
        if isinstance(node.op, ast.Mod) and right != 0:
            return left % right
        return None
    return None


def _eval_int_tuple(node: ast.AST, env: dict[str, int]) -> tuple[int, ...] | None:
    if isinstance(node, (ast.Tuple, ast.List)):
        out: list[int] = []
        for elt in node.elts:
            v = _eval_const_int(elt, env)
            if v is None:
                return None
            out.append(v)
        return tuple(out)
    v = _eval_const_int(node, env)
    if v is not None:
        return (v,)
    return None


def _extract_dtype_bytes(node: ast.AST | None) -> tuple[str, int]:
    if node is None:
        return ("float32", 4)
    chain = _attr_chain(node)
    if chain is not None:
        leaf = chain.split(".")[-1]
        if leaf in _DTYPE_BYTES:
            return (leaf, _DTYPE_BYTES[leaf])
    if isinstance(node, ast.Constant) and isinstance(node.value, str) and node.value in _DTYPE_BYTES:
        return (node.value, _DTYPE_BYTES[node.value])
    raise NkiValidationError(f"unsupported or dynamic dtype in nl.ndarray: {ast.dump(node)}")


def _is_nki_jit_decorator(dec: ast.AST) -> bool:
    if isinstance(dec, ast.Call):
        return _attr_chain(dec.func) == "nki.jit"
    return _attr_chain(dec) == "nki.jit"


def _validate_imports(tree: ast.Module) -> None:
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                name = alias.name
                asname = alias.asname
                if name.startswith("neuronxcc"):
                    raise NkiValidationError(
                        f"deprecated import {name!r} is forbidden; use NKI Beta 2 (nki / nki.language / nki.isa)"
                    )
                allowed = (
                    (name == "nki" and asname in (None, "nki"))
                    or (name == "nki.language" and asname == "nl")
                    or (name == "nki.isa" and asname == "nisa")
                )
                if not allowed:
                    raise NkiValidationError(
                        f"disallowed import {name!r} (as {asname!r}); only 'import nki', "
                        "'import nki.language as nl', and 'import nki.isa as nisa' are permitted"
                    )
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod.startswith("neuronxcc"):
                raise NkiValidationError(
                    f"deprecated import from {mod!r} is forbidden; use NKI Beta 2 (nki / nki.language / nki.isa)"
                )
            if mod == "__future__":
                continue
            raise NkiValidationError(
                f"disallowed 'from {mod} import ...'; only 'import nki', "
                "'import nki.language as nl', and 'import nki.isa as nisa' are permitted"
            )


def _collect_const_env(nodes: list[ast.stmt], base: dict[str, int] | None = None) -> dict[str, int]:
    env = dict(base or {})
    for stmt in nodes:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            val = _eval_const_int(stmt.value, env)
            if val is not None:
                env[stmt.targets[0].id] = val
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            val = _eval_const_int(stmt.value, env)
            if val is not None:
                env[stmt.target.id] = val
    return env


def _collect_psum_vars(node: ast.AST) -> set[str]:
    """Collect variable names assigned to nl.ndarray(..., buffer=nl.psum) within an AST subtree."""
    psum_vars: set[str] = set()
    for sub in ast.walk(node):
        var_name: str | None = None
        val: ast.AST | None = None
        if isinstance(sub, ast.Assign) and len(sub.targets) == 1 and isinstance(sub.targets[0], ast.Name):
            var_name = sub.targets[0].id
            val = sub.value
        elif isinstance(sub, ast.AnnAssign) and isinstance(sub.target, ast.Name) and sub.value is not None:
            var_name = sub.target.id
            val = sub.value
        if var_name is None or not isinstance(val, ast.Call):
            continue
        if _normalize_chain(_attr_chain(val.func)) != "nl.ndarray":
            continue
        kw = {k.arg: k.value for k in val.keywords if k.arg is not None}
        buf_node = kw["buffer"] if "buffer" in kw else (val.args[2] if len(val.args) >= 3 else None)
        buf_chain = "nl.sbuf" if buf_node is None else _normalize_chain(_attr_chain(buf_node))
        if buf_chain == "nl.psum":
            psum_vars.add(var_name)
    return psum_vars


def _eval_const_float(node: ast.AST | None) -> float | None:
    """Safely evaluate a constant numeric/rational float literal expression."""
    if node is None:
        return None
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return float(node.value)
    if isinstance(node, ast.UnaryOp):
        val = _eval_const_float(node.operand)
        if val is None:
            return None
        if isinstance(node.op, ast.UAdd):
            return +val
        if isinstance(node.op, ast.USub):
            return -val
        return None
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left = _eval_const_float(node.left)
        right = _eval_const_float(node.right)
        if left is None or right is None or right == 0.0:
            return None
        return left / right
    return None


def _check_fn_psum_capacity_and_uniformity(
    fn_node: ast.FunctionDef,
    *,
    max_banks: int,
    nc_arch: str,
) -> None:
    """Enforce uniform pinned vs. unpinned nl.psum allocations and 8-bank live PSUM capacity.

    Tracks simultaneously live unpinned ``nl.psum`` allocations in lexical/control-flow order
    so 9+ simultaneous unpinned PSUM allocations are rejected even when ``manifest=None``.
    """
    seen_pinned_psum = False
    seen_unpinned_psum = False
    declared_unpinned_vars: set[str] = set()
    anon_counter = 0

    def _handle_call(call: ast.Call, assigned_var: str | None, live: set[str]) -> None:
        nonlocal seen_pinned_psum, seen_unpinned_psum, anon_counter
        # Visit nested call expressions in arguments first (rare in NKI subset).
        for arg in call.args:
            for sub in ast.walk(arg):
                if isinstance(sub, ast.Call):
                    _handle_call(sub, None, live)
        for kw_arg in call.keywords:
            for sub in ast.walk(kw_arg.value):
                if isinstance(sub, ast.Call):
                    _handle_call(sub, None, live)

        chain = _normalize_chain(_attr_chain(call.func))
        if chain is None:
            return

        if chain == "nl.ndarray":
            kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
            buf_node = kw["buffer"] if "buffer" in kw else (call.args[2] if len(call.args) >= 3 else None)
            buf_chain = "nl.sbuf" if buf_node is None else _normalize_chain(_attr_chain(buf_node))
            if buf_chain != "nl.psum":
                return
            if "address" in kw:
                seen_pinned_psum = True
            else:
                seen_unpinned_psum = True
            if seen_pinned_psum and seen_unpinned_psum:
                raise NkiValidationError(
                    f"line {call.lineno}: mixed pinned and unpinned nl.psum allocations are forbidden"
                )
            if "address" not in kw:
                if assigned_var is not None:
                    key = assigned_var
                    declared_unpinned_vars.add(assigned_var)
                else:
                    key = f"<anon_psum_{anon_counter}>"
                    anon_counter += 1
                live.add(key)
                if len(live) > max_banks:
                    raise NkiValidationError(
                        f"line {call.lineno}: simultaneously live unpinned nl.psum allocations "
                        f"({len(live)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                        f"{sorted(live)}"
                    )
            return

        if not chain.startswith("nisa."):
            return
        op_name = chain.split(".", 1)[1]
        kw = {k.arg: k.value for k in call.keywords if k.arg is not None}

        if op_name in ("nc_matmul", "nc_transpose"):
            dst_node = call.args[0] if call.args else kw.get("dst")
            dst_var = _base_var_name(dst_node)
            if dst_var in declared_unpinned_vars:
                live.add(dst_var)
                if len(live) > max_banks:
                    raise NkiValidationError(
                        f"line {call.lineno}: simultaneously live unpinned nl.psum allocations "
                        f"({len(live)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                        f"{sorted(live)}"
                    )
        elif op_name == "tensor_copy":
            dst_node = call.args[0] if call.args else kw.get("dst")
            src_node = call.args[1] if len(call.args) >= 2 else kw.get("src")
            dst_var = _base_var_name(dst_node)
            src_var = _base_var_name(src_node)
            if src_var in declared_unpinned_vars:
                live.discard(src_var)
            if dst_var in declared_unpinned_vars:
                live.add(dst_var)
                if len(live) > max_banks:
                    raise NkiValidationError(
                        f"line {call.lineno}: simultaneously live unpinned nl.psum allocations "
                        f"({len(live)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                        f"{sorted(live)}"
                    )
        elif op_name in ("activation", "activation_reduce"):
            data_node = call.args[2] if len(call.args) >= 3 else kw.get("data")
            data_var = _base_var_name(data_node)
            if data_var in declared_unpinned_vars:
                live.discard(data_var)
        elif op_name == "tensor_scalar":
            dst_node = call.args[0] if call.args else kw.get("dst")
            data_node = call.args[1] if len(call.args) >= 2 else kw.get("data")
            dst_var = _base_var_name(dst_node)
            data_var = _base_var_name(data_node)
            if data_var in declared_unpinned_vars:
                live.discard(data_var)
            if dst_var in declared_unpinned_vars:
                live.add(dst_var)
                if len(live) > max_banks:
                    raise NkiValidationError(
                        f"line {call.lineno}: simultaneously live unpinned nl.psum allocations "
                        f"({len(live)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                        f"{sorted(live)}"
                    )

    def _walk_expr_calls(expr: ast.AST, live: set[str]) -> None:
        if isinstance(expr, ast.Call):
            _handle_call(expr, None, live)
            return
        for child in ast.iter_child_nodes(expr):
            _walk_expr_calls(child, live)

    def _walk_stmts(stmts: list[ast.stmt], live: set[str]) -> set[str]:
        cur = set(live)
        for stmt in stmts:
            if isinstance(stmt, ast.Assign):
                if (
                    len(stmt.targets) == 1
                    and isinstance(stmt.targets[0], ast.Name)
                    and isinstance(stmt.value, ast.Call)
                ):
                    _handle_call(stmt.value, stmt.targets[0].id, cur)
                else:
                    _walk_expr_calls(stmt.value, cur)
            elif isinstance(stmt, ast.AnnAssign):
                if stmt.value is not None:
                    if isinstance(stmt.target, ast.Name) and isinstance(stmt.value, ast.Call):
                        _handle_call(stmt.value, stmt.target.id, cur)
                    else:
                        _walk_expr_calls(stmt.value, cur)
            elif isinstance(stmt, ast.Expr):
                _walk_expr_calls(stmt.value, cur)
            elif isinstance(stmt, ast.If):
                _walk_expr_calls(stmt.test, cur)
                live_then = _walk_stmts(stmt.body, set(cur))
                live_else = _walk_stmts(stmt.orelse, set(cur))
                cur = live_then | live_else
                if len(cur) > max_banks:
                    raise NkiValidationError(
                        f"line {stmt.lineno}: simultaneously live unpinned nl.psum allocations "
                        f"({len(cur)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                        f"{sorted(cur)}"
                    )
            elif isinstance(stmt, (ast.For, ast.While)):
                if isinstance(stmt, ast.For):
                    _walk_expr_calls(stmt.iter, cur)
                else:
                    _walk_expr_calls(stmt.test, cur)
                live_iter1 = _walk_stmts(stmt.body, set(cur))
                if live_iter1 - cur:
                    live_iter2 = _walk_stmts(stmt.body, cur | live_iter1)
                    cur = live_iter1 | live_iter2
                else:
                    cur = live_iter1
                if stmt.orelse:
                    cur = _walk_stmts(stmt.orelse, cur)
            elif isinstance(stmt, ast.With):
                for item in stmt.items:
                    _walk_expr_calls(item.context_expr, cur)
                cur = _walk_stmts(stmt.body, cur)
            else:
                for child in ast.iter_child_nodes(stmt):
                    if isinstance(child, ast.expr):
                        _walk_expr_calls(child, cur)
        return cur

    _walk_stmts(fn_node.body, set())


def validate_nki_source(
    code: str,
    *,
    nc_arch: str = "nc_v2",
    allow_non_bit_exact_transpose: bool = False,
    allow_unpinned_sbuf: bool | None = None,
    manifest: dict[str, Any] | str | None = None,
) -> dict[str, Any]:
    """Validate NKI Beta 2 Python source against the strict deterministic subset.

    Returns structured metadata:
    ``kernel_name``, ``kernel_names``, ``nc_arch``, ``sbuf_allocations``,
    ``psum_allocations``, ``psum_banks_used``, ``nisa_ops``, ``sha256``.
    When ``manifest`` is provided, also runs ``verify_nki_lifecycle_manifest``.
    """
    parsed_manifest: dict[str, Any] | None = None
    if manifest is not None:
        parsed_manifest = _load_nki_manifest(manifest)
        if "sbuf_ssa_unpin" in parsed_manifest and type(parsed_manifest["sbuf_ssa_unpin"]) is not bool:
            raise NkiValidationError(
                f"sbuf_ssa_unpin must be a bool, got {parsed_manifest['sbuf_ssa_unpin']!r}"
            )
        manifest_unpin = bool(parsed_manifest.get("sbuf_ssa_unpin", False))
        if allow_unpinned_sbuf is False and manifest_unpin is True:
            raise NkiValidationError(
                "manifest.sbuf_ssa_unpin=True conflicts with explicit allow_unpinned_sbuf=False"
            )
        effective_allow_unpinned = manifest_unpin if allow_unpinned_sbuf is None else bool(allow_unpinned_sbuf)
    else:
        effective_allow_unpinned = bool(allow_unpinned_sbuf) if allow_unpinned_sbuf is not None else False
    if not isinstance(code, str) or not code.strip():
        raise NkiValidationError("NKI source must be a non-empty string")
    if nc_arch not in _ARCH_LIMITS:
        raise NkiValidationError(f"unsupported nc_arch: {nc_arch!r}")
    limits = _ARCH_LIMITS[nc_arch]

    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        raise NkiValidationError(f"Python syntax error in NKI source: {exc}") from exc

    _validate_imports(tree)

    defined_funcs: set[str] = set()
    kernel_names: list[str] = []
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            defined_funcs.add(node.name)
            if any(_is_nki_jit_decorator(d) for d in node.decorator_list):
                kernel_names.append(node.name)

    if not kernel_names:
        raise NkiValidationError("NKI source must define at least one @nki.jit decorated kernel function")

    lines = code.splitlines()
    module_consts = _collect_const_env(tree.body)

    sbuf_allocations: list[dict[str, Any]] = []
    psum_allocations: list[dict[str, Any]] = []
    psum_banks_used: set[int] = set()
    nisa_ops: list[str] = []

    def _check_call(call: ast.Call, const_env: dict[str, int], psum_vars: set[str]) -> None:
        if any(isinstance(a, ast.Starred) for a in call.args):
            raise NkiValidationError(
                f"line {call.lineno}: *args unpacking is forbidden in deterministic NKI subset"
            )
        if any(k.arg is None for k in call.keywords):
            raise NkiValidationError(
                f"line {call.lineno}: **kwargs unpacking is forbidden in deterministic NKI subset"
            )

        raw_chain = _attr_chain(call.func)
        chain = _normalize_chain(raw_chain)
        if chain is None:
            raise NkiValidationError(
                f"line {call.lineno}: undeclared or dynamic call target is forbidden in deterministic NKI subset"
            )
        root = chain.split(".")[0]
        if chain in _FORBIDDEN_CALLS or root in _FORBIDDEN_CALLS:
            raise NkiValidationError(f"line {call.lineno}: forbidden dynamic call {chain!r}")

        # Allowed call targets: nki.*, nl.*, nisa.*, defined helper functions, safe builtins,
        # or method calls on local tensor/container variables (.reshape, .ap, .append, etc.).
        if "." not in chain:
            if chain not in _SAFE_BUILTINS and chain not in defined_funcs:
                raise NkiValidationError(
                    f"line {call.lineno}: undeclared call {chain!r} is forbidden in deterministic NKI subset"
                )
        else:
            if root not in ("nki", "nl", "nisa") and chain.split(".")[-1] not in ("reshape", "ap", "view", "append"):
                raise NkiValidationError(
                    f"line {call.lineno}: disallowed call {chain!r} outside nki/nl/nisa"
                )

        if chain == "nl.ndarray":
            kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
            if "buffer" in kw:
                buf_node: ast.AST | None = kw["buffer"]
            elif len(call.args) >= 3:
                buf_node = call.args[2]
            else:
                buf_node = None

            if buf_node is None:
                buf_chain = "nl.sbuf"
            else:
                buf_chain = _normalize_chain(_attr_chain(buf_node))
                if buf_chain not in _VALID_BUFFERS:
                    raise NkiValidationError(
                        f"line {call.lineno}: nl.ndarray buffer must be a literal nl.sbuf, nl.psum, "
                        f"nl.hbm, or nl.shared_hbm (got {buf_chain!r})"
                    )

            if buf_chain in ("nl.sbuf", "nl.psum"):
                unpinned_buf = (effective_allow_unpinned and "address" not in kw)
                if unpinned_buf:
                    p_off, f_byte_off = 0, 0
                else:
                    if "address" not in kw:
                        raise NkiValidationError(
                            f"line {call.lineno}: {buf_chain} allocation must specify explicit constant address=(p_off, f_byte_off)"
                        )
                    addr = _eval_int_tuple(kw["address"], const_env)
                    if addr is None or len(addr) != 2:
                        raise NkiValidationError(
                            f"line {call.lineno}: {buf_chain} address must be a constant 2-tuple (p_off, f_byte_off)"
                        )
                    p_off, f_byte_off = addr
                    if p_off < 0 or f_byte_off < 0:
                        raise NkiValidationError(
                            f"line {call.lineno}: {buf_chain} address ({p_off}, {f_byte_off}) must be non-negative"
                        )

                shape_node = call.args[0] if call.args else kw.get("shape")
                if shape_node is None:
                    raise NkiValidationError(f"line {call.lineno}: nl.ndarray missing shape argument")
                shape = _eval_int_tuple(shape_node, const_env)
                if shape is None or len(shape) == 0 or any(d <= 0 for d in shape):
                    raise NkiValidationError(
                        f"line {call.lineno}: {buf_chain} allocation shape must be a constant positive tuple"
                    )
                p_len = shape[0]
                f_elems = math.prod(shape[1:]) if len(shape) > 1 else 1

                dtype_node = call.args[1] if len(call.args) >= 2 else kw.get("dtype")
                dtype_name, itemsize = _extract_dtype_bytes(dtype_node)
                f_byte_len = f_elems * itemsize

                if p_off + p_len > limits["sbuf_partitions"]:
                    raise NkiValidationError(
                        f"line {call.lineno}: {buf_chain} partition range [{p_off}, {p_off + p_len}) "
                        f"exceeds {limits['sbuf_partitions']} partitions on {nc_arch}"
                    )

                if buf_chain == "nl.sbuf":
                    if f_byte_off + f_byte_len > limits["sbuf_partition_bytes"]:
                        raise NkiValidationError(
                            f"line {call.lineno}: nl.sbuf free-dim byte range "
                            f"[{f_byte_off}, {f_byte_off + f_byte_len}) exceeds "
                            f"{limits['sbuf_partition_bytes']} bytes on {nc_arch}"
                        )
                    sbuf_allocations.append({
                        "line": call.lineno,
                        "shape": list(shape),
                        "dtype": dtype_name,
                        "address": None if unpinned_buf else [p_off, f_byte_off],
                        "p_len": p_len,
                        "f_byte_len": f_byte_len,
                    })
                else:
                    if f_elems > limits["psum_bank_fp32_elems"]:
                        raise NkiValidationError(
                            f"line {call.lineno}: nl.psum free-dim elements {f_elems} exceeds "
                            f"{limits['psum_bank_fp32_elems']} on {nc_arch}"
                        )
                    if unpinned_buf:
                        psum_allocations.append({
                            "line": call.lineno,
                            "shape": list(shape),
                            "dtype": dtype_name,
                            "address": None,
                            "bank_id": None,
                            "p_len": p_len,
                            "f_elems": f_elems,
                        })
                    else:
                        bank_bytes = limits["psum_bank_bytes"]
                        bank_id = f_byte_off // bank_bytes
                        in_bank_off = f_byte_off % bank_bytes
                        if not (0 <= bank_id < limits["psum_banks"]):
                            raise NkiValidationError(
                                f"line {call.lineno}: nl.psum bank_id {bank_id} out of range 0..{limits['psum_banks'] - 1}"
                            )
                        if in_bank_off + f_byte_len > bank_bytes:
                            raise NkiValidationError(
                                f"line {call.lineno}: nl.psum allocation crosses bank boundary "
                                f"(bank={bank_id}, in_bank_off={in_bank_off}, bytes={f_byte_len} > {bank_bytes})"
                            )
                        psum_banks_used.add(bank_id)
                        psum_allocations.append({
                            "line": call.lineno,
                            "shape": list(shape),
                            "dtype": dtype_name,
                            "address": [p_off, f_byte_off],
                            "bank_id": bank_id,
                            "p_len": p_len,
                            "f_elems": f_elems,
                        })

        if chain.startswith("nisa."):
            op_name = chain.split(".", 1)[1]
            nisa_ops.append(op_name)
            kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
            engine_chain = _normalize_engine(_attr_chain(kw["engine"])) if "engine" in kw else None

            if nc_arch == "nc_v2" and op_name == "core_barrier":
                raise NkiValidationError(
                    f"line {call.lineno}: nisa.core_barrier requires nc_v3 (trn2, LNC=2) and is unsupported on nc_v2 (trn1)"
                )

            if nc_arch == "nc_v2" and op_name == "nc_matmul" and "perf_mode" in kw:
                pm_chain = _normalize_chain(_attr_chain(kw["perf_mode"]))
                if pm_chain == "nisa.matmul_perf_mode.double_row":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.nc_matmul(..., perf_mode=nisa.matmul_perf_mode.double_row) "
                        "requires nc_v3 (trn2) and is unsupported on nc_v2 (trn1)"
                    )

            if op_name == "memset":
                dst_node = call.args[0] if call.args else kw.get("dst")
                dst_var = _base_var_name(dst_node)
                if "engine" in kw and engine_chain not in _VALID_ENGINES:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.memset requires a valid literal "
                        f"engine=nisa.engine.<name> (got {engine_chain!r})"
                    )
                if dst_var in psum_vars and engine_chain == "nisa.engine.gpsimd":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.memset on PSUM buffer {dst_var!r} "
                        "cannot use nisa.engine.gpsimd"
                    )

            if op_name == "tensor_scalar":
                dst_node = call.args[0] if call.args else kw.get("dst")
                data_node = call.args[1] if len(call.args) >= 2 else kw.get("data")
                dst_var = _base_var_name(dst_node)
                data_var = _base_var_name(data_node)
                if "engine" in kw and engine_chain not in _VALID_ENGINES:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar requires a valid literal "
                        f"engine=nisa.engine.<name> (got {engine_chain!r})"
                    )
                eff_engine = engine_chain if "engine" in kw else "nisa.engine.vector"
                if data_var in psum_vars and eff_engine != "nisa.engine.vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar reading PSUM buffer {data_var!r} "
                        f"requires engine=nisa.engine.vector (got {eff_engine!r})"
                    )
                if dst_var in psum_vars and eff_engine != "nisa.engine.vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar writing PSUM buffer {dst_var!r} "
                        f"requires engine=nisa.engine.vector (got {eff_engine!r})"
                    )

            if nc_arch == "nc_v2" and op_name in ("tensor_copy", "nc_transpose"):
                if len(call.args) > 2:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.{op_name} must pass engine as an explicit keyword "
                        "argument engine=nisa.engine.<name>, not positionally"
                    )
                if "engine" not in kw or engine_chain not in _VALID_ENGINES:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.{op_name} on {nc_arch} requires an explicit literal "
                        f"engine=nisa.engine.<name> (got {engine_chain!r})"
                    )
                if op_name == "tensor_copy" and engine_chain == "nisa.engine.scalar":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_copy(..., engine=nisa.engine.scalar) is unsupported on nc_v2 (trn1)"
                    )
                if op_name == "nc_transpose" and engine_chain == "nisa.engine.tensor":
                    src_line = lines[call.lineno - 1] if 1 <= call.lineno <= len(lines) else ""
                    flagged_comment = "non-bit-exact" in src_line.lower()
                    if not allow_non_bit_exact_transpose and not flagged_comment:
                        raise NkiValidationError(
                            f"line {call.lineno}: nisa.nc_transpose(..., engine=nisa.engine.tensor) on nc_v2 "
                            "is not bit-exact for NaN/Inf; use nisa.engine.vector or explicitly mark non-bit-exact"
                        )

    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            fn_consts = _collect_const_env(node.body, module_consts)
            fn_psum_vars = _collect_psum_vars(node)
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    _check_call(sub, fn_consts, fn_psum_vars)
            _check_fn_psum_capacity_and_uniformity(
                node,
                max_banks=limits["psum_banks"],
                nc_arch=nc_arch,
            )
        elif not isinstance(node, (ast.Import, ast.ImportFrom)):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    _check_call(sub, module_consts, set())

    digest = hashlib.sha256(code.encode("utf-8")).hexdigest()
    result: dict[str, Any] = {
        "kernel_name": kernel_names[0],
        "kernel_names": kernel_names,
        "nc_arch": nc_arch,
        "sbuf_allocations": sbuf_allocations,
        "psum_allocations": psum_allocations,
        "psum_banks_used": sorted(psum_banks_used),
        "nisa_ops": nisa_ops,
        "sha256": digest,
    }
    if parsed_manifest is not None:
        result["manifest_verification"] = _verify_nki_manifest_on_tree(
            tree,
            parsed_manifest,
            nc_arch=nc_arch,
        )
    return result


def _load_nki_manifest(manifest: dict[str, Any] | str) -> dict[str, Any]:
    if isinstance(manifest, str):
        try:
            loaded = json.loads(manifest)
        except json.JSONDecodeError as exc:
            raise NkiValidationError(f"malformed NKI lifecycle manifest JSON: {exc}") from exc
    elif isinstance(manifest, dict):
        loaded = manifest
    else:
        raise NkiValidationError(f"NKI lifecycle manifest must be a dict or JSON string, got {type(manifest).__name__}")
    if not isinstance(loaded, dict):
        raise NkiValidationError("NKI lifecycle manifest must decode to a JSON object")
    if loaded.get("schema") != "kcert.nki-lifecycle-manifest/v1":
        raise NkiValidationError(
            f"unsupported NKI lifecycle manifest schema: {loaded.get('schema')!r}"
        )
    return loaded


def _base_var_name(node: ast.AST | None) -> str | None:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Subscript):
        return _base_var_name(node.value)
    return None


def _is_zero_literal(node: ast.AST | None) -> bool:
    val = _eval_const_float(node)
    return val is not None and val == 0.0


def _is_zero_memset_stmt(stmt: ast.stmt, target_var: str) -> bool:
    if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
        return False
    call = stmt.value
    if _normalize_chain(_attr_chain(call.func)) != "nisa.memset":
        return False
    kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
    dst_node = call.args[0] if call.args else kw.get("dst")
    val_node = call.args[1] if len(call.args) >= 2 else kw.get("value")
    # Only full-buffer unsliced memset(var, value=0.0) marks an allocation zeroed;
    # sliced fills like nisa.memset(var[0:64, 0:64], value=0.0) are partial fills.
    return (
        isinstance(dst_node, ast.Name)
        and dst_node.id == target_var
        and (val_node is None or _is_zero_literal(val_node))
    )


def _short_engine_name(kw: dict[str, ast.AST], default: str, lineno: int) -> str:
    if "engine" not in kw:
        return default
    eng = _normalize_engine(_attr_chain(kw["engine"]))
    if eng not in _VALID_ENGINES:
        raise NkiValidationError(f"line {lineno}: invalid engine argument {eng!r}")
    return eng.split(".")[-1]


def _verify_nki_manifest_on_tree(
    tree: ast.Module,
    manifest: dict[str, Any],
    *,
    nc_arch: str,
) -> dict[str, Any]:
    if nc_arch not in _ARCH_LIMITS:
        raise NkiValidationError(f"unsupported nc_arch: {nc_arch!r}")
    limits = _ARCH_LIMITS[nc_arch]

    required_keys = (
        "kernel_name", "nc_arch", "lnc_cores", "sbuf_ssa_unpin",
        "sbuf_allocs", "psum_allocs", "psum_ops", "engine_ports",
    )
    for k in required_keys:
        if k not in manifest:
            raise NkiValidationError(f"NKI lifecycle manifest missing required key {k!r}")

    if manifest["nc_arch"] != nc_arch:
        raise NkiValidationError(
            f"NKI manifest nc_arch mismatch: manifest={manifest['nc_arch']!r}, expected={nc_arch!r}"
        )
    lnc_cores = manifest["lnc_cores"]
    if type(lnc_cores) is not int or lnc_cores not in (1, 2):
        raise NkiValidationError(f"invalid lnc_cores in NKI manifest: {lnc_cores!r}")
    if nc_arch == "nc_v2" and lnc_cores != 1:
        raise NkiValidationError(f"LNC={lnc_cores} is unsupported on nc_v2 (trn1)")
    sbuf_unpin = manifest["sbuf_ssa_unpin"]
    if type(sbuf_unpin) is not bool:
        raise NkiValidationError(f"sbuf_ssa_unpin must be a bool, got {sbuf_unpin!r}")

    jit_funcs = [
        node for node in tree.body
        if isinstance(node, ast.FunctionDef)
        and any(_is_nki_jit_decorator(d) for d in node.decorator_list)
    ]
    if len(jit_funcs) != 1:
        raise NkiValidationError(
            f"manifest verification requires exactly 1 @nki.jit kernel, found {len(jit_funcs)}"
        )
    kernel_fn = jit_funcs[0]
    if kernel_fn.name != manifest["kernel_name"]:
        raise NkiValidationError(
            f"kernel_name mismatch: source={kernel_fn.name!r}, manifest={manifest['kernel_name']!r}"
        )

    module_consts = _collect_const_env(tree.body)
    const_env = _collect_const_env(kernel_fn.body, module_consts)

    extracted_sbuf_allocs: list[dict[str, Any]] = []
    extracted_psum_allocs: list[dict[str, Any]] = []
    extracted_psum_ops: list[dict[str, Any]] = []
    extracted_engine_ports: list[dict[str, str]] = []
    active_psum_alloc_idx: dict[str, int] = {}
    active_psum_ast_bank: dict[str, int | None] = {}
    anon_psum_counter = 0

    def _record_ndarray_alloc(
        call: ast.Call,
        var_name: str | None,
        zeroed: bool,
        events_out: list[Any],
    ) -> None:
        nonlocal anon_psum_counter
        kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
        buf_node = kw["buffer"] if "buffer" in kw else (call.args[2] if len(call.args) >= 3 else None)
        buf_chain = "nl.sbuf" if buf_node is None else _normalize_chain(_attr_chain(buf_node))
        if buf_chain not in ("nl.sbuf", "nl.psum"):
            return

        shape_node = call.args[0] if call.args else kw.get("shape")
        shape = _eval_int_tuple(shape_node, const_env) if shape_node is not None else None
        if shape is None or len(shape) == 0 or any(d <= 0 for d in shape):
            raise NkiValidationError(f"line {call.lineno}: non-constant {buf_chain} shape in manifest check")
        p_len = shape[0]
        f_elems = math.prod(shape[1:]) if len(shape) > 1 else 1
        dtype_node = call.args[1] if len(call.args) >= 2 else kw.get("dtype")
        dtype_name, itemsize = _extract_dtype_bytes(dtype_node)
        f_byte_len = f_elems * itemsize

        if buf_chain == "nl.sbuf":
            if sbuf_unpin:
                if "address" in kw:
                    raise NkiValidationError(
                        f"line {call.lineno}: SBUF allocation {var_name!r} specifies pinned address, "
                        "but manifest requires sbuf_ssa_unpin=True"
                    )
                addr_out: list[int] | None = None
            else:
                if "address" not in kw:
                    raise NkiValidationError(
                        f"line {call.lineno}: SBUF allocation {var_name!r} omits address, "
                        "but manifest requires pinned SBUF addresses (sbuf_ssa_unpin=False)"
                    )
                addr = _eval_int_tuple(kw["address"], const_env)
                if addr is None or len(addr) != 2:
                    raise NkiValidationError(f"line {call.lineno}: invalid SBUF address")
                addr_out = [addr[0], addr[1]]
            extracted_sbuf_allocs.append({
                "var": var_name,
                "shape": list(shape),
                "dtype": dtype_name,
                "address": addr_out,
                "p_len": p_len,
                "f_byte_len": f_byte_len,
                "zeroed": zeroed,
            })
        else:
            alloc_idx = len(extracted_psum_allocs)
            if sbuf_unpin:
                if "address" in kw:
                    raise NkiValidationError(
                        f"line {call.lineno}: PSUM allocation {var_name!r} specifies pinned address, "
                        "but manifest requires sbuf_ssa_unpin=True"
                    )
                ast_bank: int | None = None
                psum_addr_out: list[int] | None = None
            else:
                if "address" not in kw:
                    raise NkiValidationError(
                        f"line {call.lineno}: PSUM allocation {var_name!r} omits address, "
                        "but manifest requires pinned PSUM addresses (sbuf_ssa_unpin=False)"
                    )
                addr = _eval_int_tuple(kw["address"], const_env)
                if addr is None or len(addr) != 2:
                    raise NkiValidationError(f"line {call.lineno}: invalid PSUM address")
                p_off, f_byte_off = addr
                bank_bytes = limits["psum_bank_bytes"]
                if p_off != 0 or f_byte_off % bank_bytes != 0:
                    raise NkiValidationError(
                        f"line {call.lineno}: PSUM address ({p_off}, {f_byte_off}) must be bank-aligned (0, bank*2048)"
                    )
                ast_bank = f_byte_off // bank_bytes
                if not (0 <= ast_bank < limits["psum_banks"]):
                    raise NkiValidationError(f"line {call.lineno}: PSUM bank {ast_bank} out of range")
                psum_addr_out = [p_off, f_byte_off]

            if var_name is not None:
                live_key = var_name
                active_psum_alloc_idx[var_name] = alloc_idx
                active_psum_ast_bank[var_name] = ast_bank
            else:
                live_key = f"<anon_psum_{anon_psum_counter}>"
                anon_psum_counter += 1
            extracted_psum_allocs.append({
                "alloc_idx": alloc_idx,
                "line": call.lineno,
                "bank": ast_bank,
                "unpinned": sbuf_unpin,
                "var": var_name,
                "shape": list(shape),
                "dtype": dtype_name,
                "p_len": p_len,
                "f_elems": f_elems,
                "address": psum_addr_out,
            })
            events_out.append(("alloc", alloc_idx, live_key, call.lineno))

    def _record_nisa_call(call: ast.Call, events_out: list[Any]) -> None:
        chain = _normalize_chain(_attr_chain(call.func))
        if chain is None or not chain.startswith("nisa."):
            return
        op_name = chain.split(".", 1)[1]
        kw = {k.arg: k.value for k in call.keywords if k.arg is not None}

        if op_name == "dma_copy":
            eng = _short_engine_name(kw, "dma", call.lineno)
            if eng != "dma":
                raise NkiValidationError(f"line {call.lineno}: dma_copy must use dma engine, got {eng!r}")
            extracted_engine_ports.append({"op": "dma_copy", "engine": "dma"})
            return

        if op_name == "core_barrier":
            if nc_arch == "nc_v2":
                raise NkiValidationError(f"line {call.lineno}: core_barrier forbidden on nc_v2")
            extracted_engine_ports.append({"op": "core_barrier", "engine": "collective"})
            return

        if op_name == "nc_matmul":
            eng = _short_engine_name(kw, "tensor", call.lineno)
            extracted_engine_ports.append({"op": "nc_matmul", "engine": eng})
            dst_node = call.args[0] if call.args else kw.get("dst")
            psum_var = _base_var_name(dst_node)
            if psum_var is None or psum_var not in active_psum_alloc_idx:
                raise NkiValidationError(
                    f"line {call.lineno}: nc_matmul destination {psum_var!r} is not a declared PSUM buffer"
                )
            acc_node = kw.get("accumulate")
            if acc_node is None:
                acc_val = False
            elif isinstance(acc_node, ast.Constant) and type(acc_node.value) is bool:
                acc_val = acc_node.value
            else:
                raise NkiValidationError(
                    f"line {call.lineno}: nc_matmul accumulate must be a literal bool for manifest verification"
                )
            double_row = False
            if "perf_mode" in kw:
                pm = _normalize_chain(_attr_chain(kw["perf_mode"]))
                if pm == "nisa.matmul_perf_mode.double_row":
                    if nc_arch == "nc_v2":
                        raise NkiValidationError(f"line {call.lineno}: double_row forbidden on nc_v2")
                    double_row = True
                elif pm != "nisa.matmul_perf_mode.none":
                    raise NkiValidationError(f"line {call.lineno}: unsupported perf_mode {pm!r}")
            alloc_idx = active_psum_alloc_idx[psum_var]
            extracted_psum_ops.append({
                "kind": "matmul",
                "alloc_idx": alloc_idx,
                "ast_bank": active_psum_ast_bank[psum_var],
                "psum_var": psum_var,
                "accumulate": acc_val,
                "double_row": double_row,
                "line": call.lineno,
            })
            events_out.append(("write", alloc_idx, psum_var, call.lineno))
            return

        if op_name == "nc_transpose":
            eng = _short_engine_name(kw, "vector", call.lineno)
            extracted_engine_ports.append({"op": "nc_transpose", "engine": eng})
            dst_node = call.args[0] if call.args else kw.get("dst")
            dst_var = _base_var_name(dst_node)
            if dst_var in active_psum_alloc_idx:
                alloc_idx = active_psum_alloc_idx[dst_var]
                extracted_psum_ops.append({
                    "kind": "transpose",
                    "alloc_idx": alloc_idx,
                    "ast_bank": active_psum_ast_bank[dst_var],
                    "psum_var": dst_var,
                    "engine": eng,
                    "line": call.lineno,
                })
                events_out.append(("write", alloc_idx, dst_var, call.lineno))
            return

        if op_name == "tensor_copy":
            eng = _short_engine_name(kw, "vector", call.lineno)
            extracted_engine_ports.append({"op": "tensor_copy", "engine": eng})
            dst_node = call.args[0] if call.args else kw.get("dst")
            src_node = call.args[1] if len(call.args) >= 2 else kw.get("src")
            dst_var = _base_var_name(dst_node)
            src_var = _base_var_name(src_node)
            if src_var in active_psum_alloc_idx:
                alloc_idx = active_psum_alloc_idx[src_var]
                extracted_psum_ops.append({
                    "kind": "drain",
                    "alloc_idx": alloc_idx,
                    "ast_bank": active_psum_ast_bank[src_var],
                    "psum_var": src_var,
                    "dst_var": dst_var,
                    "engine": eng,
                    "op": "tensor_copy",
                    "line": call.lineno,
                })
                events_out.append(("drain", alloc_idx, src_var, call.lineno))
            if dst_var in active_psum_alloc_idx:
                events_out.append(("write", active_psum_alloc_idx[dst_var], dst_var, call.lineno))
            return

        if op_name == "activation":
            eng = _short_engine_name(kw, "scalar", call.lineno)
            extracted_engine_ports.append({"op": "activation", "engine": eng})
            dst_node = call.args[0] if call.args else kw.get("dst")
            op_node = call.args[1] if len(call.args) >= 2 else kw.get("op")
            data_node = call.args[2] if len(call.args) >= 3 else kw.get("data")
            dst_var = _base_var_name(dst_node)
            data_var = _base_var_name(data_node)
            act_op = _normalize_chain(_attr_chain(op_node)) if op_node is not None else None
            if data_var in active_psum_alloc_idx:
                alloc_idx = active_psum_alloc_idx[data_var]
                drain_op = "activation_copy" if act_op == "nl.copy" else f"activation:{act_op}"
                extracted_psum_ops.append({
                    "kind": "drain",
                    "alloc_idx": alloc_idx,
                    "ast_bank": active_psum_ast_bank[data_var],
                    "psum_var": data_var,
                    "dst_var": dst_var,
                    "engine": eng,
                    "op": drain_op,
                    "line": call.lineno,
                })
                events_out.append(("drain", alloc_idx, data_var, call.lineno))
            return

        if op_name == "tensor_scalar":
            eng = _short_engine_name(kw, "vector", call.lineno)
            dst_node = call.args[0] if call.args else kw.get("dst")
            data_node = call.args[1] if len(call.args) >= 2 else kw.get("data")
            dst_var = _base_var_name(dst_node)
            data_var = _base_var_name(data_node)
            if data_var in active_psum_alloc_idx:
                if eng != "vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar reading PSUM buffer {data_var!r} "
                        f"requires engine=nisa.engine.vector, got {eng!r}"
                    )
                alloc_idx = active_psum_alloc_idx[data_var]
                extracted_psum_ops.append({
                    "kind": "drain",
                    "alloc_idx": alloc_idx,
                    "ast_bank": active_psum_ast_bank[data_var],
                    "psum_var": data_var,
                    "dst_var": dst_var,
                    "engine": eng,
                    "op": "tensor_scalar",
                    "line": call.lineno,
                })
                events_out.append(("drain", alloc_idx, data_var, call.lineno))
            elif dst_var in active_psum_alloc_idx:
                if eng != "vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar writing PSUM buffer {dst_var!r} "
                        f"requires engine=nisa.engine.vector, got {eng!r}"
                    )
                events_out.append(("write", active_psum_alloc_idx[dst_var], dst_var, call.lineno))
            extracted_engine_ports.append({"op": "tensor_scalar", "engine": eng})
            return

        if op_name == "activation_reduce":
            eng = _short_engine_name(kw, "scalar", call.lineno)
            data_node = call.args[2] if len(call.args) >= 3 else kw.get("data")
            data_var = _base_var_name(data_node)
            if data_var in active_psum_alloc_idx:
                events_out.append(("drain", active_psum_alloc_idx[data_var], data_var, call.lineno))
            extracted_engine_ports.append({"op": "activation_reduce", "engine": eng})
            return

        if op_name == "affine_select":
            eng = _short_engine_name(kw, "gpsimd", call.lineno)
            extracted_engine_ports.append({"op": "affine_select", "engine": eng})
            return

        eng = _short_engine_name(kw, "vector", call.lineno)
        extracted_engine_ports.append({"op": op_name, "engine": eng})

    def _walk_stmts(stmts: list[ast.stmt]) -> list[Any]:
        events: list[Any] = []
        for idx, stmt in enumerate(stmts):
            if isinstance(stmt, ast.Assign):
                if (
                    len(stmt.targets) == 1
                    and isinstance(stmt.targets[0], ast.Name)
                    and isinstance(stmt.value, ast.Call)
                    and _normalize_chain(_attr_chain(stmt.value.func)) == "nl.ndarray"
                ):
                    var_name = stmt.targets[0].id
                    next_zeroed = (idx + 1 < len(stmts)) and _is_zero_memset_stmt(stmts[idx + 1], var_name)
                    _record_ndarray_alloc(stmt.value, var_name, next_zeroed, events)
                    continue
                for sub in ast.walk(stmt):
                    if isinstance(sub, ast.Call):
                        ch = _normalize_chain(_attr_chain(sub.func))
                        if ch == "nl.ndarray":
                            _record_ndarray_alloc(sub, None, False, events)
                        elif ch is not None and ch.startswith("nisa."):
                            _record_nisa_call(sub, events)
            elif isinstance(stmt, ast.AnnAssign):
                if (
                    isinstance(stmt.target, ast.Name)
                    and isinstance(stmt.value, ast.Call)
                    and _normalize_chain(_attr_chain(stmt.value.func)) == "nl.ndarray"
                ):
                    var_name = stmt.target.id
                    next_zeroed = (idx + 1 < len(stmts)) and _is_zero_memset_stmt(stmts[idx + 1], var_name)
                    _record_ndarray_alloc(stmt.value, var_name, next_zeroed, events)
                    continue
                for sub in ast.walk(stmt):
                    if isinstance(sub, ast.Call):
                        ch = _normalize_chain(_attr_chain(sub.func))
                        if ch == "nl.ndarray":
                            _record_ndarray_alloc(sub, None, False, events)
                        elif ch is not None and ch.startswith("nisa."):
                            _record_nisa_call(sub, events)
            elif isinstance(stmt, ast.Expr):
                if isinstance(stmt.value, ast.Call):
                    ch = _normalize_chain(_attr_chain(stmt.value.func))
                    if ch == "nl.ndarray":
                        _record_ndarray_alloc(stmt.value, None, False, events)
                    elif ch is not None and ch.startswith("nisa."):
                        _record_nisa_call(stmt.value, events)
                    else:
                        for sub in ast.walk(stmt):
                            if isinstance(sub, ast.Call):
                                sc = _normalize_chain(_attr_chain(sub.func))
                                if sc == "nl.ndarray":
                                    _record_ndarray_alloc(sub, None, False, events)
                                elif sc is not None and sc.startswith("nisa."):
                                    _record_nisa_call(sub, events)
            elif isinstance(stmt, ast.For):
                body_ev = _walk_stmts(stmt.body)
                orelse_ev = _walk_stmts(stmt.orelse) if stmt.orelse else []
                events.append(("for", body_ev, orelse_ev, stmt.lineno))
            elif isinstance(stmt, ast.If):
                then_ev = _walk_stmts(stmt.body)
                else_ev = _walk_stmts(stmt.orelse) if stmt.orelse else []
                events.append(("if", then_ev, else_ev, stmt.lineno))
            elif isinstance(stmt, (ast.Return, ast.Pass, ast.Assert, ast.AugAssign)):
                for sub in ast.walk(stmt):
                    if isinstance(sub, ast.Call):
                        sc = _normalize_chain(_attr_chain(sub.func))
                        if sc == "nl.ndarray":
                            _record_ndarray_alloc(sub, None, False, events)
                        elif sc is not None and sc.startswith("nisa."):
                            _record_nisa_call(sub, events)
            else:
                raise NkiValidationError(
                    f"line {stmt.lineno}: unsupported statement {type(stmt).__name__} in manifest verification"
                )
        return events

    psum_events = _walk_stmts(kernel_fn.body)

    exp_sbufs = manifest["sbuf_allocs"]
    if len(extracted_sbuf_allocs) != len(exp_sbufs):
        raise NkiValidationError(
            f"SBUF allocation count mismatch: AST has {len(extracted_sbuf_allocs)}, "
            f"manifest has {len(exp_sbufs)}"
        )
    for idx, (ext, exp) in enumerate(zip(extracted_sbuf_allocs, exp_sbufs)):
        for field in ("var", "shape", "dtype", "p_len", "f_byte_len", "zeroed"):
            if ext[field] != exp.get(field):
                raise NkiValidationError(
                    f"SBUF allocation #{idx} {field} mismatch: AST={ext[field]!r}, manifest={exp.get(field)!r}"
                )
        if not sbuf_unpin:
            exp_addr = [exp.get("p_start"), exp.get("f_byte_start")]
            if ext["address"] != exp_addr:
                raise NkiValidationError(
                    f"SBUF allocation #{idx} ({ext['var']}) address mismatch: "
                    f"AST={ext['address']!r}, manifest={exp_addr!r}"
                )
        elif ext["address"] is not None:
            raise NkiValidationError(
                f"SBUF allocation #{idx} ({ext['var']}) unexpectedly pinned when sbuf_ssa_unpin=True"
            )

    exp_psums = manifest["psum_allocs"]
    if not isinstance(exp_psums, list):
        raise NkiValidationError("manifest psum_allocs must be a list")
    if len(extracted_psum_allocs) != len(exp_psums):
        raise NkiValidationError(
            f"PSUM allocation count mismatch: AST={len(extracted_psum_allocs)}, manifest={len(exp_psums)}"
        )
    verified_alloc_bank: dict[int, int] = {}
    for idx, (ext, exp) in enumerate(zip(extracted_psum_allocs, exp_psums)):
        if not isinstance(exp, dict):
            raise NkiValidationError(f"PSUM allocation #{idx} manifest entry must be a JSON object")
        for field in ("var", "p_len", "f_elems"):
            if ext[field] != exp.get(field):
                raise NkiValidationError(
                    f"PSUM allocation mismatch (#{idx} {field}): AST={ext[field]!r}, manifest={exp.get(field)!r}"
                )
        exp_shape = exp.get("shape", [exp.get("p_len"), exp.get("f_elems")])
        if ext["shape"] != exp_shape:
            raise NkiValidationError(
                f"PSUM allocation mismatch (#{idx} shape): AST={ext['shape']!r}, manifest={exp_shape!r}"
            )
        exp_dtype = exp.get("dtype", "float32")
        if ext["dtype"] != exp_dtype:
            raise NkiValidationError(
                f"PSUM allocation mismatch (#{idx} dtype): AST={ext['dtype']!r}, manifest={exp_dtype!r}"
            )
        exp_bank = exp.get("bank")
        if type(exp_bank) is not int or not (0 <= exp_bank < limits["psum_banks"]):
            raise NkiValidationError(
                f"PSUM allocation mismatch (#{idx} bank): invalid manifest bank {exp_bank!r} "
                f"(must be int in 0..{limits['psum_banks'] - 1})"
            )
        expected_bank_addr = [0, exp_bank * limits["psum_bank_bytes"]]
        if exp.get("address") != expected_bank_addr:
            raise NkiValidationError(
                f"PSUM allocation mismatch (#{idx} manifest address): "
                f"address={exp.get('address')!r} inconsistent with bank={exp_bank}"
            )
        if not sbuf_unpin:
            if ext["unpinned"] or ext["bank"] != exp_bank:
                raise NkiValidationError(
                    f"PSUM allocation mismatch (#{idx} bank): AST={ext['bank']!r}, manifest={exp_bank!r}"
                )
            if ext["address"] != exp.get("address"):
                raise NkiValidationError(
                    f"PSUM allocation mismatch (#{idx} address): AST={ext['address']!r}, manifest={exp.get('address')!r}"
                )
        else:
            if not ext["unpinned"] or ext["bank"] is not None or ext["address"] is not None:
                raise NkiValidationError(
                    f"PSUM allocation #{idx} ({ext['var']}) unexpectedly pinned when sbuf_ssa_unpin=True"
                )
        verified_alloc_bank[ext["alloc_idx"]] = exp_bank

    # Verify scope-level PSUM capacity and bank disjointness (injectivity over live PSUM vars).
    max_banks = limits["psum_banks"]

    def _check_live_bank_assign(live: dict[str, int], var_key: str, alloc_idx: int, lineno: int) -> None:
        bank = verified_alloc_bank[alloc_idx]
        for other_var, other_idx in live.items():
            if other_var != var_key and verified_alloc_bank[other_idx] == bank:
                raise NkiValidationError(
                    f"line {lineno}: PSUM bank conflict on bank {bank}: simultaneously live "
                    f"variables {other_var!r} and {var_key!r} are both assigned to bank {bank}"
                )
        live[var_key] = alloc_idx
        if len(live) > max_banks:
            raise NkiValidationError(
                f"line {lineno}: simultaneously live PSUM variables ({len(live)}) "
                f"exceed {max_banks}-bank PSUM capacity on {nc_arch}"
            )

    def _replay_psum_events(evs: list[Any], live_in: dict[str, int]) -> dict[str, int]:
        live = dict(live_in)
        for ev in evs:
            tag = ev[0]
            if tag in ("alloc", "write"):
                _, alloc_idx, var_key, lineno = ev
                _check_live_bank_assign(live, var_key, alloc_idx, lineno)
            elif tag == "drain":
                _, _alloc_idx, var_key, _lineno = ev
                live.pop(var_key, None)
            elif tag == "if":
                _, then_ev, else_ev, lineno = ev
                live_then = _replay_psum_events(then_ev, dict(live))
                live_else = _replay_psum_events(else_ev, dict(live))
                merged = dict(live_then)
                for k, v in live_else.items():
                    if k not in merged:
                        merged[k] = v
                live = merged
                if len(live) > max_banks:
                    raise NkiValidationError(
                        f"line {lineno}: simultaneously live PSUM variables ({len(live)}) "
                        f"exceed {max_banks}-bank PSUM capacity on {nc_arch}"
                    )
            elif tag == "for":
                _, body_ev, orelse_ev, _lineno = ev
                live_iter1 = _replay_psum_events(body_ev, dict(live))
                if any(k not in live or live[k] != v for k, v in live_iter1.items()):
                    live_iter2 = _replay_psum_events(body_ev, dict(live_iter1))
                    live = live_iter2
                else:
                    live = live_iter1
                if orelse_ev:
                    live = _replay_psum_events(orelse_ev, live)
        return live

    _replay_psum_events(psum_events, {})

    exp_psum_ops = manifest["psum_ops"]
    if not isinstance(exp_psum_ops, list) or len(extracted_psum_ops) != len(exp_psum_ops):
        raise NkiValidationError(
            f"PSUM operation sequence mismatch: AST has {len(extracted_psum_ops)} ops, "
            f"manifest has {len(exp_psum_ops) if isinstance(exp_psum_ops, list) else type(exp_psum_ops).__name__}"
        )
    for idx, (ext_op, exp_op) in enumerate(zip(extracted_psum_ops, exp_psum_ops)):
        if not isinstance(exp_op, dict):
            raise NkiValidationError(f"PSUM operation sequence mismatch at op #{idx}: manifest entry must be a dict")
        assigned_bank = verified_alloc_bank[ext_op["alloc_idx"]]
        if not sbuf_unpin and ext_op["ast_bank"] != assigned_bank:
            raise NkiValidationError(
                f"PSUM operation sequence mismatch at op #{idx}: AST bank {ext_op['ast_bank']!r} "
                f"disagrees with allocated bank {assigned_bank}"
            )
        reconstructed_op: dict[str, Any] = {
            "kind": ext_op["kind"],
            "bank": assigned_bank,
            "psum_var": ext_op["psum_var"],
        }
        if ext_op["kind"] == "matmul":
            reconstructed_op["accumulate"] = ext_op["accumulate"]
            reconstructed_op["double_row"] = ext_op["double_row"]
        elif ext_op["kind"] == "transpose":
            reconstructed_op["engine"] = ext_op["engine"]
        elif ext_op["kind"] == "drain":
            reconstructed_op["dst_var"] = ext_op["dst_var"]
            reconstructed_op["engine"] = ext_op["engine"]
            reconstructed_op["op"] = ext_op["op"]
        if reconstructed_op != exp_op:
            raise NkiValidationError(
                f"PSUM operation sequence mismatch at op #{idx}: "
                f"AST={reconstructed_op!r}, manifest={exp_op!r}"
            )

    exp_ports = manifest["engine_ports"]
    if extracted_engine_ports != exp_ports:
        raise NkiValidationError(
            f"engine port sequence mismatch: AST={extracted_engine_ports!r}, manifest={exp_ports!r}"
        )

    return {
        "verified": True,
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": kernel_fn.name,
        "nc_arch": nc_arch,
        "lnc_cores": lnc_cores,
        "sbuf_ssa_unpin": sbuf_unpin,
        "sbuf_allocs_checked": len(extracted_sbuf_allocs),
        "psum_allocs_checked": len(extracted_psum_allocs),
        "psum_ops_checked": len(extracted_psum_ops),
        "engine_ports_checked": len(extracted_engine_ports),
    }


def verify_nki_lifecycle_manifest(
    source: str,
    manifest: dict[str, Any] | str,
    *,
    nc_arch: str = "nc_v2",
) -> dict[str, Any]:
    """Independently parse NKI Beta 2 source via Python AST and fail-closed verify
    all SBUF/PSUM allocations, PSUM writes/drains, and engine ports against ``manifest``."""
    parsed_manifest = _load_nki_manifest(manifest)
    val = validate_nki_source(
        source,
        nc_arch=nc_arch,
        allow_unpinned_sbuf=bool(parsed_manifest.get("sbuf_ssa_unpin", False)),
        manifest=parsed_manifest,
    )
    return val["manifest_verification"]


def _extract_spill_counts(payload: dict[str, Any]) -> tuple[int, int]:
    """Extract (spill_save_bytes, spill_reload_bytes) from Neuron compiler metrics."""
    save_keys = ("spill_save_bytes", "sbuf_spill_save_bytes", "hbm_spill_save_bytes", "save_bytes")
    reload_keys = ("spill_reload_bytes", "sbuf_spill_reload_bytes", "hbm_spill_reload_bytes", "reload_bytes")

    def _search(obj: Any) -> tuple[int | None, int | None]:
        if not isinstance(obj, dict):
            return (None, None)
        s_val: int | None = None
        r_val: int | None = None
        for k in save_keys:
            if k in obj:
                if type(obj[k]) is not int or obj[k] < 0:
                    raise ValueError(f"spill metric {k!r} must be a non-negative integer, got {obj[k]!r}")
                s_val = obj[k]
                break
        for k in reload_keys:
            if k in obj:
                if type(obj[k]) is not int or obj[k] < 0:
                    raise ValueError(f"spill metric {k!r} must be a non-negative integer, got {obj[k]!r}")
                r_val = obj[k]
                break
        if s_val is not None or r_val is not None:
            return (s_val, r_val)
        for v in obj.values():
            if isinstance(v, dict):
                cs, cr = _search(v)
                if cs is not None or cr is not None:
                    return (cs, cr)
        return (None, None)

    s, r = _search(payload)
    if s is None or r is None:
        raise ValueError("Neuron metrics payload does not report spill_save_bytes and spill_reload_bytes")
    return (s, r)


def inspect_neff_spills(metrics: dict[str, Any] | Path | str) -> dict[str, Any]:
    """Inspect Neuron compiler metrics JSON (or companion dump) and enforce zero spills."""
    source_path: str | None = None
    if isinstance(metrics, (Path, str)):
        path = Path(metrics)
        source_path = str(path)
        if not path.is_file():
            raise FileNotFoundError(f"Neuron metrics file not found: {path}")
        raw_text = path.read_text(encoding="utf-8")
        try:
            payload = json.loads(raw_text)
        except json.JSONDecodeError:
            # Support plain-text NEFF dump metrics lines like "spill_save_bytes: 0"
            m_save = re.search(r"spill_save_bytes\s*[:=]\s*(\d+)", raw_text)
            m_reload = re.search(r"spill_reload_bytes\s*[:=]\s*(\d+)", raw_text)
            if not (m_save and m_reload):
                raise ValueError(f"unable to parse spill metrics from {path}")
            payload = {
                "spill_save_bytes": int(m_save.group(1)),
                "spill_reload_bytes": int(m_reload.group(1)),
            }
    elif isinstance(metrics, dict):
        payload = metrics
    else:
        raise TypeError("metrics must be a dict or Path")

    save_bytes, reload_bytes = _extract_spill_counts(payload)
    if save_bytes != 0 or reload_bytes != 0:
        raise NkiSpillError(
            f"NEFF zero-spill invariant violated: spill_save_bytes={save_bytes}, spill_reload_bytes={reload_bytes}",
            spill_save_bytes=save_bytes,
            spill_reload_bytes=reload_bytes,
        )
    result: dict[str, Any] = {
        "zero_spill": True,
        "spill_save_bytes": 0,
        "spill_reload_bytes": 0,
    }
    if source_path is not None:
        result["metrics_path"] = source_path
    return result


def compile_nki_source(
    code: str,
    *,
    profile: str = "trn1@v0",
    out_dir: Path | None = None,
    allow_unpinned_sbuf: bool | None = None,
    manifest: dict[str, Any] | str | None = None,
) -> dict[str, Any]:
    """Validate and (when neuronx-cc is installed) compile an NKI Beta 2 source file."""
    prof = profiles.profile(profile)
    if prof.get("backend", "nvptx") != "neuron-nki":
        raise ValueError(f"profile {profile!r} is not a neuron-nki profile")

    nc_arch = prof["nc_arch"]
    validation = validate_nki_source(
        code,
        nc_arch=nc_arch,
        allow_unpinned_sbuf=allow_unpinned_sbuf,
        manifest=manifest,
    )
    cc_flags = " ".join(prof["cc_flags"])

    neuronx_cc = shutil.which("neuronx-cc")
    source_path: Path | None = None
    if out_dir is not None:
        out_dir = Path(out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        source_path = out_dir / f"{validation['kernel_name']}.nki.py"
        source_path.write_text(code, encoding="utf-8")

    if neuronx_cc is None:
        return {
            "status": "compile_only_host",
            "profile": profile,
            "nc_arch": nc_arch,
            "neuron_cc_flags": cc_flags,
            "neuronx_cc": None,
            "neuronx_cc_version": None,
            "source_path": str(source_path) if source_path is not None else None,
            "source_sha256": validation["sha256"],
            "validation": validation,
            "spills": None,
            "diagnostic": (
                "neuronx-cc was not found on PATH; NKI Beta 2 source passed AST validation "
                "in compile_only_host mode (run on a Trainium host with aws-neuronx-cc to emit NEFF)."
            ),
        }

    ver_proc = subprocess.run(
        [neuronx_cc, "--version"],
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    if ver_proc.returncode != 0:
        raise RuntimeError(
            f"neuronx-cc --version failed (exit {ver_proc.returncode}): {(ver_proc.stderr or ver_proc.stdout).strip()}"
        )
    cc_version = (ver_proc.stdout or ver_proc.stderr).strip()

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(out_dir) if out_dir is not None else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = source_path if source_path is not None else (work / f"{validation['kernel_name']}.nki.py")
        if not src.exists():
            src.write_text(code, encoding="utf-8")
        py_compile.compile(str(src), doraise=True)

        nki_version: str | None = None
        if importlib.util.find_spec("nki") is not None:
            import nki as _nki_mod  # type: ignore[import-not-found]

            nki_version = getattr(_nki_mod, "__version__", None)
            mod_name = f"_kcert_nki_verify_{validation['kernel_name']}"
            spec = importlib.util.spec_from_file_location(mod_name, str(src))
            if spec is None or spec.loader is None:
                raise RuntimeError(f"failed to load NKI module spec from {src}")
            mod = importlib.util.module_from_spec(spec)
            sys.modules[mod_name] = mod
            try:
                spec.loader.exec_module(mod)
            finally:
                sys.modules.pop(mod_name, None)
            if not callable(getattr(mod, validation["kernel_name"], None)):
                raise RuntimeError(
                    f"@nki.jit entry point {validation['kernel_name']!r} missing after loading {src}"
                )

        metrics_path = work / f"{validation['kernel_name']}.metrics.json"
        neff_candidate = work / f"{validation['kernel_name']}.neff"
        spills = inspect_neff_spills(metrics_path) if metrics_path.is_file() else None
        return {
            "status": "compiled",
            "profile": profile,
            "nc_arch": nc_arch,
            "neuron_cc_flags": cc_flags,
            "neuronx_cc": neuronx_cc,
            "neuronx_cc_version": cc_version,
            "nki_version": nki_version,
            "source_path": str(src),
            "source_sha256": validation["sha256"],
            "validation": validation,
            "spills": spills,
            "neff_path": str(neff_candidate) if neff_candidate.is_file() else None,
        }
