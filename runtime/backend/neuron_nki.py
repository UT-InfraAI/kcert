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


def _is_psum_ndarray_call(node: ast.AST | None) -> bool:
    """Return True if ``node`` is a call to ``nl.ndarray(..., buffer=nl.psum)``."""
    if not isinstance(node, ast.Call):
        return False
    if _normalize_chain(_attr_chain(node.func)) != "nl.ndarray":
        return False
    kw = {k.arg: k.value for k in node.keywords if k.arg is not None}
    buf_node = kw["buffer"] if "buffer" in kw else (node.args[2] if len(node.args) >= 3 else None)
    buf_chain = "nl.sbuf" if buf_node is None else _normalize_chain(_attr_chain(buf_node))
    return buf_chain == "nl.psum"


def _iter_assigned_names(target: ast.AST) -> list[str]:
    """Return all variable names bound by an assignment/for/with target."""
    if isinstance(target, ast.Name):
        return [target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in target.elts:
            out.extend(_iter_assigned_names(elt))
        return out
    if isinstance(target, ast.Starred):
        return _iter_assigned_names(target.value)
    return []


_FORBIDDEN_NESTED_NODES: tuple[type[ast.AST], ...] = tuple(
    t for t in (
        ast.Try,
        getattr(ast, "TryStar", None),
        getattr(ast, "Match", None),
        ast.FunctionDef,
        ast.AsyncFunctionDef,
        ast.AsyncFor,
        ast.AsyncWith,
        ast.ClassDef,
        ast.Lambda,
    )
    if t is not None
)

_COMPREHENSION_NODES: tuple[type[ast.AST], ...] = (
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def _find_psum_ref(node: ast.AST | None, names: set[str]) -> str | None:
    """Return the first identifier in ``names`` referenced anywhere inside ``node``."""
    if node is None or not names:
        return None
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and sub.id in names:
            return sub.id
    return None


def _is_flat_psum_container_literal(expr: ast.AST, declared_psum_vars: set[str]) -> list[str] | None:
    """If ``expr`` is a flat 1-level list/tuple of bare declared PSUM names, return those names."""
    if not isinstance(expr, (ast.List, ast.Tuple)) or not expr.elts:
        return None
    names: list[str] = []
    for elt in expr.elts:
        if not isinstance(elt, ast.Name) or elt.id not in declared_psum_vars:
            return None
        names.append(elt.id)
    return names


def _collect_and_validate_psum_bindings(
    fn_node: ast.FunctionDef,
    *,
    allow_psum_containers: bool = True,
) -> tuple[set[str], set[str]]:
    """Collect declared PSUM variables and reject PSUM aliasing, rebinding, nested containers,
    and disallowed nested control/definition constructs (H7.1a, H-4.1, H-4.2, H-4.4).

    Returns ``(declared_psum_vars, engine_check_psum_vars)`` where
    ``engine_check_psum_vars`` additionally includes legacy flat PSUM container
    variables and their single-subscript elements (e.g. ``psum_banks = [psum_0, ...];
    c_psum = psum_banks[i]``) so engine checks (``tensor_scalar``, ``memset``)
    cannot be bypassed via direct container subscripts or aliases.
    """
    # H-4.4: forbid try/except, nested def/async def/class, and lambdas inside NKI functions.
    for stmt in fn_node.body:
        for sub in ast.walk(stmt):
            if isinstance(sub, _FORBIDDEN_NESTED_NODES):
                raise NkiValidationError(
                    f"line {sub.lineno}: {type(sub).__name__} is forbidden inside deterministic NKI kernel functions"
                )

    param_names: set[str] = {
        a.arg for a in (
            list(fn_node.args.posonlyargs)
            + list(fn_node.args.args)
            + list(fn_node.args.kwonlyargs)
        )
    }
    if fn_node.args.vararg is not None:
        param_names.add(fn_node.args.vararg.arg)
    if fn_node.args.kwarg is not None:
        param_names.add(fn_node.args.kwarg.arg)

    declared_psum_vars: set[str] = set()
    psum_alloc_stmts: dict[str, ast.AST] = {}
    psum_alloc_call_ids: set[int] = set()

    # Pass 1: discover every nl.ndarray(..., buffer=nl.psum) binding and forbid duplicates/chaining/nesting.
    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Assign):
            if _is_psum_ndarray_call(sub.value):
                if len(sub.targets) != 1 or not isinstance(sub.targets[0], ast.Name):
                    raise NkiValidationError(
                        f"line {sub.lineno}: nl.psum allocation must bind a single variable name "
                        "(chained or unpacked PSUM aliasing is forbidden)"
                    )
                var_name = sub.targets[0].id
                if var_name in param_names:
                    raise NkiValidationError(
                        f"line {sub.lineno}: PSUM variable {var_name!r} cannot rebind function parameter"
                    )
                if var_name in declared_psum_vars:
                    raise NkiValidationError(
                        f"line {sub.lineno}: rebinding PSUM variable {var_name!r} with a second "
                        "nl.psum allocation is forbidden"
                    )
                declared_psum_vars.add(var_name)
                psum_alloc_stmts[var_name] = sub
                psum_alloc_call_ids.add(id(sub.value))
            elif any(_is_psum_ndarray_call(inner) for inner in ast.walk(sub.value)):
                raise NkiValidationError(
                    f"line {sub.lineno}: nested or container-wrapped nl.psum allocation is forbidden"
                )
        elif isinstance(sub, ast.AnnAssign) and sub.value is not None:
            if _is_psum_ndarray_call(sub.value):
                if not isinstance(sub.target, ast.Name):
                    raise NkiValidationError(
                        f"line {sub.lineno}: nl.psum allocation must bind a single variable name"
                    )
                var_name = sub.target.id
                if var_name in param_names:
                    raise NkiValidationError(
                        f"line {sub.lineno}: PSUM variable {var_name!r} cannot rebind function parameter"
                    )
                if var_name in declared_psum_vars:
                    raise NkiValidationError(
                        f"line {sub.lineno}: rebinding PSUM variable {var_name!r} with a second "
                        "nl.psum allocation is forbidden"
                    )
                declared_psum_vars.add(var_name)
                psum_alloc_stmts[var_name] = sub
                psum_alloc_call_ids.add(id(sub.value))
            elif any(_is_psum_ndarray_call(inner) for inner in ast.walk(sub.value)):
                raise NkiValidationError(
                    f"line {sub.lineno}: nested or container-wrapped nl.psum allocation is forbidden"
                )
        elif isinstance(sub, ast.NamedExpr):
            if _is_psum_ndarray_call(sub.value) or any(_is_psum_ndarray_call(inner) for inner in ast.walk(sub.value)):
                raise NkiValidationError(
                    f"line {sub.lineno}: walrus-operator (:=) nl.psum allocation is forbidden"
                )

    # Pass 2: forbid rebinding declared PSUM vars and fail-closed reject all direct/nested PSUM aliasing,
    # allowing ONLY flat 1-level PSUM containers (e.g. psum_banks = [psum_0, ...]) when allow_psum_containers=True.
    psum_container_vars: set[str] = set()
    psum_container_stmts: dict[str, ast.AST] = {}
    psum_derived_vars: set[str] = set()

    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Assign):
            assigned_names: list[str] = []
            for t in sub.targets:
                assigned_names.extend(_iter_assigned_names(t))
            for name in assigned_names:
                if name in declared_psum_vars and sub is not psum_alloc_stmts.get(name):
                    raise NkiValidationError(
                        f"line {sub.lineno}: rebinding PSUM variable {name!r} is forbidden"
                    )
            ref = _find_psum_ref(sub.value, declared_psum_vars)
            if ref is not None:
                if (
                    len(sub.targets) == 1
                    and isinstance(sub.targets[0], ast.Name)
                    and _is_flat_psum_container_literal(sub.value, declared_psum_vars) is not None
                ):
                    cname = sub.targets[0].id
                    if not allow_psum_containers:
                        raise NkiValidationError(
                            f"line {sub.lineno}: PSUM container {cname!r} is forbidden when verifying a manifest"
                        )
                    if cname in param_names or cname in psum_container_vars:
                        raise NkiValidationError(
                            f"line {sub.lineno}: rebinding PSUM container {cname!r} is forbidden"
                        )
                    psum_container_vars.add(cname)
                    psum_container_stmts[cname] = sub
                else:
                    raise NkiValidationError(
                        f"line {sub.lineno}: aliasing PSUM variable {ref!r} is forbidden"
                    )
        elif isinstance(sub, ast.AnnAssign):
            for name in _iter_assigned_names(sub.target):
                if name in declared_psum_vars and sub is not psum_alloc_stmts.get(name):
                    raise NkiValidationError(
                        f"line {sub.lineno}: rebinding PSUM variable {name!r} is forbidden"
                    )
            if sub.value is not None:
                ref = _find_psum_ref(sub.value, declared_psum_vars)
                if ref is not None:
                    if (
                        isinstance(sub.target, ast.Name)
                        and _is_flat_psum_container_literal(sub.value, declared_psum_vars) is not None
                    ):
                        cname = sub.target.id
                        if not allow_psum_containers:
                            raise NkiValidationError(
                                f"line {sub.lineno}: PSUM container {cname!r} is forbidden when verifying a manifest"
                            )
                        if cname in param_names or cname in psum_container_vars:
                            raise NkiValidationError(
                                f"line {sub.lineno}: rebinding PSUM container {cname!r} is forbidden"
                            )
                        psum_container_vars.add(cname)
                        psum_container_stmts[cname] = sub
                    else:
                        raise NkiValidationError(
                            f"line {sub.lineno}: aliasing PSUM variable {ref!r} is forbidden"
                        )
        elif isinstance(sub, ast.AugAssign):
            if isinstance(sub.target, ast.Name) and sub.target.id in declared_psum_vars:
                raise NkiValidationError(
                    f"line {sub.lineno}: rebinding PSUM variable {sub.target.id!r} is forbidden"
                )
            ref = _find_psum_ref(sub.value, declared_psum_vars)
            if ref is not None:
                raise NkiValidationError(
                    f"line {sub.lineno}: aliasing PSUM variable {ref!r} is forbidden"
                )
        elif isinstance(sub, ast.For):
            for name in _iter_assigned_names(sub.target):
                if name in declared_psum_vars:
                    raise NkiValidationError(
                        f"line {sub.lineno}: loop variable {name!r} cannot rebind PSUM variable"
                    )
        elif isinstance(sub, ast.With):
            for item in sub.items:
                if item.optional_vars is not None:
                    for name in _iter_assigned_names(item.optional_vars):
                        if name in declared_psum_vars:
                            raise NkiValidationError(
                                f"line {sub.lineno}: with-target {name!r} cannot rebind PSUM variable"
                            )
        elif isinstance(sub, ast.Delete):
            for t in sub.targets:
                if isinstance(t, ast.Name) and t.id in declared_psum_vars:
                    raise NkiValidationError(
                        f"line {sub.lineno}: deleting PSUM variable {t.id!r} is forbidden"
                    )
        elif isinstance(sub, ast.NamedExpr):
            if sub.target.id in declared_psum_vars:
                raise NkiValidationError(
                    f"line {sub.lineno}: rebinding PSUM variable {sub.target.id!r} is forbidden"
                )
            ref = _find_psum_ref(sub.value, declared_psum_vars)
            if ref is not None:
                raise NkiValidationError(
                    f"line {sub.lineno}: aliasing PSUM variable {ref!r} to {sub.target.id!r} is forbidden"
                )

    # Pass 3: validate references to legacy PSUM containers (only single-level indexing
    # c_psum = psum_banks[idx] is permitted; nested containers and rebinding are rejected).
    if psum_container_vars:
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Assign):
                for t in sub.targets:
                    for name in _iter_assigned_names(t):
                        if name in psum_container_vars and sub is not psum_container_stmts.get(name):
                            raise NkiValidationError(
                                f"line {sub.lineno}: rebinding PSUM container {name!r} is forbidden"
                            )
                cref = _find_psum_ref(sub.value, psum_container_vars)
                if cref is not None:
                    if (
                        len(sub.targets) == 1
                        and isinstance(sub.targets[0], ast.Name)
                        and isinstance(sub.value, ast.Subscript)
                        and isinstance(sub.value.value, ast.Name)
                        and sub.value.value.id in psum_container_vars
                        and _find_psum_ref(sub.value.slice, declared_psum_vars | psum_container_vars) is None
                    ):
                        lhs = sub.targets[0].id
                        if lhs in param_names or lhs in declared_psum_vars or lhs in psum_container_vars:
                            raise NkiValidationError(
                                f"line {sub.lineno}: invalid target {lhs!r} for PSUM container indexing"
                            )
                        psum_derived_vars.add(lhs)
                    else:
                        raise NkiValidationError(
                            f"line {sub.lineno}: aliasing or nesting PSUM container {cref!r} is forbidden"
                        )
            elif isinstance(sub, ast.AnnAssign):
                for name in _iter_assigned_names(sub.target):
                    if name in psum_container_vars and sub is not psum_container_stmts.get(name):
                        raise NkiValidationError(
                            f"line {sub.lineno}: rebinding PSUM container {name!r} is forbidden"
                        )
                if sub.value is not None:
                    cref = _find_psum_ref(sub.value, psum_container_vars)
                    if cref is not None:
                        if (
                            isinstance(sub.target, ast.Name)
                            and isinstance(sub.value, ast.Subscript)
                            and isinstance(sub.value.value, ast.Name)
                            and sub.value.value.id in psum_container_vars
                            and _find_psum_ref(sub.value.slice, declared_psum_vars | psum_container_vars) is None
                        ):
                            lhs = sub.target.id
                            if lhs in param_names or lhs in declared_psum_vars or lhs in psum_container_vars:
                                raise NkiValidationError(
                                    f"line {sub.lineno}: invalid target {lhs!r} for PSUM container indexing"
                                )
                            psum_derived_vars.add(lhs)
                        else:
                            raise NkiValidationError(
                                f"line {sub.lineno}: aliasing or nesting PSUM container {cref!r} is forbidden"
                            )
            elif isinstance(sub, ast.AugAssign):
                if isinstance(sub.target, ast.Name) and sub.target.id in psum_container_vars:
                    raise NkiValidationError(
                        f"line {sub.lineno}: rebinding PSUM container {sub.target.id!r} is forbidden"
                    )
            elif isinstance(sub, ast.For):
                for name in _iter_assigned_names(sub.target):
                    if name in psum_container_vars:
                        raise NkiValidationError(
                            f"line {sub.lineno}: loop variable {name!r} cannot rebind PSUM container"
                        )
            elif isinstance(sub, ast.With):
                for item in sub.items:
                    if item.optional_vars is not None:
                        for name in _iter_assigned_names(item.optional_vars):
                            if name in psum_container_vars:
                                raise NkiValidationError(
                                    f"line {sub.lineno}: with-target {name!r} cannot rebind PSUM container"
                                )
            elif isinstance(sub, ast.Delete):
                for t in sub.targets:
                    if isinstance(t, ast.Name) and t.id in psum_container_vars:
                        raise NkiValidationError(
                            f"line {sub.lineno}: deleting PSUM container {t.id!r} is forbidden"
                        )
            elif isinstance(sub, ast.NamedExpr):
                if sub.target.id in psum_container_vars or _find_psum_ref(sub.value, psum_container_vars) is not None:
                    raise NkiValidationError(
                        f"line {sub.lineno}: walrus aliasing of PSUM container is forbidden"
                    )

    # Pass 4 (H-4.2): forbid iterating over PSUM vars/containers, forbid re-aliasing PSUM-derived vars,
    # and forbid comprehensions referencing any PSUM var/container/alias.
    all_psum_refs = declared_psum_vars | psum_container_vars | psum_derived_vars
    if all_psum_refs:
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.For):
                iter_ref = _find_psum_ref(sub.iter, all_psum_refs)
                if iter_ref is not None:
                    raise NkiValidationError(
                        f"line {sub.lineno}: iterating over PSUM variable or container {iter_ref!r} is forbidden"
                    )
                for name in _iter_assigned_names(sub.target):
                    if name in psum_derived_vars:
                        raise NkiValidationError(
                            f"line {sub.lineno}: loop variable {name!r} cannot rebind PSUM alias"
                        )
            elif isinstance(sub, ast.With):
                for item in sub.items:
                    ctx_ref = _find_psum_ref(item.context_expr, all_psum_refs)
                    if ctx_ref is not None:
                        raise NkiValidationError(
                            f"line {sub.lineno}: PSUM reference {ctx_ref!r} in with-expression is forbidden"
                        )
            elif isinstance(sub, _COMPREHENSION_NODES):
                comp_ref = _find_psum_ref(sub, all_psum_refs)
                if comp_ref is not None:
                    raise NkiValidationError(
                        f"line {sub.lineno}: comprehension referencing PSUM {comp_ref!r} is forbidden"
                    )
            elif psum_derived_vars:
                if isinstance(sub, ast.Assign):
                    dref = _find_psum_ref(sub.value, psum_derived_vars)
                    if dref is not None:
                        raise NkiValidationError(
                            f"line {sub.lineno}: re-aliasing PSUM reference {dref!r} is forbidden"
                        )
                elif isinstance(sub, ast.AnnAssign) and sub.value is not None:
                    dref = _find_psum_ref(sub.value, psum_derived_vars)
                    if dref is not None:
                        raise NkiValidationError(
                            f"line {sub.lineno}: re-aliasing PSUM reference {dref!r} is forbidden"
                        )
                elif isinstance(sub, ast.NamedExpr):
                    dref = _find_psum_ref(sub.value, psum_derived_vars)
                    if dref is not None:
                        raise NkiValidationError(
                            f"line {sub.lineno}: re-aliasing PSUM reference {dref!r} is forbidden"
                        )

    return declared_psum_vars, all_psum_refs


def _collect_immutable_const_env(fn_node: ast.FunctionDef, module_consts: dict[str, int]) -> dict[str, int]:
    """Collect constant integers that are never mutated anywhere in ``fn_node``."""
    mutated: set[str] = {
        a.arg for a in (
            list(fn_node.args.posonlyargs)
            + list(fn_node.args.args)
            + list(fn_node.args.kwonlyargs)
        )
    }
    if fn_node.args.vararg is not None:
        mutated.add(fn_node.args.vararg.arg)
    if fn_node.args.kwarg is not None:
        mutated.add(fn_node.args.kwarg.arg)

    top_assign_counts: dict[str, int] = {}
    env: dict[str, int] = dict(module_consts)

    def _mark_nested_writes(stmts: list[ast.stmt]) -> None:
        for st in stmts:
            for sub in ast.walk(st):
                if isinstance(sub, ast.Assign):
                    for t in sub.targets:
                        mutated.update(_iter_assigned_names(t))
                elif isinstance(sub, ast.AnnAssign):
                    mutated.update(_iter_assigned_names(sub.target))
                elif isinstance(sub, ast.AugAssign):
                    mutated.update(_iter_assigned_names(sub.target))
                elif isinstance(sub, ast.For):
                    mutated.update(_iter_assigned_names(sub.target))
                elif isinstance(sub, ast.With):
                    for item in sub.items:
                        if item.optional_vars is not None:
                            mutated.update(_iter_assigned_names(item.optional_vars))
                elif isinstance(sub, ast.NamedExpr):
                    mutated.add(sub.target.id)

    for stmt in fn_node.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            name = stmt.targets[0].id
            top_assign_counts[name] = top_assign_counts.get(name, 0) + 1
            val = _eval_const_int(stmt.value, env)
            if val is None or top_assign_counts[name] > 1 or name in mutated:
                mutated.add(name)
                env.pop(name, None)
            else:
                env[name] = val
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            name = stmt.target.id
            top_assign_counts[name] = top_assign_counts.get(name, 0) + 1
            val = _eval_const_int(stmt.value, env)
            if val is None or top_assign_counts[name] > 1 or name in mutated:
                mutated.add(name)
                env.pop(name, None)
            else:
                env[name] = val
        else:
            _mark_nested_writes([stmt])

    for name in mutated:
        env.pop(name, None)
    return env


def _loop_body_has_break(stmts: list[ast.stmt]) -> bool:
    """Return True if ``stmts`` contains a ``break`` targeting the enclosing loop."""
    for st in stmts:
        if isinstance(st, ast.Break):
            return True
        if isinstance(st, (ast.For, ast.While, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        if isinstance(st, ast.If):
            if _loop_body_has_break(st.body) or _loop_body_has_break(st.orelse):
                return True
        elif isinstance(st, ast.With):
            if _loop_body_has_break(st.body):
                return True
        elif isinstance(st, ast.Try):
            if (
                _loop_body_has_break(st.body)
                or _loop_body_has_break(st.orelse)
                or _loop_body_has_break(st.finalbody)
                or any(_loop_body_has_break(h.body) for h in st.handlers)
            ):
                return True
    return False


def _loop_body_has_early_exit(stmts: list[ast.stmt]) -> bool:
    """Return True if ``stmts`` contains a ``break`` or ``continue`` targeting the enclosing loop."""
    for st in stmts:
        if isinstance(st, (ast.Break, ast.Continue)):
            return True
        if isinstance(st, (ast.For, ast.While, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        if isinstance(st, ast.If):
            if _loop_body_has_early_exit(st.body) or _loop_body_has_early_exit(st.orelse):
                return True
        elif isinstance(st, ast.With):
            if _loop_body_has_early_exit(st.body):
                return True
        elif isinstance(st, ast.Try):
            if (
                _loop_body_has_early_exit(st.body)
                or _loop_body_has_early_exit(st.orelse)
                or _loop_body_has_early_exit(st.finalbody)
                or any(_loop_body_has_early_exit(h.body) for h in st.handlers)
            ):
                return True
    return False


def _for_loop_static_trips(stmt: ast.For, const_env: dict[str, int]) -> int | None:
    """Return the exact static trip count of a ``for`` loop if statically known and
    free of early ``break``/``continue`` exits, else ``None``."""
    if _loop_body_has_early_exit(stmt.body):
        return None
    it = stmt.iter
    if isinstance(it, ast.Call):
        if it.keywords or any(isinstance(a, ast.Starred) for a in it.args):
            return None
        chain = _normalize_chain(_attr_chain(it.func))
        if chain not in ("range", "nl.affine_range", "nl.sequential_range", "nl.static_range"):
            return None
        vals = [_eval_const_int(a, const_env) for a in it.args]
        if any(v is None for v in vals):
            return None
        if len(vals) == 1:
            stop = vals[0]
            assert stop is not None
            return max(0, stop)
        if len(vals) == 2:
            start, stop = vals[0], vals[1]
            assert start is not None and stop is not None
            return max(0, stop - start)
        if len(vals) == 3:
            start, stop, step = vals[0], vals[1], vals[2]
            assert start is not None and stop is not None and step is not None
            if step == 0:
                return None
            if step > 0:
                return max(0, (stop - start + step - 1) // step)
            return max(0, (start - stop - step - 1) // (-step))
        return None
    if isinstance(it, (ast.Tuple, ast.List)):
        if any(isinstance(e, ast.Starred) for e in it.elts):
            return None
        return len(it.elts)
    return None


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
    bank_bytes: int,
    nc_arch: str,
    const_env: dict[str, int],
    loop_const_env: dict[str, int],
) -> None:
    """Enforce uniform pinned vs. unpinned nl.psum allocations, pinned bank disjointness,
    8-bank live PSUM capacity, and sound zero-trip loop liveness even when ``manifest=None``."""
    seen_pinned_psum = False
    seen_unpinned_psum = False
    # var_key -> pinned bank_id (int) or None (unpinned)
    declared_psum_bank: dict[str, int | None] = {}
    # Legacy PSUM containers: container_name -> list of underlying declared PSUM var names
    container_elems: dict[str, list[str]] = {}
    anon_counter = 0

    def _merge_aliases(
        a1: dict[str, set[str]],
        a2: dict[str, set[str]],
    ) -> dict[str, set[str]]:
        out: dict[str, set[str]] = {k: set(v) for k, v in a1.items()}
        for k, v in a2.items():
            if k in out:
                out[k] = out[k] | v
            else:
                out[k] = set(v)
        return out

    def _resolve_psum_targets(
        node: ast.AST | None,
        alias_map: dict[str, set[str]],
        lineno: int,
    ) -> set[str]:
        if node is None:
            return set()
        if isinstance(node, ast.Name):
            if node.id in declared_psum_bank:
                return {node.id}
            if node.id in alias_map:
                return set(alias_map[node.id])
            return set()
        if isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in container_elems:
                elems = container_elems[node.value.id]
                idx_val = _eval_const_int(node.slice, loop_const_env)
                if idx_val is not None:
                    if -len(elems) <= idx_val < len(elems):
                        return {elems[idx_val]}
                    raise NkiValidationError(
                        f"line {lineno}: PSUM container index {idx_val} out of bounds for {node.value.id!r}"
                    )
                return set(elems)
            return _resolve_psum_targets(node.value, alias_map, lineno)
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute)
            and node.func.attr in ("ap", "reshape", "view")
        ):
            return _resolve_psum_targets(node.func.value, alias_map, lineno)
        tracked = set(declared_psum_bank) | set(container_elems) | set(alias_map)
        obf_ref = _find_psum_ref(node, tracked)
        if obf_ref is not None:
            raise NkiValidationError(
                f"line {lineno}: indirect or obfuscated PSUM expression referencing {obf_ref!r} is forbidden"
            )
        return set()

    def _record_container_or_alias_assign(
        lhs: str,
        rhs: ast.AST,
        alias_map: dict[str, set[str]],
        lineno: int,
    ) -> None:
        flat = _is_flat_psum_container_literal(rhs, set(declared_psum_bank))
        if flat is not None:
            container_elems[lhs] = flat
            return
        if (
            isinstance(rhs, ast.Subscript)
            and isinstance(rhs.value, ast.Name)
            and rhs.value.id in container_elems
        ):
            alias_map[lhs] = _resolve_psum_targets(rhs, alias_map, lineno)

    def _mark_targets_live(
        live: dict[str, int | None],
        targets: set[str],
        lineno: int,
    ) -> None:
        for var in sorted(targets):
            if var in declared_psum_bank:
                _mark_live(live, var, declared_psum_bank[var], lineno, is_alloc=False)

    def _drain_targets(live: dict[str, int | None], targets: set[str]) -> None:
        # Only a definite single-target drain can mark a PSUM bank free;
        # dynamic multi-target aliases cannot prove which bank was drained.
        if len(targets) == 1:
            only = next(iter(targets))
            live.pop(only, None)

    def _mark_live(
        live: dict[str, int | None],
        key: str,
        bank_id: int | None,
        lineno: int,
        *,
        is_alloc: bool,
    ) -> None:
        if is_alloc and key in live:
            raise NkiValidationError(
                f"line {lineno}: PSUM variable {key!r} re-allocated while still live"
            )
        if bank_id is not None:
            for other_var, other_bank in live.items():
                if other_var != key and other_bank == bank_id:
                    raise NkiValidationError(
                        f"line {lineno}: PSUM bank conflict on bank {bank_id}: simultaneously live "
                        f"pinned PSUM variables {other_var!r} and {key!r} both occupy bank {bank_id}"
                    )
        live[key] = bank_id
        if len(live) > max_banks:
            mode = "pinned" if bank_id is not None else "unpinned"
            raise NkiValidationError(
                f"line {lineno}: simultaneously live {mode} nl.psum allocations "
                f"({len(live)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                f"{sorted(live)}"
            )

    def _merge_live(dicts: list[dict[str, int | None]], lineno: int) -> dict[str, int | None]:
        merged: dict[str, int | None] = {}
        for d in dicts:
            for k, v in d.items():
                if k not in merged:
                    merged[k] = v
        if len(merged) > max_banks:
            raise NkiValidationError(
                f"line {lineno}: simultaneously live nl.psum allocations "
                f"({len(merged)}) exceed {max_banks}-bank PSUM capacity on {nc_arch}: "
                f"{sorted(merged)}"
            )
        return merged

    def _handle_call(
        call: ast.Call,
        assigned_var: str | None,
        live: dict[str, int | None],
        alias_map: dict[str, set[str]],
    ) -> None:
        nonlocal seen_pinned_psum, seen_unpinned_psum, anon_counter
        # Visit nested call expressions in arguments first (rare in NKI subset).
        for arg in call.args:
            for sub in ast.walk(arg):
                if isinstance(sub, ast.Call):
                    _handle_call(sub, None, live, alias_map)
        for kw_arg in call.keywords:
            for sub in ast.walk(kw_arg.value):
                if isinstance(sub, ast.Call):
                    _handle_call(sub, None, live, alias_map)

        chain = _normalize_chain(_attr_chain(call.func))
        if chain is None:
            return

        if chain == "nl.ndarray":
            kw = {k.arg: k.value for k in call.keywords if k.arg is not None}
            buf_node = kw["buffer"] if "buffer" in kw else (call.args[2] if len(call.args) >= 3 else None)
            buf_chain = "nl.sbuf" if buf_node is None else _normalize_chain(_attr_chain(buf_node))
            if buf_chain != "nl.psum":
                return
            bank_id: int | None
            if "address" in kw:
                seen_pinned_psum = True
                addr = _eval_int_tuple(kw["address"], const_env)
                bank_id = (addr[1] // bank_bytes) if (addr is not None and len(addr) == 2) else None
            else:
                seen_unpinned_psum = True
                bank_id = None
            if seen_pinned_psum and seen_unpinned_psum:
                raise NkiValidationError(
                    f"line {call.lineno}: mixed pinned and unpinned nl.psum allocations are forbidden"
                )
            if assigned_var is not None:
                key = assigned_var
                declared_psum_bank[assigned_var] = bank_id
            else:
                key = f"<anon_psum_{anon_counter}>"
                anon_counter += 1
                declared_psum_bank[key] = bank_id
            _mark_live(live, key, bank_id, call.lineno, is_alloc=True)
            return

        if not chain.startswith("nisa."):
            return
        op_name = chain.split(".", 1)[1]
        kw = {k.arg: k.value for k in call.keywords if k.arg is not None}

        if op_name in ("nc_matmul", "nc_transpose", "memset"):
            dst_node = call.args[0] if call.args else kw.get("dst")
            dst_targets = _resolve_psum_targets(dst_node, alias_map, call.lineno)
            if dst_targets:
                _mark_targets_live(live, dst_targets, call.lineno)
        elif op_name == "tensor_copy":
            dst_node = call.args[0] if call.args else kw.get("dst")
            src_node = call.args[1] if len(call.args) >= 2 else kw.get("src")
            src_targets = _resolve_psum_targets(src_node, alias_map, call.lineno)
            dst_targets = _resolve_psum_targets(dst_node, alias_map, call.lineno)
            if src_targets:
                _drain_targets(live, src_targets)
            if dst_targets:
                _mark_targets_live(live, dst_targets, call.lineno)
        elif op_name in ("activation", "activation_reduce"):
            data_node = call.args[2] if len(call.args) >= 3 else kw.get("data")
            data_targets = _resolve_psum_targets(data_node, alias_map, call.lineno)
            if data_targets:
                _drain_targets(live, data_targets)
        elif op_name == "tensor_scalar":
            dst_node = call.args[0] if call.args else kw.get("dst")
            data_node = call.args[1] if len(call.args) >= 2 else kw.get("data")
            data_targets = _resolve_psum_targets(data_node, alias_map, call.lineno)
            dst_targets = _resolve_psum_targets(dst_node, alias_map, call.lineno)
            if data_targets:
                _drain_targets(live, data_targets)
            if dst_targets:
                _mark_targets_live(live, dst_targets, call.lineno)

    def _walk_expr_calls(
        expr: ast.AST,
        live: dict[str, int | None],
        alias_map: dict[str, set[str]],
    ) -> None:
        if isinstance(expr, ast.Call):
            _handle_call(expr, None, live, alias_map)
            return
        for child in ast.iter_child_nodes(expr):
            _walk_expr_calls(child, live, alias_map)

    def _walk_stmts(
        stmts: list[ast.stmt],
        live: dict[str, int | None],
        alias_in: dict[str, set[str]],
        break_exits: list[tuple[dict[str, int | None], dict[str, set[str]]]] | None = None,
        continue_exits: list[tuple[dict[str, int | None], dict[str, set[str]]]] | None = None,
    ) -> tuple[dict[str, int | None], dict[str, set[str]]]:
        cur = dict(live)
        aliases: dict[str, set[str]] = {k: set(v) for k, v in alias_in.items()}
        for stmt in stmts:
            if isinstance(stmt, ast.Break):
                if break_exits is not None:
                    break_exits.append((dict(cur), {k: set(v) for k, v in aliases.items()}))
                return cur, aliases
            if isinstance(stmt, ast.Continue):
                if continue_exits is not None:
                    continue_exits.append((dict(cur), {k: set(v) for k, v in aliases.items()}))
                return cur, aliases
            if isinstance(stmt, ast.Assign):
                if (
                    len(stmt.targets) == 1
                    and isinstance(stmt.targets[0], ast.Name)
                    and isinstance(stmt.value, ast.Call)
                ):
                    _handle_call(stmt.value, stmt.targets[0].id, cur, aliases)
                else:
                    _walk_expr_calls(stmt.value, cur, aliases)
                    if len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                        _record_container_or_alias_assign(
                            stmt.targets[0].id, stmt.value, aliases, stmt.lineno
                        )
            elif isinstance(stmt, ast.AnnAssign):
                if stmt.value is not None:
                    if isinstance(stmt.target, ast.Name) and isinstance(stmt.value, ast.Call):
                        _handle_call(stmt.value, stmt.target.id, cur, aliases)
                    else:
                        _walk_expr_calls(stmt.value, cur, aliases)
                        if isinstance(stmt.target, ast.Name):
                            _record_container_or_alias_assign(
                                stmt.target.id, stmt.value, aliases, stmt.lineno
                            )
            elif isinstance(stmt, ast.Expr):
                _walk_expr_calls(stmt.value, cur, aliases)
            elif isinstance(stmt, ast.If):
                _walk_expr_calls(stmt.test, cur, aliases)
                live_then, alias_then = _walk_stmts(
                    stmt.body, dict(cur), aliases, break_exits, continue_exits
                )
                live_else, alias_else = _walk_stmts(
                    stmt.orelse, dict(cur), aliases, break_exits, continue_exits
                )
                cur = _merge_live([live_then, live_else], stmt.lineno)
                aliases = _merge_aliases(alias_then, alias_else)
            elif isinstance(stmt, (ast.For, ast.While)):
                if isinstance(stmt, ast.For):
                    _walk_expr_calls(stmt.iter, cur, aliases)
                    static_trips = _for_loop_static_trips(stmt, loop_const_env)
                else:
                    _walk_expr_calls(stmt.test, cur, aliases)
                    static_trips = None

                has_break = _loop_body_has_break(stmt.body)
                loop_breaks: list[tuple[dict[str, int | None], dict[str, set[str]]]] = []
                loop_conts: list[tuple[dict[str, int | None], dict[str, set[str]]]] = []

                def _step_loop_body(
                    in_live: dict[str, int | None],
                    in_alias: dict[str, set[str]],
                ) -> tuple[dict[str, int | None], dict[str, set[str]]]:
                    iter_conts: list[tuple[dict[str, int | None], dict[str, set[str]]]] = []
                    out_live, out_alias = _walk_stmts(
                        stmt.body, dict(in_live), in_alias, loop_breaks, iter_conts
                    )
                    loop_conts.extend(iter_conts)
                    if iter_conts:
                        out_live = _merge_live(
                            [out_live, *[c[0] for c in iter_conts]], stmt.lineno
                        )
                        for _, ca in iter_conts:
                            out_alias = _merge_aliases(out_alias, ca)
                    return out_live, out_alias

                if static_trips == 0:
                    # Validate loop body for intra-body bugs, but 0 trips cannot drain pre-loop PSUMs.
                    _step_loop_body(cur, aliases)
                elif static_trips == 1:
                    cur, aliases = _step_loop_body(cur, aliases)
                elif static_trips is not None and static_trips >= 2:
                    live_iter1, alias_iter1 = _step_loop_body(cur, aliases)
                    acc = dict(live_iter1)
                    acc_alias = {k: set(v) for k, v in alias_iter1.items()}
                    prev = dict(live_iter1)
                    prev_alias = {k: set(v) for k, v in alias_iter1.items()}
                    for _ in range(max_banks + 2):
                        nxt, nxt_alias = _step_loop_body(prev, prev_alias)
                        acc = _merge_live([acc, nxt], stmt.lineno)
                        acc_alias = _merge_aliases(acc_alias, nxt_alias)
                        if (nxt == prev or acc == prev) and acc_alias == prev_alias:
                            break
                        prev = dict(acc)
                        prev_alias = {k: set(v) for k, v in acc_alias.items()}
                    cur, aliases = acc, acc_alias
                else:
                    # Unknown trip count (could be 0, 1, or 2+): pre-loop live PSUMs remain live!
                    live_before = dict(cur)
                    alias_before = {k: set(v) for k, v in aliases.items()}
                    live_iter1, alias_iter1 = _step_loop_body(live_before, alias_before)
                    acc = dict(live_iter1)
                    acc_alias = {k: set(v) for k, v in alias_iter1.items()}
                    prev = dict(live_iter1)
                    prev_alias = {k: set(v) for k, v in alias_iter1.items()}
                    for _ in range(max_banks + 2):
                        nxt, nxt_alias = _step_loop_body(prev, prev_alias)
                        acc = _merge_live([acc, nxt], stmt.lineno)
                        acc_alias = _merge_aliases(acc_alias, nxt_alias)
                        if (nxt == prev or acc == prev) and acc_alias == prev_alias:
                            break
                        prev = dict(acc)
                        prev_alias = {k: set(v) for k, v in acc_alias.items()}
                    cur = _merge_live([live_before, acc], stmt.lineno)
                    aliases = _merge_aliases(alias_before, acc_alias)

                if stmt.orelse:
                    # H-4.5: if loop body can break, orelse may be skipped, so keep pre-orelse
                    # AND all break-exit live PSUMs!
                    live_orelse, alias_orelse = _walk_stmts(
                        stmt.orelse, dict(cur), aliases, break_exits, continue_exits
                    )
                    if has_break or loop_breaks:
                        cur = _merge_live(
                            [cur, live_orelse, *[b[0] for b in loop_breaks]], stmt.lineno
                        )
                        aliases = _merge_aliases(aliases, alias_orelse)
                        for _, ba in loop_breaks:
                            aliases = _merge_aliases(aliases, ba)
                    else:
                        cur, aliases = live_orelse, alias_orelse
                elif loop_breaks:
                    cur = _merge_live([cur, *[b[0] for b in loop_breaks]], stmt.lineno)
                    for _, ba in loop_breaks:
                        aliases = _merge_aliases(aliases, ba)
            elif isinstance(stmt, ast.With):
                for item in stmt.items:
                    _walk_expr_calls(item.context_expr, cur, aliases)
                cur, aliases = _walk_stmts(
                    stmt.body, cur, aliases, break_exits, continue_exits
                )
            else:
                for child in ast.iter_child_nodes(stmt):
                    if isinstance(child, ast.expr):
                        _walk_expr_calls(child, cur, aliases)
        return cur, aliases

    _walk_stmts(fn_node.body, {}, {})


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
                dst_psum = _base_var_name(dst_node)
                if dst_psum not in psum_vars:
                    dst_psum = _find_psum_ref(dst_node, psum_vars)
                if "engine" in kw and engine_chain not in _VALID_ENGINES:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.memset requires a valid literal "
                        f"engine=nisa.engine.<name> (got {engine_chain!r})"
                    )
                if dst_psum is not None and engine_chain == "nisa.engine.gpsimd":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.memset on PSUM buffer {dst_psum!r} "
                        "cannot use nisa.engine.gpsimd"
                    )

            if op_name == "tensor_scalar":
                dst_node = call.args[0] if call.args else kw.get("dst")
                data_node = call.args[1] if len(call.args) >= 2 else kw.get("data")
                dst_psum = _base_var_name(dst_node)
                if dst_psum not in psum_vars:
                    dst_psum = _find_psum_ref(dst_node, psum_vars)
                data_psum = _base_var_name(data_node)
                if data_psum not in psum_vars:
                    data_psum = _find_psum_ref(data_node, psum_vars)
                if "engine" in kw and engine_chain not in _VALID_ENGINES:
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar requires a valid literal "
                        f"engine=nisa.engine.<name> (got {engine_chain!r})"
                    )
                eff_engine = engine_chain if "engine" in kw else "nisa.engine.vector"
                if data_psum is not None and eff_engine != "nisa.engine.vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar reading PSUM buffer {data_psum!r} "
                        f"requires engine=nisa.engine.vector (got {eff_engine!r})"
                    )
                if dst_psum is not None and eff_engine != "nisa.engine.vector":
                    raise NkiValidationError(
                        f"line {call.lineno}: nisa.tensor_scalar writing PSUM buffer {dst_psum!r} "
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
            fn_loop_consts = _collect_immutable_const_env(node, module_consts)
            _, fn_engine_psum_vars = _collect_and_validate_psum_bindings(
                node,
                allow_psum_containers=(parsed_manifest is None),
            )
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    _check_call(sub, fn_consts, fn_engine_psum_vars)
            _check_fn_psum_capacity_and_uniformity(
                node,
                max_banks=limits["psum_banks"],
                bank_bytes=limits["psum_bank_bytes"],
                nc_arch=nc_arch,
                const_env=fn_consts,
                loop_const_env=fn_loop_consts,
            )
        elif not isinstance(node, (ast.Import, ast.ImportFrom)):
            for sub in ast.walk(node):
                if isinstance(sub, _FORBIDDEN_NESTED_NODES):
                    raise NkiValidationError(
                        f"line {sub.lineno}: {type(sub).__name__} is forbidden in deterministic NKI subset"
                    )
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
    loop_const_env = _collect_immutable_const_env(kernel_fn, module_consts)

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
                static_trips = _for_loop_static_trips(stmt, loop_const_env)
                has_break = _loop_body_has_break(stmt.body)
                events.append(("for", body_ev, orelse_ev, stmt.lineno, static_trips, has_break))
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
        for field in ("var", "shape", "dtype", "p_len", "f_byte_len"):
            if ext[field] != exp.get(field):
                raise NkiValidationError(
                    f"SBUF allocation #{idx} {field} mismatch: AST={ext[field]!r}, manifest={exp.get(field)!r}"
                )
        exp_zeroed = exp.get("zeroed")
        if type(exp_zeroed) is not bool:
            raise NkiValidationError(
                f"SBUF allocation #{idx} zeroed mismatch: manifest zeroed must be bool, got {exp_zeroed!r}"
            )
        # H7.3: manifest zeroed=True requires immediate full-buffer zeroing in AST;
        # manifest zeroed=False permits an explicit subsequent nisa.memset because
        # engine_ports independently verifies exact memset counts & ordering.
        if exp_zeroed and not ext["zeroed"]:
            raise NkiValidationError(
                f"SBUF allocation #{idx} zeroed mismatch: AST={ext['zeroed']!r}, manifest={exp_zeroed!r}"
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

    def _check_live_bank_assign(
        live: dict[str, int],
        var_key: str,
        alloc_idx: int,
        lineno: int,
        *,
        is_alloc: bool = False,
    ) -> None:
        if is_alloc and var_key in live:
            raise NkiValidationError(
                f"line {lineno}: PSUM variable {var_key!r} re-allocated while still live"
            )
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

    def _merge_manifest_live(dicts: list[dict[str, int]], lineno: int) -> dict[str, int]:
        merged: dict[str, int] = {}
        for d in dicts:
            for k, v in d.items():
                if k not in merged:
                    merged[k] = v
        if len(merged) > max_banks:
            raise NkiValidationError(
                f"line {lineno}: simultaneously live PSUM variables ({len(merged)}) "
                f"exceed {max_banks}-bank PSUM capacity on {nc_arch}"
            )
        return merged

    def _replay_psum_events(evs: list[Any], live_in: dict[str, int]) -> dict[str, int]:
        live = dict(live_in)
        for ev in evs:
            tag = ev[0]
            if tag == "alloc":
                _, alloc_idx, var_key, lineno = ev
                _check_live_bank_assign(live, var_key, alloc_idx, lineno, is_alloc=True)
            elif tag == "write":
                _, alloc_idx, var_key, lineno = ev
                _check_live_bank_assign(live, var_key, alloc_idx, lineno, is_alloc=False)
            elif tag == "drain":
                _, _alloc_idx, var_key, _lineno = ev
                live.pop(var_key, None)
            elif tag == "if":
                _, then_ev, else_ev, lineno = ev
                live_then = _replay_psum_events(then_ev, dict(live))
                live_else = _replay_psum_events(else_ev, dict(live))
                live = _merge_manifest_live([live_then, live_else], lineno)
            elif tag == "for":
                _, body_ev, orelse_ev, lineno, static_trips, has_break = ev
                if static_trips == 0:
                    _replay_psum_events(body_ev, dict(live))
                elif static_trips == 1:
                    live = _replay_psum_events(body_ev, dict(live))
                elif static_trips is not None and static_trips >= 2:
                    live_iter1 = _replay_psum_events(body_ev, dict(live))
                    acc = dict(live_iter1)
                    prev = dict(live_iter1)
                    for _ in range(max_banks + 2):
                        nxt = _replay_psum_events(body_ev, dict(prev))
                        acc = _merge_manifest_live([acc, nxt], lineno)
                        if nxt == prev or acc == prev:
                            break
                        prev = dict(acc)
                    live = acc
                else:
                    # Unknown trip count (H7.2): 0-trip path preserves pre-loop live PSUMs!
                    live_before = dict(live)
                    live_iter1 = _replay_psum_events(body_ev, dict(live_before))
                    acc = dict(live_iter1)
                    prev = dict(live_iter1)
                    for _ in range(max_banks + 2):
                        nxt = _replay_psum_events(body_ev, dict(prev))
                        acc = _merge_manifest_live([acc, nxt], lineno)
                        if nxt == prev or acc == prev:
                            break
                        prev = dict(acc)
                    live = _merge_manifest_live([live_before, acc], lineno)
                if orelse_ev:
                    live_orelse = _replay_psum_events(orelse_ev, dict(live))
                    if has_break:
                        live = _merge_manifest_live([live, live_orelse], lineno)
                    else:
                        live = live_orelse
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
