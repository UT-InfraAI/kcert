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
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any

from runtime import profiles

__all__ = [
    "NkiValidationError",
    "NkiSpillError",
    "validate_nki_source",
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


def validate_nki_source(
    code: str,
    *,
    nc_arch: str = "nc_v2",
    allow_non_bit_exact_transpose: bool = False,
    allow_unpinned_sbuf: bool = False,
) -> dict[str, Any]:
    """Validate NKI Beta 2 Python source against the strict deterministic subset.

    Returns structured metadata:
    ``kernel_name``, ``kernel_names``, ``nc_arch``, ``sbuf_allocations``,
    ``psum_allocations``, ``psum_banks_used``, ``nisa_ops``, ``sha256``.
    """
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

    def _check_call(call: ast.Call, const_env: dict[str, int]) -> None:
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
                unpinned_sbuf = (buf_chain == "nl.sbuf" and allow_unpinned_sbuf and "address" not in kw)
                if unpinned_sbuf:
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
                        "address": None if unpinned_sbuf else [p_off, f_byte_off],
                        "p_len": p_len,
                        "f_byte_len": f_byte_len,
                    })
                else:
                    bank_bytes = limits["psum_bank_bytes"]
                    bank_id = f_byte_off // bank_bytes
                    in_bank_off = f_byte_off % bank_bytes
                    if not (0 <= bank_id < limits["psum_banks"]):
                        raise NkiValidationError(
                            f"line {call.lineno}: nl.psum bank_id {bank_id} out of range 0..{limits['psum_banks'] - 1}"
                        )
                    if f_elems > limits["psum_bank_fp32_elems"]:
                        raise NkiValidationError(
                            f"line {call.lineno}: nl.psum free-dim elements {f_elems} exceeds "
                            f"{limits['psum_bank_fp32_elems']} on {nc_arch}"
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
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    _check_call(sub, fn_consts)
        elif not isinstance(node, (ast.Import, ast.ImportFrom)):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    _check_call(sub, module_consts)

    digest = hashlib.sha256(code.encode("utf-8")).hexdigest()
    return {
        "kernel_name": kernel_names[0],
        "kernel_names": kernel_names,
        "nc_arch": nc_arch,
        "sbuf_allocations": sbuf_allocations,
        "psum_allocations": psum_allocations,
        "psum_banks_used": sorted(psum_banks_used),
        "nisa_ops": nisa_ops,
        "sha256": digest,
    }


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
    allow_unpinned_sbuf: bool = False,
    roofline_v2: bool = False,
) -> dict[str, Any]:
    """Validate and (when neuronx-cc is installed) compile an NKI Beta 2 source file."""
    prof = profiles.profile(profile)
    if prof.get("backend", "nvptx") != "neuron-nki":
        raise ValueError(f"profile {profile!r} is not a neuron-nki profile")

    nc_arch = prof["nc_arch"]
    validation = validate_nki_source(code, nc_arch=nc_arch, allow_unpinned_sbuf=allow_unpinned_sbuf)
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
            "roofline_v2": roofline_v2,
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
    cc_version = (ver_proc.stdout or ver_proc.stderr).strip()

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(out_dir) if out_dir is not None else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        src = source_path if source_path is not None else (work / f"{validation['kernel_name']}.nki.py")
        if not src.exists():
            src.write_text(code, encoding="utf-8")
        metrics_path = work / f"{validation['kernel_name']}.metrics.json"
        env = dict(os.environ)
        env["NEURON_CC_FLAGS"] = cc_flags
        proc = subprocess.run(
            [neuronx_cc, "compile", str(src), *prof["cc_flags"], "--output", str(work / f"{validation['kernel_name']}.neff")],
            capture_output=True,
            text=True,
            env=env,
            check=False,
            timeout=600,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"neuronx-cc failed (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()}"
            )
        spills = inspect_neff_spills(metrics_path) if metrics_path.is_file() else None
        return {
            "status": "compiled",
            "profile": profile,
            "nc_arch": nc_arch,
            "roofline_v2": roofline_v2,
            "neuron_cc_flags": cc_flags,
            "neuronx_cc": neuronx_cc,
            "neuronx_cc_version": cc_version,
            "source_path": str(src),
            "source_sha256": validation["sha256"],
            "validation": validation,
            "spills": spills,
            "neff_path": str(work / f"{validation['kernel_name']}.neff"),
        }
