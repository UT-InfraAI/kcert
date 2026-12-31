"""Google TPU Mosaic MLIR backend: strict subset validator and compile driver.

Enforces the deterministic Mosaic MLIR subset targeting Google TPU v5e (``tpu_v5e@v0``)
and TPU v6e (``tpu_v6e@v0``):
- Strict op whitelist: ``module``, ``func.func``, ``tpu.vmem_alloc``, ``tpu.vmem_zero``,
  ``tpu.enqueue_dma``, ``tpu.wait_dma``, ``tpu.matmul``, ``tpu.xlu_transpose``,
  ``tpu.vpu_reduce``, ``tpu.vpu_unary``, ``tpu.vpu_binary``, ``tpu.vpu_scalar``,
  ``scf.for``, ``return``. Any unknown op or unparsed line is rejected fail-closed.
- Rejects any ``fastmath<...>`` flag other than absent or ``fastmath<none>``.
- Validates every ``tpu.vmem_alloc`` carries explicit constant ``byte_offset`` and
  ``byte_len`` (multiples of 4096, ``byte_offset + byte_len <= vmem_bytes``,
  ``byte_len >= tensor_bytes``), with pairwise non-overlapping intervals.
- Validates every ``tpu.enqueue_dma`` (``sem in 0..7``) is paired with a matching
  ``tpu.wait_dma`` on the same semaphore before any use or reuse of that VMEM buffer,
  and all semaphores are idle at loop boundaries and function return.
- Validates ``tpu.matmul`` tile dimensions (``1 <= m, n, k <= 128`` on ``tpu_v5e``,
  ``<= 256`` on ``tpu_v6e``).
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
from typing import Any

from runtime import profiles

__all__ = [
    "MosaicValidationError",
    "MemRefType",
    "ParsedOp",
    "ParsedForLoop",
    "ParsedKernel",
    "parse_mosaic_mlir",
    "validate_mosaic_mlir",
    "verify_mosaic_dma_manifest",
    "compile_mosaic_mlir",
]


class MosaicValidationError(ValueError):
    """Raised when Mosaic MLIR violates the deterministic TPU subset or hardware bounds."""


_ARCH_LIMITS: dict[str, dict[str, int]] = {
    "tpu_v5e": {
        "mxu_dim": 128,
        "vreg_sublanes": 8,
        "vreg_lanes": 128,
        "vmem_bytes": 16777216,  # 16 MiB
        "smem_bytes": 1048576,   # 1 MiB
        "dma_sems": 8,
        "vmem_align": 4096,
    },
    "tpu_v6e": {
        "mxu_dim": 256,
        "vreg_sublanes": 8,
        "vreg_lanes": 128,
        "vmem_bytes": 33554432,  # 32 MiB
        "smem_bytes": 1048576,   # 1 MiB
        "dma_sems": 8,
        "vmem_align": 4096,
    },
}

_DTYPE_BYTES: dict[str, int] = {
    "bf16": 2,
    "f32": 4,
    "i32": 4,
    "u32": 4,
}

_VALID_REDUCE_OPS = frozenset({"max", "add"})
_VALID_UNARY_OPS = frozenset({
    "exp", "tanh", "rsqrt", "reciprocal", "neg", "abs", "sqrt",
    "cast_bf16", "cast_f32", "copy",
})
_FLOAT_ONLY_UNARY_OPS = frozenset({"exp", "tanh", "rsqrt", "reciprocal", "sqrt"})
_FLOAT_DTYPES = frozenset({"bf16", "f32"})
_VALID_BINARY_OPS = frozenset({"add", "sub", "mul", "div", "max", "min"})
_VALID_SCALAR_OPS = frozenset({"add", "sub", "mul", "div", "max", "min", "fill"})

_FASTMATH_RE = re.compile(r"\bfastmath\s*<\s*([^>]+?)\s*>")
_IDENT_RE = re.compile(r"%[A-Za-z_][A-Za-z0-9_]*")
_MEMREF_RE = re.compile(
    r"^memref<\s*([0-9x]+)(bf16|f32|i32|u32)(?:\s*,\s*(#tpu\.vmem|#tpu\.hbm))?\s*>$"
)
_MODULE_OPEN_RE = re.compile(r"^module(?:\s+attributes\s*\{([^}]*)\})?\s*\{$")
_FUNC_OPEN_RE = re.compile(
    r"^func\.func\s+@([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)(?:\s+attributes\s*\{([^}]*)\})?\s*\{$"
)
_FOR_OPEN_RE = re.compile(
    r"^scf\.for\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*=\s*(-?\d+)\s+to\s+(-?\d+)\s+step\s+(-?\d+)\s*\{$"
)
_VMEM_ALLOC_RE = re.compile(
    r"^(%[A-Za-z_][A-Za-z0-9_]*)\s*=\s*tpu\.vmem_alloc\s*\{([^}]*)\}\s*:\s*(memref<[^>]+>)$"
)
_VMEM_ZERO_RE = re.compile(r"^tpu\.vmem_zero\s+(%[A-Za-z_][A-Za-z0-9_]*)$")
_ENQUEUE_DMA_RE = re.compile(
    r"^tpu\.enqueue_dma\s+(%[A-Za-z_][A-Za-z0-9_]*)(?:\[([^\]]*)\])?\s*,\s*"
    r"(%[A-Za-z_][A-Za-z0-9_]*)(?:\[([^\]]*)\])?\s*\{([^}]*)\}$"
)
_WAIT_DMA_RE = re.compile(r"^tpu\.wait_dma\s*\{([^}]*)\}$")
_MATMUL_RE = re.compile(
    r"^tpu\.matmul\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*"
    r"(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_XLU_TRANSPOSE_RE = re.compile(
    r"^tpu\.xlu_transpose\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)"
    r"(?:\s*\{([^}]*)\})?$"
)
_VPU_REDUCE_RE = re.compile(
    r"^tpu\.vpu_reduce\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_VPU_UNARY_RE = re.compile(
    r"^tpu\.vpu_unary\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_VPU_BINARY_RE = re.compile(
    r"^tpu\.vpu_binary\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*"
    r"(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_VPU_SCALAR_TWO_RE = re.compile(
    r"^tpu\.vpu_scalar\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_VPU_SCALAR_ONE_RE = re.compile(
    r"^tpu\.vpu_scalar\s+(%[A-Za-z_][A-Za-z0-9_]*)\s*\{([^}]*)\}$"
)
_RETURN_RE = re.compile(r"^return$")


@dataclass(frozen=True)
class MemRefType:
    shape: tuple[int, ...]
    dtype: str
    space: str  # "hbm" or "vmem"

    @property
    def num_elements(self) -> int:
        total = 1
        for d in self.shape:
            total *= d
        return total

    @property
    def num_bytes(self) -> int:
        return self.num_elements * _DTYPE_BYTES[self.dtype]


@dataclass(frozen=True)
class ParsedOp:
    op: str
    lineno: int
    operands: tuple[str, ...]
    result: str | None = None
    result_type: MemRefType | None = None
    attrs: dict[str, Any] = field(default_factory=dict)
    src_indices: tuple[str, ...] | None = None
    dst_indices: tuple[str, ...] | None = None


@dataclass(frozen=True)
class ParsedForLoop:
    lineno: int
    iv: str
    start: int
    stop: int
    step: int
    body: tuple[ParsedOp | ParsedForLoop, ...]


@dataclass(frozen=True)
class ParsedKernel:
    kernel_name: str
    args: tuple[tuple[str, MemRefType], ...]
    body: tuple[ParsedOp | ParsedForLoop, ...]


def _strip_comment(line: str) -> str:
    in_str = False
    for idx in range(len(line)):
        ch = line[idx]
        if ch == '"':
            in_str = not in_str
        elif not in_str and ch == "/" and idx + 1 < len(line) and line[idx + 1] == "/":
            return line[:idx].strip()
    return line.strip()


def _parse_memref(text: str, lineno: int, *, default_space: str = "hbm") -> MemRefType:
    m = _MEMREF_RE.fullmatch(text.strip())
    if not m:
        raise MosaicValidationError(f"line {lineno}: malformed memref type {text!r}")
    dims_raw, dtype, space_raw = m.group(1), m.group(2), m.group(3)
    if not dims_raw.endswith("x"):
        raise MosaicValidationError(f"line {lineno}: malformed memref dimensions in {text!r}")
    dim_parts = dims_raw[:-1].split("x")
    try:
        shape = tuple(int(p) for p in dim_parts)
    except ValueError as exc:
        raise MosaicValidationError(f"line {lineno}: invalid memref shape in {text!r}") from exc
    if not shape or any(d <= 0 for d in shape):
        raise MosaicValidationError(f"line {lineno}: memref dimensions must be positive in {text!r}")
    if space_raw == "#tpu.vmem":
        space = "vmem"
    elif space_raw == "#tpu.hbm":
        space = "hbm"
    else:
        space = default_space
    return MemRefType(shape=shape, dtype=dtype, space=space)


def _split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth_angle = 0
    depth_paren = 0
    depth_bracket = 0
    in_str = False
    for ch in text:
        if ch == '"':
            in_str = not in_str
            cur.append(ch)
        elif in_str:
            cur.append(ch)
        elif ch == "<":
            depth_angle += 1
            cur.append(ch)
        elif ch == ">":
            depth_angle -= 1
            cur.append(ch)
        elif ch == "(":
            depth_paren += 1
            cur.append(ch)
        elif ch == ")":
            depth_paren -= 1
            cur.append(ch)
        elif ch == "[":
            depth_bracket += 1
            cur.append(ch)
        elif ch == "]":
            depth_bracket -= 1
            cur.append(ch)
        elif ch == "," and depth_angle == 0 and depth_paren == 0 and depth_bracket == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_attr_value(raw: str, lineno: int) -> Any:
    val = raw.strip()
    if val == "true":
        return True
    if val == "false":
        return False
    if val.startswith('"') and val.endswith('"') and len(val) >= 2:
        return val[1:-1]
    if val.startswith("fastmath<") and val.endswith(">"):
        inner = val[len("fastmath<"):-1].strip()
        if inner != "none":
            raise MosaicValidationError(
                f"line {lineno}: forbidden fastmath flag {val!r}; only fastmath<none> or absent is allowed"
            )
        return val
    # Allow simple comparison expression for accumulate = (%iv > 0)
    if val.startswith("(") and val.endswith(")"):
        return val
    if re.fullmatch(r"-?\d+", val):
        return int(val)
    if re.fullmatch(r"-?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?", val):
        fval = float(val)
        if not math.isfinite(fval):
            raise MosaicValidationError(f"line {lineno}: non-finite float attribute {val!r} is forbidden")
        return fval
    raise MosaicValidationError(f"line {lineno}: unsupported attribute value {val!r}")


def _parse_attrs(text: str | None, lineno: int) -> dict[str, Any]:
    if text is None or not text.strip():
        return {}
    attrs: dict[str, Any] = {}
    for item in _split_top_level_commas(text):
        if "=" not in item:
            # Handle bare fastmath<...> attribute if present
            if item.startswith("fastmath<"):
                _parse_attr_value(item, lineno)
                continue
            raise MosaicValidationError(f"line {lineno}: malformed attribute {item!r}")
        key, val = item.split("=", 1)
        key = key.strip()
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", key):
            raise MosaicValidationError(f"line {lineno}: invalid attribute name {key!r}")
        if key in attrs:
            raise MosaicValidationError(f"line {lineno}: duplicate attribute {key!r}")
        attrs[key] = _parse_attr_value(val, lineno)
    return attrs


def _parse_indices(raw: str | None, lineno: int) -> tuple[str, ...] | None:
    if raw is None:
        return None
    parts = [p.strip() for p in raw.split(",")]
    if not parts or len(parts) > 2 or any(not p for p in parts):
        raise MosaicValidationError(f"line {lineno}: malformed DMA index list {raw!r}")
    for p in parts:
        if not re.fullmatch(r"(?:%[A-Za-z_][A-Za-z0-9_]*|-?\d+)(?:\s*[+-]\s*\d+)?", p):
            raise MosaicValidationError(f"line {lineno}: unsupported DMA index expression {p!r}")
    return tuple(parts)


def _check_fastmath_global(code: str) -> None:
    for lineno, raw_line in enumerate(code.splitlines(), 1):
        line = _strip_comment(raw_line)
        for m in _FASTMATH_RE.finditer(line):
            flag = m.group(1).strip()
            if flag != "none":
                raise MosaicValidationError(
                    f"line {lineno}: forbidden fastmath<{flag}> flag; only fastmath<none> or absent is allowed"
                )


def _parse_block(lines: list[tuple[int, str]], pos: int) -> tuple[tuple[ParsedOp | ParsedForLoop, ...], int]:
    stmts: list[ParsedOp | ParsedForLoop] = []
    while pos < len(lines):
        lineno, line = lines[pos]
        if line == "}":
            return tuple(stmts), pos + 1

        m = _FOR_OPEN_RE.fullmatch(line)
        if m:
            iv, start, stop, step = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
            if start < 0:
                raise MosaicValidationError(f"line {lineno}: scf.for start must be non-negative, got {start}")
            if step <= 0:
                raise MosaicValidationError(f"line {lineno}: scf.for step must be positive, got {step}")
            if stop < start:
                raise MosaicValidationError(f"line {lineno}: scf.for stop ({stop}) < start ({start})")
            body, pos = _parse_block(lines, pos + 1)
            stmts.append(ParsedForLoop(lineno=lineno, iv=iv, start=start, stop=stop, step=step, body=body))
            continue

        m = _VMEM_ALLOC_RE.fullmatch(line)
        if m:
            res, attr_str, ty_str = m.group(1), m.group(2), m.group(3)
            attrs = _parse_attrs(attr_str, lineno)
            mtype = _parse_memref(ty_str, lineno, default_space="vmem")
            if mtype.space != "vmem":
                raise MosaicValidationError(f"line {lineno}: tpu.vmem_alloc must produce #tpu.vmem memref")
            stmts.append(ParsedOp(op="tpu.vmem_alloc", lineno=lineno, operands=(), result=res, result_type=mtype, attrs=attrs))
            pos += 1
            continue

        m = _VMEM_ZERO_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(op="tpu.vmem_zero", lineno=lineno, operands=(m.group(1),)))
            pos += 1
            continue

        m = _ENQUEUE_DMA_RE.fullmatch(line)
        if m:
            src, src_idx, dst, dst_idx, attr_str = m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)
            stmts.append(ParsedOp(
                op="tpu.enqueue_dma",
                lineno=lineno,
                operands=(src, dst),
                attrs=_parse_attrs(attr_str, lineno),
                src_indices=_parse_indices(src_idx, lineno),
                dst_indices=_parse_indices(dst_idx, lineno),
            ))
            pos += 1
            continue

        m = _WAIT_DMA_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(op="tpu.wait_dma", lineno=lineno, operands=(), attrs=_parse_attrs(m.group(1), lineno)))
            pos += 1
            continue

        m = _MATMUL_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.matmul",
                lineno=lineno,
                operands=(m.group(1), m.group(2), m.group(3)),
                attrs=_parse_attrs(m.group(4), lineno),
            ))
            pos += 1
            continue

        m = _XLU_TRANSPOSE_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.xlu_transpose",
                lineno=lineno,
                operands=(m.group(1), m.group(2)),
                attrs=_parse_attrs(m.group(3), lineno),
            ))
            pos += 1
            continue

        m = _VPU_REDUCE_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.vpu_reduce",
                lineno=lineno,
                operands=(m.group(1), m.group(2)),
                attrs=_parse_attrs(m.group(3), lineno),
            ))
            pos += 1
            continue

        m = _VPU_UNARY_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.vpu_unary",
                lineno=lineno,
                operands=(m.group(1), m.group(2)),
                attrs=_parse_attrs(m.group(3), lineno),
            ))
            pos += 1
            continue

        m = _VPU_BINARY_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.vpu_binary",
                lineno=lineno,
                operands=(m.group(1), m.group(2), m.group(3)),
                attrs=_parse_attrs(m.group(4), lineno),
            ))
            pos += 1
            continue

        m = _VPU_SCALAR_TWO_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.vpu_scalar",
                lineno=lineno,
                operands=(m.group(1), m.group(2)),
                attrs=_parse_attrs(m.group(3), lineno),
            ))
            pos += 1
            continue

        m = _VPU_SCALAR_ONE_RE.fullmatch(line)
        if m:
            stmts.append(ParsedOp(
                op="tpu.vpu_scalar",
                lineno=lineno,
                operands=(m.group(1),),
                attrs=_parse_attrs(m.group(2), lineno),
            ))
            pos += 1
            continue

        if _RETURN_RE.fullmatch(line):
            stmts.append(ParsedOp(op="return", lineno=lineno, operands=()))
            pos += 1
            continue

        raise MosaicValidationError(f"line {lineno}: unknown or disallowed Mosaic MLIR statement: {line!r}")

    raise MosaicValidationError("unexpected end of file: missing closing '}'")


def parse_mosaic_mlir(code: str) -> ParsedKernel:
    """Parse deterministic Mosaic MLIR text into a structured ``ParsedKernel`` (fail-closed)."""
    if not isinstance(code, str) or not code.strip():
        raise MosaicValidationError("Mosaic MLIR source is empty")

    _check_fastmath_global(code)

    lines: list[tuple[int, str]] = []
    for lineno, raw_line in enumerate(code.splitlines(), 1):
        cleaned = _strip_comment(raw_line)
        if cleaned:
            lines.append((lineno, cleaned))

    if not lines:
        raise MosaicValidationError("Mosaic MLIR source contains no statements")

    pos = 0
    lineno, line = lines[pos]
    m_mod = _MODULE_OPEN_RE.fullmatch(line)
    if not m_mod:
        raise MosaicValidationError(f"line {lineno}: expected 'module {{', got {line!r}")
    if m_mod.group(1):
        _parse_attrs(m_mod.group(1), lineno)
    pos += 1

    if pos >= len(lines):
        raise MosaicValidationError("empty module: expected 'func.func'")

    lineno, line = lines[pos]
    m_fn = _FUNC_OPEN_RE.fullmatch(line)
    if not m_fn:
        raise MosaicValidationError(f"line {lineno}: expected 'func.func @name(...) {{', got {line!r}")
    kernel_name = m_fn.group(1)
    raw_args = m_fn.group(2).strip()
    if m_fn.group(3):
        _parse_attrs(m_fn.group(3), lineno)

    args: list[tuple[str, MemRefType]] = []
    seen_args: set[str] = set()
    if raw_args:
        for arg_item in _split_top_level_commas(raw_args):
            if ":" not in arg_item:
                raise MosaicValidationError(f"line {lineno}: malformed function argument {arg_item!r}")
            arg_name, arg_type_str = arg_item.split(":", 1)
            arg_name = arg_name.strip()
            if not _IDENT_RE.fullmatch(arg_name):
                raise MosaicValidationError(f"line {lineno}: invalid argument identifier {arg_name!r}")
            if arg_name in seen_args:
                raise MosaicValidationError(f"line {lineno}: duplicate argument {arg_name!r}")
            seen_args.add(arg_name)
            mtype = _parse_memref(arg_type_str, lineno, default_space="hbm")
            if mtype.space != "hbm":
                raise MosaicValidationError(f"line {lineno}: kernel arguments must live in HBM, got {arg_type_str!r}")
            args.append((arg_name, mtype))

    body, pos = _parse_block(lines, pos + 1)

    if pos >= len(lines) or lines[pos][1] != "}":
        extra = lines[pos][1] if pos < len(lines) else "<EOF>"
        raise MosaicValidationError(f"expected module closing '}}', got {extra!r}")
    pos += 1
    if pos != len(lines):
        raise MosaicValidationError(
            f"line {lines[pos][0]}: unexpected trailing content after module: {lines[pos][1]!r}"
        )

    return ParsedKernel(kernel_name=kernel_name, args=tuple(args), body=body)


def validate_mosaic_mlir(
    code: str,
    *,
    tpu_arch: str = "tpu_v5e",
    manifest: dict[str, Any] | str | None = None,
) -> dict[str, Any]:
    """Validate deterministic Mosaic MLIR for ``tpu_v5e`` or ``tpu_v6e`` (fail-closed).

    Returns structured metadata:
    ``kernel_name``, ``tpu_arch``, ``vmem_allocations``, ``dma_sems_used``,
    ``mxu_ops``, ``sha256``.
    When ``manifest`` is provided, also runs ``verify_mosaic_dma_manifest``.
    """
    if tpu_arch not in _ARCH_LIMITS:
        raise MosaicValidationError(f"unsupported tpu_arch {tpu_arch!r}; expected one of {sorted(_ARCH_LIMITS)}")
    limits = _ARCH_LIMITS[tpu_arch]
    vmem_limit = limits["vmem_bytes"]
    vmem_align = limits["vmem_align"]
    mxu_dim = limits["mxu_dim"]
    dma_sems_max = limits["dma_sems"]

    parsed = parse_mosaic_mlir(code)
    buffers: dict[str, MemRefType] = {name: mtype for name, mtype in parsed.args}
    vmem_allocations: list[dict[str, Any]] = []
    intervals: list[tuple[int, int, str]] = []
    dma_sems_used: set[int] = set()
    # sem_id -> set of VMEM buffer names currently in flight on that semaphore
    in_flight: dict[int, set[str]] = {}
    mxu_ops: list[dict[str, Any]] = []
    # iv -> (start, stop, step)
    loop_ivs: dict[str, tuple[int, int, int]] = {}
    saw_return = False

    def _require_buffer(name: str, lineno: int, *, space: str | None = None) -> MemRefType:
        if name not in buffers:
            raise MosaicValidationError(f"line {lineno}: undefined buffer {name!r}")
        mtype = buffers[name]
        if space is not None and mtype.space != space:
            raise MosaicValidationError(f"line {lineno}: expected {space} buffer for {name!r}, got {mtype.space}")
        return mtype

    def _require_not_in_flight(name: str, lineno: int) -> None:
        for sem_id, bufs in in_flight.items():
            if name in bufs:
                raise MosaicValidationError(
                    f"line {lineno}: VMEM buffer {name!r} is in flight on DMA semaphore {sem_id}; "
                    f"insert tpu.wait_dma {{sem = {sem_id}}} before use"
                )

    def _parse_index_expr(expr: str, lineno: int) -> tuple[str | None, int]:
        """Parse an index expression into ``(iv_name_or_None, const_offset)``."""
        m = re.fullmatch(r"(%[A-Za-z_][A-Za-z0-9_]*|-?\d+)(?:\s*([+-])\s*(\d+))?", expr.strip())
        if not m:
            raise MosaicValidationError(f"line {lineno}: unsupported DMA index expression {expr!r}")
        base_tok, sign, delta_tok = m.group(1), m.group(2), m.group(3)
        delta = 0
        if sign is not None and delta_tok is not None:
            delta = int(delta_tok) if sign == "+" else -int(delta_tok)
        if base_tok.startswith("%"):
            if base_tok not in loop_ivs:
                raise MosaicValidationError(f"line {lineno}: undefined loop variable {base_tok!r} in DMA index")
            return (base_tok, delta)
        return (None, int(base_tok) + delta)

    def _validate_dma_operand_bounds(
        buf_name: str,
        buf_ty: MemRefType,
        indices: tuple[str, ...] | None,
        *,
        rows: int | None,
        cols: int | None,
        lineno: int,
    ) -> None:
        rank = len(buf_ty.shape)
        if indices is not None and len(indices) != rank:
            raise MosaicValidationError(
                f"line {lineno}: DMA index arity ({len(indices)}) does not match "
                f"rank {rank} of {buf_name!r} (shape {buf_ty.shape})"
            )

        dim_reqs: list[tuple[int, str, int | None]] = [(0, "rows", rows)]
        if rank == 2:
            dim_reqs.append((1, "cols", cols))

        for axis, dim_label, req in dim_reqs:
            dim_size = buf_ty.shape[axis]
            if indices is None:
                iv_name, const_off = (None, 0)
            else:
                iv_name, const_off = _parse_index_expr(indices[axis], lineno)

            if iv_name is None:
                if const_off < 0 or const_off >= dim_size:
                    raise MosaicValidationError(
                        f"line {lineno}: DMA {buf_name!r} constant index {const_off} out of bounds "
                        f"for dim {axis} size {dim_size}"
                    )
                if req is not None and const_off + req > dim_size:
                    raise MosaicValidationError(
                        f"line {lineno}: DMA {dim_label}={req} at offset {const_off} exceeds "
                        f"{buf_name!r} dim {axis} size {dim_size}"
                    )
            else:
                start, stop, step = loop_ivs[iv_name]
                if buf_ty.space == "vmem":
                    if req is not None and req > dim_size:
                        raise MosaicValidationError(
                            f"line {lineno}: DMA {dim_label}={req} exceeds VMEM buffer "
                            f"{buf_name!r} dim {axis} size {dim_size}"
                        )
                    if start < stop:
                        first_off = start + const_off
                        last_iv = start + ((stop - start - 1) // step) * step
                        last_off = last_iv + const_off
                        eff_req = req if req is not None else 1
                        if first_off < 0 or last_off + eff_req > dim_size:
                            raise MosaicValidationError(
                                f"line {lineno}: DMA loop index {indices[axis]!r} with {dim_label}={req} "
                                f"out of VMEM bounds for {buf_name!r} dim {axis} size {dim_size}"
                            )
                else:
                    # HBM loop-indexed DMA (M-2.1):
                    # 1. Transfer size may never exceed the loop step.
                    if req is not None and req > step:
                        raise MosaicValidationError(
                            f"line {lineno}: DMA {dim_label}={req} exceeds loop step {step} "
                            f"for HBM buffer {buf_name!r} dim {axis}"
                        )
                    if start < stop:
                        first_off = start + const_off
                        last_iv = start + ((stop - start - 1) // step) * step
                        last_off = last_iv + const_off
                        if first_off < 0 or last_off >= dim_size:
                            raise MosaicValidationError(
                                f"line {lineno}: DMA loop index {indices[axis]!r} reaches out-of-bounds "
                                f"offset [{first_off}, {last_off}] for {buf_name!r} dim {axis} size {dim_size}"
                            )
                        # Zero-based tile-aligned ragged padding is only valid when start == 0
                        # and const_off == 0; any shifted or non-zero-based loop access must fit
                        # strictly within dim_size.
                        if req is not None and last_off + req > dim_size:
                            if not (start == 0 and const_off == 0):
                                raise MosaicValidationError(
                                    f"line {lineno}: DMA loop index {indices[axis]!r} with {dim_label}={req} "
                                    f"reaches offset {last_off + req} > {buf_name!r} dim {axis} size {dim_size}"
                                )

    def _validate_vpu_slice_attrs(
        op_label: str,
        attrs: dict[str, Any],
        shape: tuple[int, ...],
        lineno: int,
    ) -> None:
        if "rows" in attrs:
            r = attrs["rows"]
            if type(r) is not int or not (1 <= r <= shape[0]):
                raise MosaicValidationError(
                    f"line {lineno}: {op_label} rows={r!r} out of bounds 1..{shape[0]}"
                )
        if "cols" in attrs:
            if len(shape) < 2:
                raise MosaicValidationError(
                    f"line {lineno}: {op_label} 'cols' attribute is invalid for 1D memref {shape}"
                )
            c = attrs["cols"]
            if type(c) is not int or not (1 <= c <= shape[1]):
                raise MosaicValidationError(
                    f"line {lineno}: {op_label} cols={c!r} out of bounds 1..{shape[1]}"
                )

    def _validate_stmts(stmts: tuple[ParsedOp | ParsedForLoop, ...], *, top_level: bool) -> None:
        nonlocal saw_return
        for idx, stmt in enumerate(stmts):
            if saw_return:
                raise MosaicValidationError(f"line {stmt.lineno}: unreachable statement after 'return'")

            if isinstance(stmt, ParsedForLoop):
                if stmt.iv in loop_ivs or stmt.iv in buffers:
                    raise MosaicValidationError(f"line {stmt.lineno}: loop variable {stmt.iv!r} shadows existing name")
                if in_flight:
                    raise MosaicValidationError(
                        f"line {stmt.lineno}: DMA semaphores {sorted(in_flight)} still in flight entering scf.for"
                    )
                loop_ivs[stmt.iv] = (stmt.start, stmt.stop, stmt.step)
                _validate_stmts(stmt.body, top_level=False)
                del loop_ivs[stmt.iv]
                if in_flight:
                    raise MosaicValidationError(
                        f"line {stmt.lineno}: DMA semaphores {sorted(in_flight)} still in flight at end of scf.for"
                    )
                continue

            op = stmt.op
            ln = stmt.lineno
            attrs = stmt.attrs

            if op == "tpu.vmem_alloc":
                if not top_level:
                    raise MosaicValidationError(f"line {ln}: tpu.vmem_alloc must be at function top level")
                assert stmt.result is not None and stmt.result_type is not None
                if stmt.result in buffers or stmt.result in loop_ivs:
                    raise MosaicValidationError(f"line {ln}: duplicate buffer name {stmt.result!r}")
                extra_keys = set(attrs) - {"byte_offset", "byte_len"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.vmem_alloc attributes {sorted(extra_keys)}")
                if "byte_offset" not in attrs or "byte_len" not in attrs:
                    raise MosaicValidationError(f"line {ln}: tpu.vmem_alloc requires explicit byte_offset and byte_len")
                offset = attrs["byte_offset"]
                length = attrs["byte_len"]
                if type(offset) is not int or type(length) is not int:
                    raise MosaicValidationError(f"line {ln}: byte_offset and byte_len must be integer constants")
                if offset < 0 or length <= 0:
                    raise MosaicValidationError(f"line {ln}: invalid VMEM range offset={offset}, len={length}")
                if offset % vmem_align != 0 or length % vmem_align != 0:
                    raise MosaicValidationError(
                        f"line {ln}: VMEM byte_offset ({offset}) and byte_len ({length}) must be multiples of {vmem_align}"
                    )
                end = offset + length
                if end > vmem_limit:
                    raise MosaicValidationError(
                        f"line {ln}: VMEM allocation [{offset}, {end}) exceeds {tpu_arch} capacity ({vmem_limit} bytes)"
                    )
                if length < stmt.result_type.num_bytes:
                    raise MosaicValidationError(
                        f"line {ln}: VMEM byte_len ({length}) smaller than memref size ({stmt.result_type.num_bytes} bytes)"
                    )
                for prev_start, prev_end, prev_name in intervals:
                    if offset < prev_end and prev_start < end:
                        raise MosaicValidationError(
                            f"line {ln}: VMEM allocation {stmt.result} [{offset}, {end}) overlaps "
                            f"{prev_name} [{prev_start}, {prev_end})"
                        )
                intervals.append((offset, end, stmt.result))
                buffers[stmt.result] = stmt.result_type
                vmem_allocations.append({
                    "name": stmt.result,
                    "byte_offset": offset,
                    "byte_len": length,
                    "shape": list(stmt.result_type.shape),
                    "dtype": stmt.result_type.dtype,
                })

            elif op == "tpu.vmem_zero":
                buf = stmt.operands[0]
                _require_buffer(buf, ln, space="vmem")
                _require_not_in_flight(buf, ln)

            elif op == "tpu.enqueue_dma":
                src, dst = stmt.operands
                if src == dst:
                    raise MosaicValidationError(f"line {ln}: self-DMA ({src!r} -> {dst!r}) is not supported")
                src_ty = _require_buffer(src, ln)
                dst_ty = _require_buffer(dst, ln)
                if src_ty.space == "hbm" and dst_ty.space == "hbm":
                    raise MosaicValidationError(f"line {ln}: HBM-to-HBM DMA is not supported")
                if src_ty.dtype != dst_ty.dtype:
                    raise MosaicValidationError(
                        f"line {ln}: DMA dtype mismatch ({src_ty.dtype} vs {dst_ty.dtype})"
                    )
                if len(src_ty.shape) != len(dst_ty.shape) or len(src_ty.shape) not in (1, 2):
                    raise MosaicValidationError(
                        f"line {ln}: DMA requires matching 1D or 2D memref ranks, "
                        f"got {src_ty.shape} -> {dst_ty.shape}"
                    )
                extra_keys = set(attrs) - {"sem", "rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.enqueue_dma attributes {sorted(extra_keys)}")
                if "sem" not in attrs or type(attrs["sem"]) is not int:
                    raise MosaicValidationError(f"line {ln}: tpu.enqueue_dma requires integer 'sem'")
                sem = attrs["sem"]
                if not (0 <= sem < dma_sems_max):
                    raise MosaicValidationError(f"line {ln}: DMA semaphore {sem} out of range 0..{dma_sems_max - 1}")
                if sem in in_flight:
                    raise MosaicValidationError(
                        f"line {ln}: DMA semaphore {sem} is already in flight; wait_dma required before reuse"
                    )
                if "rows" not in attrs or type(attrs["rows"]) is not int or attrs["rows"] <= 0:
                    raise MosaicValidationError(f"line {ln}: tpu.enqueue_dma requires positive integer 'rows'")
                if len(src_ty.shape) == 1:
                    if "cols" in attrs:
                        raise MosaicValidationError(f"line {ln}: 1D DMA cannot specify 'cols'")
                    dma_cols: int | None = None
                else:
                    if "cols" not in attrs or type(attrs["cols"]) is not int or attrs["cols"] <= 0:
                        raise MosaicValidationError(f"line {ln}: 2D tpu.enqueue_dma requires positive integer 'cols'")
                    dma_cols = attrs["cols"]
                dma_rows: int = attrs["rows"]
                _validate_dma_operand_bounds(
                    src, src_ty, stmt.src_indices, rows=dma_rows, cols=dma_cols, lineno=ln
                )
                _validate_dma_operand_bounds(
                    dst, dst_ty, stmt.dst_indices, rows=dma_rows, cols=dma_cols, lineno=ln
                )
                vmem_bufs: set[str] = set()
                if src_ty.space == "vmem":
                    _require_not_in_flight(src, ln)
                    vmem_bufs.add(src)
                if dst_ty.space == "vmem":
                    _require_not_in_flight(dst, ln)
                    vmem_bufs.add(dst)
                in_flight[sem] = vmem_bufs
                dma_sems_used.add(sem)

            elif op == "tpu.wait_dma":
                extra_keys = set(attrs) - {"sem"}
                if extra_keys or "sem" not in attrs or type(attrs["sem"]) is not int:
                    raise MosaicValidationError(f"line {ln}: tpu.wait_dma requires integer attribute 'sem'")
                sem = attrs["sem"]
                if not (0 <= sem < dma_sems_max):
                    raise MosaicValidationError(f"line {ln}: DMA semaphore {sem} out of range 0..{dma_sems_max - 1}")
                if sem not in in_flight:
                    raise MosaicValidationError(f"line {ln}: tpu.wait_dma on idle semaphore {sem}")
                del in_flight[sem]

            elif op == "tpu.matmul":
                lhs, rhs, acc = stmt.operands
                lhs_ty = _require_buffer(lhs, ln, space="vmem")
                rhs_ty = _require_buffer(rhs, ln, space="vmem")
                acc_ty = _require_buffer(acc, ln, space="vmem")
                _require_not_in_flight(lhs, ln)
                _require_not_in_flight(rhs, ln)
                _require_not_in_flight(acc, ln)
                extra_keys = set(attrs) - {"m", "n", "k", "accumulate"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.matmul attributes {sorted(extra_keys)}")
                for key in ("m", "n", "k"):
                    if key not in attrs or type(attrs[key]) is not int:
                        raise MosaicValidationError(f"line {ln}: tpu.matmul requires integer attribute {key!r}")
                m_dim, n_dim, k_dim = attrs["m"], attrs["n"], attrs["k"]
                if not (1 <= m_dim <= mxu_dim and 1 <= n_dim <= mxu_dim and 1 <= k_dim <= mxu_dim):
                    raise MosaicValidationError(
                        f"line {ln}: tpu.matmul tile ({m_dim}, {n_dim}, {k_dim}) exceeds "
                        f"{tpu_arch} MXU limit ({mxu_dim})"
                    )
                acc_flag = attrs.get("accumulate", False)
                if not isinstance(acc_flag, (bool, str)):
                    raise MosaicValidationError(f"line {ln}: invalid accumulate attribute {acc_flag!r}")
                if isinstance(acc_flag, str):
                    m_cmp = re.fullmatch(r"\(\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*>\s*(-?\d+)\s*\)", acc_flag)
                    if not m_cmp or m_cmp.group(1) not in loop_ivs:
                        raise MosaicValidationError(f"line {ln}: invalid accumulate expression {acc_flag!r}")
                if lhs_ty.dtype != "bf16" or rhs_ty.dtype != "bf16" or acc_ty.dtype != "f32":
                    raise MosaicValidationError(
                        f"line {ln}: tpu.matmul requires bf16 lhs/rhs and f32 acc, "
                        f"got ({lhs_ty.dtype}, {rhs_ty.dtype}, {acc_ty.dtype})"
                    )
                if len(lhs_ty.shape) != 2 or len(rhs_ty.shape) != 2 or len(acc_ty.shape) != 2:
                    raise MosaicValidationError(f"line {ln}: tpu.matmul operands must be 2D memrefs")
                if lhs_ty.shape[0] < m_dim or lhs_ty.shape[1] < k_dim:
                    raise MosaicValidationError(f"line {ln}: lhs shape {lhs_ty.shape} too small for ({m_dim}, {k_dim})")
                if rhs_ty.shape[0] < k_dim or rhs_ty.shape[1] < n_dim:
                    raise MosaicValidationError(f"line {ln}: rhs shape {rhs_ty.shape} too small for ({k_dim}, {n_dim})")
                if acc_ty.shape[0] < m_dim or acc_ty.shape[1] < n_dim:
                    raise MosaicValidationError(f"line {ln}: acc shape {acc_ty.shape} too small for ({m_dim}, {n_dim})")
                mxu_ops.append({"lineno": ln, "m": m_dim, "n": n_dim, "k": k_dim, "accumulate": acc_flag})

            elif op == "tpu.xlu_transpose":
                src, dst = stmt.operands
                src_ty = _require_buffer(src, ln, space="vmem")
                dst_ty = _require_buffer(dst, ln, space="vmem")
                _require_not_in_flight(src, ln)
                _require_not_in_flight(dst, ln)
                if src_ty.dtype != dst_ty.dtype:
                    raise MosaicValidationError(f"line {ln}: tpu.xlu_transpose dtype mismatch")
                if len(src_ty.shape) != 2 or len(dst_ty.shape) != 2:
                    raise MosaicValidationError(f"line {ln}: tpu.xlu_transpose requires 2D memrefs")
                extra_keys = set(attrs) - {"rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.xlu_transpose attributes {sorted(extra_keys)}")
                rows = attrs.get("rows", src_ty.shape[0])
                cols = attrs.get("cols", src_ty.shape[1])
                if type(rows) is not int or type(cols) is not int or rows <= 0 or cols <= 0:
                    raise MosaicValidationError(f"line {ln}: invalid xlu_transpose dimensions")
                if src_ty.shape[0] < rows or src_ty.shape[1] < cols or dst_ty.shape[0] < cols or dst_ty.shape[1] < rows:
                    raise MosaicValidationError(f"line {ln}: xlu_transpose buffer shape mismatch")

            elif op == "tpu.vpu_reduce":
                src, dst = stmt.operands
                src_ty = _require_buffer(src, ln, space="vmem")
                dst_ty = _require_buffer(dst, ln, space="vmem")
                _require_not_in_flight(src, ln)
                _require_not_in_flight(dst, ln)
                extra_keys = set(attrs) - {"op", "axis", "rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.vpu_reduce attributes {sorted(extra_keys)}")
                rop = attrs.get("op")
                if rop not in _VALID_REDUCE_OPS:
                    raise MosaicValidationError(f"line {ln}: invalid vpu_reduce op {rop!r}")
                axis = attrs.get("axis", 1)
                if type(axis) is not int or axis not in (0, 1):
                    raise MosaicValidationError(f"line {ln}: invalid vpu_reduce axis {axis!r}")
                if src_ty.dtype != dst_ty.dtype:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_reduce dtype mismatch ({src_ty.dtype} vs {dst_ty.dtype})"
                    )
                if len(src_ty.shape) == 1:
                    if axis != 0:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_reduce axis={axis} invalid for 1D src {src_ty.shape}"
                        )
                    if dst_ty.shape != (1,):
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_reduce shape mismatch: 1D src {src_ty.shape} "
                            f"reduces to (1,), got dst {dst_ty.shape}"
                        )
                elif len(src_ty.shape) == 2:
                    expected_2d = (src_ty.shape[0], 1) if axis == 1 else (1, src_ty.shape[1])
                    expected_1d = (src_ty.shape[0],) if axis == 1 else (src_ty.shape[1],)
                    if dst_ty.shape not in (expected_2d, expected_1d):
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_reduce shape mismatch for src {src_ty.shape} "
                            f"axis={axis}: expected {expected_2d} or {expected_1d}, got {dst_ty.shape}"
                        )
                else:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_reduce requires 1D or 2D src memref, got {src_ty.shape}"
                    )
                _validate_vpu_slice_attrs("tpu.vpu_reduce", attrs, src_ty.shape, ln)

            elif op == "tpu.vpu_unary":
                src, dst = stmt.operands
                src_ty = _require_buffer(src, ln, space="vmem")
                dst_ty = _require_buffer(dst, ln, space="vmem")
                _require_not_in_flight(src, ln)
                _require_not_in_flight(dst, ln)
                extra_keys = set(attrs) - {"op", "domain_lo", "domain_hi", "rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.vpu_unary attributes {sorted(extra_keys)}")
                uop = attrs.get("op")
                if uop not in _VALID_UNARY_OPS:
                    raise MosaicValidationError(f"line {ln}: invalid vpu_unary op {uop!r}")
                if uop == "copy":
                    if len(src_ty.shape) != len(dst_ty.shape) or any(
                        sd != dd and sd != 1 for sd, dd in zip(src_ty.shape, dst_ty.shape)
                    ):
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_unary op='copy' shape mismatch "
                            f"({src_ty.shape} cannot broadcast to {dst_ty.shape})"
                        )
                elif src_ty.shape != dst_ty.shape:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_unary shape mismatch ({src_ty.shape} vs {dst_ty.shape})"
                    )
                if uop == "cast_bf16":
                    if src_ty.dtype != "f32" or dst_ty.dtype != "bf16":
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_unary op='cast_bf16' requires f32 -> bf16, "
                            f"got {src_ty.dtype} -> {dst_ty.dtype}"
                        )
                elif uop == "cast_f32":
                    if src_ty.dtype != "bf16" or dst_ty.dtype != "f32":
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_unary op='cast_f32' requires bf16 -> f32, "
                            f"got {src_ty.dtype} -> {dst_ty.dtype}"
                        )
                elif src_ty.dtype != dst_ty.dtype:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_unary op={uop!r} dtype mismatch "
                        f"({src_ty.dtype} vs {dst_ty.dtype})"
                    )
                if uop in _FLOAT_ONLY_UNARY_OPS and src_ty.dtype not in _FLOAT_DTYPES:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_unary op={uop!r} requires floating-point dtype "
                        f"(bf16/f32), got {src_ty.dtype!r}"
                    )
                has_lo = "domain_lo" in attrs
                has_hi = "domain_hi" in attrs
                if has_lo != has_hi:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_unary requires domain_lo and domain_hi to be specified together"
                    )
                for dom_key in ("domain_lo", "domain_hi"):
                    if dom_key in attrs:
                        dval = attrs[dom_key]
                        if (
                            not isinstance(dval, (int, float))
                            or isinstance(dval, bool)
                            or not math.isfinite(float(dval))
                        ):
                            raise MosaicValidationError(
                                f"line {ln}: tpu.vpu_unary {dom_key} must be a finite number, got {dval!r}"
                            )
                if has_lo and has_hi:
                    if not (float(attrs["domain_lo"]) < float(attrs["domain_hi"])):
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_unary requires domain_lo < domain_hi, "
                            f"got [{attrs['domain_lo']}, {attrs['domain_hi']}]"
                        )
                _validate_vpu_slice_attrs("tpu.vpu_unary", attrs, dst_ty.shape, ln)

            elif op == "tpu.vpu_binary":
                lhs, rhs, dst = stmt.operands
                lhs_ty = _require_buffer(lhs, ln, space="vmem")
                rhs_ty = _require_buffer(rhs, ln, space="vmem")
                dst_ty = _require_buffer(dst, ln, space="vmem")
                _require_not_in_flight(lhs, ln)
                _require_not_in_flight(rhs, ln)
                _require_not_in_flight(dst, ln)
                extra_keys = set(attrs) - {"op", "rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.vpu_binary attributes {sorted(extra_keys)}")
                bop = attrs.get("op")
                if bop not in _VALID_BINARY_OPS:
                    raise MosaicValidationError(f"line {ln}: invalid vpu_binary op {bop!r}")
                if not (lhs_ty.dtype == rhs_ty.dtype == dst_ty.dtype):
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_binary dtype mismatch "
                        f"({lhs_ty.dtype}, {rhs_ty.dtype} -> {dst_ty.dtype})"
                    )
                if not (len(lhs_ty.shape) == len(rhs_ty.shape) == len(dst_ty.shape)):
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_binary rank mismatch "
                        f"({lhs_ty.shape}, {rhs_ty.shape} -> {dst_ty.shape})"
                    )
                bcast_shape: list[int] = []
                for ld, rd in zip(lhs_ty.shape, rhs_ty.shape):
                    if ld != rd and ld != 1 and rd != 1:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_binary incompatible operand shapes "
                            f"{lhs_ty.shape} and {rhs_ty.shape}"
                        )
                    bcast_shape.append(max(ld, rd))
                if tuple(bcast_shape) != dst_ty.shape:
                    raise MosaicValidationError(
                        f"line {ln}: tpu.vpu_binary output shape mismatch: broadcast of "
                        f"{lhs_ty.shape} and {rhs_ty.shape} is {tuple(bcast_shape)}, got dst {dst_ty.shape}"
                    )
                _validate_vpu_slice_attrs("tpu.vpu_binary", attrs, dst_ty.shape, ln)

            elif op == "tpu.vpu_scalar":
                for operand in stmt.operands:
                    _require_buffer(operand, ln, space="vmem")
                    _require_not_in_flight(operand, ln)
                extra_keys = set(attrs) - {"op", "value", "rows", "cols"}
                if extra_keys:
                    raise MosaicValidationError(f"line {ln}: unknown tpu.vpu_scalar attributes {sorted(extra_keys)}")
                sop = attrs.get("op")
                if sop not in _VALID_SCALAR_OPS:
                    raise MosaicValidationError(f"line {ln}: invalid vpu_scalar op {sop!r}")
                if (
                    "value" not in attrs
                    or not isinstance(attrs["value"], (int, float))
                    or isinstance(attrs["value"], bool)
                    or not math.isfinite(float(attrs["value"]))
                ):
                    raise MosaicValidationError(f"line {ln}: tpu.vpu_scalar requires finite numeric 'value'")
                if sop == "fill":
                    if len(stmt.operands) != 1:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_scalar op='fill' requires strictly 1 operand (%dst), "
                            f"got {len(stmt.operands)}"
                        )
                    dst_ty = _require_buffer(stmt.operands[0], ln, space="vmem")
                    _validate_vpu_slice_attrs("tpu.vpu_scalar", attrs, dst_ty.shape, ln)
                else:
                    if len(stmt.operands) != 2:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_scalar op={sop!r} requires strictly 2 operands (%src, %dst), "
                            f"got {len(stmt.operands)}"
                        )
                    src_ty = _require_buffer(stmt.operands[0], ln, space="vmem")
                    dst_ty = _require_buffer(stmt.operands[1], ln, space="vmem")
                    if src_ty.shape != dst_ty.shape:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_scalar op={sop!r} shape mismatch "
                            f"({src_ty.shape} vs {dst_ty.shape})"
                        )
                    if src_ty.dtype != dst_ty.dtype:
                        raise MosaicValidationError(
                            f"line {ln}: tpu.vpu_scalar op={sop!r} dtype mismatch "
                            f"({src_ty.dtype} vs {dst_ty.dtype})"
                        )
                    _validate_vpu_slice_attrs("tpu.vpu_scalar", attrs, dst_ty.shape, ln)

            elif op == "return":
                if not top_level:
                    raise MosaicValidationError(f"line {ln}: 'return' is not allowed inside scf.for")
                if in_flight:
                    raise MosaicValidationError(
                        f"line {ln}: DMA semaphores {sorted(in_flight)} still in flight at function return"
                    )
                saw_return = True

            else:
                raise MosaicValidationError(f"line {ln}: unsupported op {op!r}")

    _validate_stmts(parsed.body, top_level=True)
    if not saw_return:
        raise MosaicValidationError("function body must terminate with 'return'")

    digest = hashlib.sha256(code.encode("utf-8")).hexdigest()
    result: dict[str, Any] = {
        "kernel_name": parsed.kernel_name,
        "tpu_arch": tpu_arch,
        "vmem_allocations": vmem_allocations,
        "dma_sems_used": sorted(dma_sems_used),
        "mxu_ops": mxu_ops,
        "sha256": digest,
    }
    if manifest is not None:
        result["manifest_verification"] = _verify_mosaic_manifest_on_parsed(
            parsed,
            _load_mosaic_manifest(manifest),
            tpu_arch=tpu_arch,
        )
    return result


def _load_mosaic_manifest(manifest: dict[str, Any] | str) -> dict[str, Any]:
    if isinstance(manifest, str):
        try:
            loaded = json.loads(manifest)
        except json.JSONDecodeError as exc:
            raise MosaicValidationError(f"malformed Mosaic DMA manifest JSON: {exc}") from exc
    elif isinstance(manifest, dict):
        loaded = manifest
    else:
        raise MosaicValidationError(
            f"Mosaic DMA manifest must be a dict or JSON string, got {type(manifest).__name__}"
        )
    if not isinstance(loaded, dict):
        raise MosaicValidationError("Mosaic DMA manifest must decode to a JSON object")
    if loaded.get("schema") != "kcert.tpu-dma-manifest/v1":
        raise MosaicValidationError(
            f"unsupported Mosaic DMA manifest schema: {loaded.get('schema')!r}"
        )
    return loaded


def _verify_mosaic_manifest_on_parsed(
    parsed: ParsedKernel,
    manifest: dict[str, Any],
    *,
    tpu_arch: str,
) -> dict[str, Any]:
    if tpu_arch not in _ARCH_LIMITS:
        raise MosaicValidationError(f"unsupported tpu_arch {tpu_arch!r}")
    limits = _ARCH_LIMITS[tpu_arch]

    required_keys = (
        "kernel_name", "tpu_arch", "mxu_dim", "vmem_bytes_limit", "vmem_allocs", "ops",
    )
    for k in required_keys:
        if k not in manifest:
            raise MosaicValidationError(f"Mosaic DMA manifest missing required key {k!r}")

    if manifest["tpu_arch"] != tpu_arch:
        raise MosaicValidationError(
            f"Mosaic manifest tpu_arch mismatch: manifest={manifest['tpu_arch']!r}, expected={tpu_arch!r}"
        )
    if manifest["mxu_dim"] != limits["mxu_dim"]:
        raise MosaicValidationError(
            f"Mosaic manifest mxu_dim mismatch: manifest={manifest['mxu_dim']!r}, expected={limits['mxu_dim']!r}"
        )
    if manifest["vmem_bytes_limit"] != limits["vmem_bytes"]:
        raise MosaicValidationError(
            f"Mosaic manifest vmem_bytes_limit mismatch: manifest={manifest['vmem_bytes_limit']!r}, "
            f"expected={limits['vmem_bytes']!r}"
        )
    if parsed.kernel_name != manifest["kernel_name"]:
        raise MosaicValidationError(
            f"Mosaic kernel_name mismatch: MLIR={parsed.kernel_name!r}, manifest={manifest['kernel_name']!r}"
        )

    extracted_allocs: list[dict[str, Any]] = []
    extracted_ops: list[dict[str, Any]] = []

    def _walk(stmts: tuple[ParsedOp | ParsedForLoop, ...]) -> None:
        for stmt in stmts:
            if isinstance(stmt, ParsedForLoop):
                _walk(stmt.body)
                continue
            if stmt.op == "tpu.vmem_alloc":
                assert stmt.result is not None and stmt.result_type is not None
                extracted_allocs.append({
                    "name": stmt.result,
                    "byte_offset": stmt.attrs["byte_offset"],
                    "byte_len": stmt.attrs["byte_len"],
                    "shape": list(stmt.result_type.shape),
                    "dtype": stmt.result_type.dtype,
                })
            elif stmt.op == "tpu.vmem_zero":
                extracted_ops.append({
                    "kind": "vmem_zero",
                    "buf": stmt.operands[0],
                })
            elif stmt.op == "tpu.enqueue_dma":
                extracted_ops.append({
                    "kind": "enqueue_dma",
                    "sem": stmt.attrs["sem"],
                    "src": stmt.operands[0],
                    "dst": stmt.operands[1],
                    "rows": stmt.attrs.get("rows"),
                    "cols": stmt.attrs.get("cols"),
                })
            elif stmt.op == "tpu.wait_dma":
                extracted_ops.append({
                    "kind": "wait_dma",
                    "sem": stmt.attrs["sem"],
                })
            elif stmt.op == "tpu.matmul":
                extracted_ops.append({
                    "kind": "matmul",
                    "lhs": stmt.operands[0],
                    "rhs": stmt.operands[1],
                    "acc": stmt.operands[2],
                    "m": stmt.attrs["m"],
                    "n": stmt.attrs["n"],
                    "k": stmt.attrs["k"],
                    "accumulate": stmt.attrs.get("accumulate", False),
                })

    _walk(parsed.body)

    exp_allocs = manifest["vmem_allocs"]
    if len(extracted_allocs) != len(exp_allocs):
        raise MosaicValidationError(
            f"VMEM allocation count mismatch: MLIR has {len(extracted_allocs)}, manifest has {len(exp_allocs)}"
        )
    for idx, (ext, exp) in enumerate(zip(extracted_allocs, exp_allocs)):
        for field in ("name", "byte_offset", "byte_len", "shape", "dtype"):
            if ext[field] != exp.get(field):
                raise MosaicValidationError(
                    f"VMEM allocation #{idx} {field} mismatch: MLIR={ext[field]!r}, manifest={exp.get(field)!r}"
                )

    exp_ops = manifest["ops"]
    if extracted_ops != exp_ops:
        raise MosaicValidationError(
            f"Mosaic DMA/MXU op sequence mismatch: MLIR={extracted_ops!r}, manifest={exp_ops!r}"
        )

    return {
        "verified": True,
        "schema": "kcert.tpu-dma-manifest/v1",
        "kernel_name": parsed.kernel_name,
        "tpu_arch": tpu_arch,
        "vmem_allocs_checked": len(extracted_allocs),
        "ops_checked": len(extracted_ops),
    }


def verify_mosaic_dma_manifest(
    mlir_text: str,
    manifest: dict[str, Any] | str,
    *,
    tpu_arch: str = "tpu_v5e",
) -> dict[str, Any]:
    """Independently parse Mosaic MLIR and fail-closed verify VMEM allocations,
    vmem_zero, async DMA semaphore pairing/ordering, and MXU matmuls against ``manifest``."""
    parsed_manifest = _load_mosaic_manifest(manifest)
    val = validate_mosaic_mlir(mlir_text, tpu_arch=tpu_arch, manifest=parsed_manifest)
    return val["manifest_verification"]


def _detect_jax_tpu_runtime() -> dict[str, Any]:
    """Probe whether ``jax`` with a live TPU backend is available on this host."""
    spec = importlib.util.find_spec("jax")
    if spec is None:
        return {"jax_installed": False, "tpu_available": False, "devices": []}
    try:
        import jax  # type: ignore[import-not-found]
        devices = [str(d) for d in jax.devices() if getattr(d, "platform", "") == "tpu"]
        return {
            "jax_installed": True,
            "jax_version": getattr(jax, "__version__", "unknown"),
            "tpu_available": bool(devices),
            "devices": devices,
        }
    except Exception as exc:
        return {"jax_installed": True, "tpu_available": False, "devices": [], "probe_error": str(exc)}


def compile_mosaic_mlir(
    code: str,
    *,
    profile: str = "tpu_v5e@v0",
    out_dir: Path | None = None,
    manifest: dict[str, Any] | str | None = None,
) -> dict[str, Any]:
    """Validate and prepare a Mosaic MLIR kernel for ``tpu_v5e@v0`` or ``tpu_v6e@v0``.

    On hosts without a live JAX TPU runtime, writes the validated ``.mlir`` artifact
    (if ``out_dir`` is provided) and returns a clean ``compile_only_host`` receipt.
    """
    prof = profiles.profile(profile)
    if prof.get("backend") != "mosaic-tpu":
        raise MosaicValidationError(
            f"profile {profile!r} has backend {prof.get('backend', 'nvptx')!r}, expected 'mosaic-tpu'"
        )
    tpu_arch = prof["tpu_arch"]
    validation = validate_mosaic_mlir(code, tpu_arch=tpu_arch, manifest=manifest)

    artifact_path: str | None = None
    if out_dir is not None:
        out_path = Path(out_dir)
        out_path.mkdir(parents=True, exist_ok=True)
        mlir_file = out_path / f"{validation['kernel_name']}.{tpu_arch}.mlir"
        mlir_file.write_text(code, encoding="utf-8")
        artifact_path = str(mlir_file)

    runtime_info = _detect_jax_tpu_runtime()
    status = "ready_for_tpu_execution" if runtime_info["tpu_available"] else "compile_only_host"

    return {
        "schema": "kcert.mosaic-tpu-receipt/v1",
        "status": status,
        "profile": profile,
        "backend": "mosaic-tpu",
        "tpu_arch": tpu_arch,
        "mxu_dim": prof["mxu_dim"],
        "vmem_bytes": prof["vmem_bytes"],
        "validation": validation,
        "sha256": validation["sha256"],
        "artifact_path": artifact_path,
        "runtime": runtime_info,
    }
