"""Unified kcert.program/v1 MLIR parser, data model, and pretty-printer.

Uses KCert's pinned mlir-opt for canonical generic-form parsing (external premise,
same as kcert/_mlir_parser.py), supports:
  - func.func @pipeline with memref.alloc, memref.subview, arith.constant,
    arith.muli %arg, %const (PScaledArg), func.call {kcert.stage = "..."}
  - serial func.func @stage bodies preserving {kcert.id = "..."} labels
  - single-func.func and legacy single-gpu.func shorthand normalization
  - clean MLIR pretty-printing for s.mlir() and s.mlir(stage=...)
"""
from __future__ import annotations

import copy
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
from typing import Any, Literal

from kcert._floating_literals import floating_literal_bits
from runtime.file_digest import file_memo, file_sha256
from runtime import toolchain
from runtime.toolchain import PINS

from kcert.contract import ELEM_BYTES
from kcert.diagnostics import Rejected

# Whole-program kcert.program/v1 modules can contain hundreds of stages
# (e.g., DenseNet201 has ~780 stages), exceeding single-kernel intake caps.
MAX_PROGRAM_SOURCE_BYTES = 64 * 1024 * 1024
MAX_PROGRAM_TOKENS = 10_000_000

TOKEN = re.compile(
    r'\s+|//[^\n]*|"(?:[^"\\]|\\.)*"|->|[%^@][A-Za-z0-9_.$-]+(?:#[0-9]+)?|[(){}<>\[\]:=,]|\?|[^\s(){}<>\[\]:=,"]+'
)


@dataclass(frozen=True)
class LaunchShape:
    grid: tuple[int, ...]
    block: tuple[int, ...]
    dynamic_smem: int


@dataclass(frozen=True)
class StageInfo:
    id: str
    symbol: str
    state: Literal["serial", "lowered"]
    policy: str
    reads: tuple[str, ...]
    writes: tuple[str, ...]
    dead: bool
    launch: LaunchShape | None
    stage_identity: str


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class StridedMemrefLayout:
    extents: tuple[int, ...]
    strides: tuple[int, ...]
    offset: int | None
    elem: str
    flat_extent: int

    @property
    def rank(self) -> int:
        return len(self.extents)

    @property
    def needs_flatten(self) -> bool:
        return self.rank > 1 or (self.rank == 1 and self.strides[0] != 1)

    @property
    def flat_type(self) -> str:
        return f"memref<{self.flat_extent}x{self.elem}>"


_MEMREF_ELEM_RE = r"(?:i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32)"
_MEMREF_TYPE_RE = re.compile(
    rf"memref<((?:[0-9]+x)+)({_MEMREF_ELEM_RE})(?:,\s*strided<\[([^\]]+)\](?:,\s*offset:\s*([0-9]+|\?))?>)?>"
)


def parse_strided_memref_type(ty: str) -> StridedMemrefLayout | None:
    """Parse and validate a static rank-N identity or strided memref type.

    Enforces positive extents, positive descending non-overlapping strides
    (matching ExtendedSourceIR.esm_nonoverlapping_strides), and static
    non-negative offsets for flattened rank-N / non-unit-stride memrefs.
    """
    m = _MEMREF_TYPE_RE.fullmatch(ty)
    if not m:
        return None
    dims_part, elem, strides_part, offset_part = m.groups()
    extents = tuple(int(d) for d in dims_part.rstrip("x").split("x"))
    if not extents or any(e <= 0 for e in extents):
        return None
    if strides_part is None:
        strides_list = [1] * len(extents)
        running = 1
        for k in range(len(extents) - 1, -1, -1):
            strides_list[k] = running
            running *= extents[k]
        strides = tuple(strides_list)
    else:
        raw_strides = [s.strip() for s in strides_part.split(",")]
        if len(raw_strides) != len(extents) or any(not re.fullmatch(r"[0-9]+", s) for s in raw_strides):
            return None
        strides = tuple(int(s) for s in raw_strides)
        if any(s <= 0 for s in strides):
            return None
    if offset_part is None:
        offset: int | None = 0
    elif offset_part == "?":
        if len(extents) != 1 or strides != (1,):
            return None
        offset = None
    else:
        offset = int(offset_part)
        if offset < 0:
            return None
        if offset != 0 and (len(extents) != 1 or strides != (1,)):
            return None
    # Verify non-overlapping strides matching ExtendedSourceIR.esm_nonoverlapping_strides
    span = 1
    for e, s in zip(reversed(extents), reversed(strides)):
        if span > s:
            return None
        span = (e - 1) * s + span
    if len(extents) == 1 and strides == (1,):
        # Preserve native rank-1 unit-stride subviews (offset may be 0, static, or '?')
        flat_extent = extents[0]
    else:
        assert offset == 0
        flat_extent = span
    return StridedMemrefLayout(
        extents=extents,
        strides=strides,
        offset=offset,
        elem=elem,
        flat_extent=flat_extent,
    )


def parse_memref_type(ty: str) -> tuple[int, str] | None:
    layout = parse_strided_memref_type(ty)
    if layout is None:
        return None
    return layout.flat_extent, layout.elem


def canonical_memref_type(ty: str) -> str:
    parsed = parse_memref_type(ty)
    if parsed is None:
        return ty
    ext, elem = parsed
    return f"memref<{ext}x{elem}>"


class ProgramParser:
    """Generic-MLIR parser supporting kcert.program/v1 (@pipeline + serial func.func + legacy gpu.func)."""

    def __init__(self, text: str) -> None:
        self.tokens: list[str] = []
        position = 0
        for match in TOKEN.finditer(text):
            if match.start() != position:
                raise Rejected("Unrecognized MLIR bytes", code="parse_error")
            position = match.end()
            tok = match.group()
            if not tok.isspace() and not tok.startswith("//"):
                self.tokens.append(tok)
        if position != len(text) or len(self.tokens) > MAX_PROGRAM_TOKENS:
            raise Rejected("Unrecognized or excessive MLIR text", code="parse_error")
        self.position = 0
        self.ssa: dict[str, tuple[int, str]] = {}
        self.ssa_groups: set[str] = set()
        self.site = 0
        self.next_ssa = 0

    def peek(self) -> str | None:
        return self.tokens[self.position] if self.position < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        tok = self.peek()
        if tok is None or (expected is not None and tok != expected):
            raise Rejected(
                f"MLIR parse error: expected {expected!r}, found {tok!r}",
                code="parse_error",
                diagnostic={"code": "parse_error", "detail": f"Expected {expected!r}, found {tok!r}"},
            )
        self.position += 1
        return tok

    def quoted(self) -> str:
        tok = self.take()
        if not tok.startswith('"'):
            raise Rejected(f"Expected quoted string, found {tok!r}", code="parse_error")
        val = json.loads(tok)
        if not isinstance(val, str) or not val.isascii():
            raise Rejected("Only ASCII MLIR names are supported", code="parse_error")
        return val

    def integer(self) -> int:
        tok = self.take()
        if not re.fullmatch(r"-?[0-9]+", tok):
            raise Rejected(f"Expected integer literal, found {tok!r}", code="parse_error")
        return int(tok)

    def ty(self) -> str:
        val = self.take()
        if val in ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32") or re.fullmatch(r"i(?:1|8|16|32|64)", val):
            return val
        if val == "memref":
            self.take("<")
            shape = self.take()
            if not re.fullmatch(rf"(?:[0-9]+x)+{_MEMREF_ELEM_RE}", shape):
                raise Rejected(
                    f"Only static integer/f8/f16/bf16/f32 memrefs are supported, got {shape!r}",
                    code="unsupported_type",
                )
            layout = ""
            if self.peek() == ",":
                self.take(",")
                tok = self.take()
                if tok != "strided":
                    raise Rejected(f"Unsupported memref layout {tok!r}", code="unsupported_type")
                self.take("<")
                self.take("[")
                stride_vals: list[int] = [self.integer()]
                while self.peek() == ",":
                    self.take(",")
                    stride_vals.append(self.integer())
                self.take("]")
                stride_str = ", ".join(str(s) for s in stride_vals)
                if self.peek() == ",":
                    self.take(",")
                    self.take("offset")
                    self.take(":")
                    if self.peek() == "?":
                        self.take("?")
                        layout = f", strided<[{stride_str}], offset: ?>"
                    else:
                        off = self.integer()
                        layout = f", strided<[{stride_str}], offset: {off}>"
                else:
                    layout = f", strided<[{stride_str}]>"
                self.take(">")
            self.take(">")
            full_ty = f"memref<{shape}{layout}>"
            if parse_strided_memref_type(full_ty) is None:
                raise Rejected(
                    f"Invalid or overlapping strided memref type {full_ty!r}",
                    code="unsupported_type",
                )
            return full_ty
        raise Rejected(f"Unsupported MLIR type {val!r}", code="unsupported_type")

    def types(self) -> list[str]:
        self.take("(")
        out: list[str] = []
        if self.peek() != ")":
            while True:
                out.append(self.ty())
                if self.peek() != ",":
                    break
                self.take(",")
        self.take(")")
        return out

    def attributes(self) -> dict[str, Any]:
        self.take("{")
        result: dict[str, Any] = {}
        while self.peek() != "}":
            key = self.take()
            if key in result:
                raise Rejected(f"Duplicate attribute {key!r}", code="parse_error")
            if self.peek() != "=":
                result[key] = {"kind": "unit"}
            else:
                self.take("=")
                val = self.peek()
                if val and val.startswith('"'):
                    result[key] = {"kind": "string", "value": self.quoted()}
                elif val and val.startswith("@"):
                    sym = self.take()
                    result[key] = {"kind": "symbol", "value": sym[1:]}
                elif key == "function_type":
                    inputs = self.types()
                    self.take("->")
                    result[key] = {"kind": "function_type", "inputs": inputs, "outputs": self.types()}
                elif val == "#llvm.loop_annotation":
                    self.take()
                    self.take("<")
                    self.take("unroll")
                    self.take("=")
                    self.take("<")
                    self.take("count")
                    self.take("=")
                    count = self.integer()
                    self.take(":")
                    self.take("i32")
                    self.take(">")
                    self.take(">")
                    result[key] = {"kind": "loop_unroll_count", "count": count}
                elif val == "#arith.overflow":
                    self.take()
                    self.take("<")
                    flag = self.take()
                    self.take(">")
                    if flag != "none":
                        raise Rejected("Unsupported integer overflow flags", code="parse_error")
                    result[key] = {"kind": "overflow", "nsw": False, "nuw": False}
                elif val == "#arith.fastmath":
                    self.take()
                    self.take("<")
                    flag = self.take()
                    self.take(">")
                    if key != "fastmath" or flag != "none":
                        raise Rejected("Floating-point fast-math flags are excluded", code="parse_error")
                    result[key] = {"kind": "fastmath", "flags": []}
                elif val == "#gpu":
                    self.take()
                    self.take("<")
                    self.take("dim")
                    axis = self.take()
                    self.take(">")
                    result[key] = {"kind": "dimension", "axis": axis}
                elif val == "array":
                    self.take()
                    self.take("<")
                    arr_ty = self.take()
                    self.take(":")
                    nums: list[int] = []
                    if self.peek() != ">":
                        nums.append(self.integer())
                        while self.peek() == ",":
                            self.take(",")
                            nums.append(self.integer())
                    self.take(">")
                    if arr_ty == "i32":
                        result[key] = {"kind": "dimensions", "value": nums}
                    else:
                        result[key] = {"kind": "i64_array", "value": nums}
                else:
                    lit = self.take()
                    if lit in ("true", "false") and self.peek() != ":":
                        t = "i1"
                    else:
                        self.take(":")
                        t = self.ty()
                    if t in ("f16", "bf16", "f8E4M3FN", "f8E5M2", "f32"):
                        raw = floating_literal_bits(lit, t)
                        result[key] = {"kind": "floating", "raw": raw, "type": t}
                    elif t == "i1" and lit in ("true", "false"):
                        result[key] = {"kind": "integer", "value": int(lit == "true"), "type": t}
                    elif re.fullmatch(r"-?[0-9]+", lit):
                        result[key] = {"kind": "integer", "value": int(lit), "type": t}
                    else:
                        raise Rejected(f"Expected numeric literal, got {lit!r}", code="parse_error")
            if self.peek() != ",":
                break
            self.take(",")
        self.take("}")
        return result

    def define(self, name: str, ty: str) -> list[Any]:
        if not name.startswith("%") or name in self.ssa or name in self.ssa_groups:
            raise Rejected(f"Duplicate or malformed SSA definition {name!r}", code="parse_error")
        binding = (self.next_ssa, ty)
        self.next_ssa += 1
        self.ssa[name] = binding
        return list(binding)

    def region(self) -> dict[str, Any]:
        self.take("{")
        outer_ssa, outer_groups = self.ssa, self.ssa_groups
        self.ssa, self.ssa_groups = outer_ssa.copy(), outer_groups.copy()
        arguments: list[list[Any]] = []
        arg_names: list[str] = []
        if self.peek() and self.peek().startswith("^"):
            self.take()
            self.take("(")
            if self.peek() != ")":
                while True:
                    name = self.take()
                    self.take(":")
                    arg_names.append(name)
                    arguments.append(self.define(name, self.ty()))
                    if self.peek() != ",":
                        break
                    self.take(",")
            self.take(")")
            self.take(":")
        operations: list[dict[str, Any]] = []
        while self.peek() != "}":
            operations.append(self.operation())
        self.take("}")
        self.ssa, self.ssa_groups = outer_ssa, outer_groups
        return {"arguments": arguments, "arg_names": arg_names, "operations": operations}

    def operation(self) -> dict[str, Any]:
        result_names: list[str] = []
        result_groups: list[str] = []
        if self.peek() and self.peek().startswith("%"):
            while True:
                rname = self.take()
                count = 1
                grouped = self.peek() == ":"
                if grouped:
                    self.take(":")
                    count = self.integer()
                    result_groups.append(rname)
                result_names.extend([f"{rname}#{i}" for i in range(count)] if grouped else [rname])
                if self.peek() != ",":
                    break
                self.take(",")
            self.take("=")
        name = self.quoted()
        self.take("(")
        operands: list[list[Any]] = []
        if self.peek() != ")":
            while True:
                opnd = self.take()
                if opnd in self.ssa_groups:
                    opnd += "#0"
                if opnd not in self.ssa:
                    raise Rejected(f"Missing SSA operand {opnd!r}", code="parse_error")
                operands.append(list(self.ssa[opnd]))
                if self.peek() != ",":
                    break
                self.take(",")
        self.take(")")
        attributes: dict[str, Any] = {}
        if self.peek() == "<":
            self.take()
            attributes = self.attributes()
            self.take(">")
        regions: list[dict[str, Any]] = []
        if self.peek() == "(":
            self.take()
            while True:
                regions.append(self.region())
                if self.peek() != ",":
                    break
                self.take(",")
            self.take(")")
        if self.peek() == "{":
            extra = self.attributes()
            attributes.update(extra)
        self.take(":")
        input_types = self.types()
        self.take("->")
        output_types = self.types() if self.peek() == "(" else [self.ty()]
        if [b[1] for b in operands] != input_types:
            raise Rejected(f"Operand types mismatch in {name}", code="parse_error")
        if len(result_names) != len(output_types):
            raise Rejected(f"Result arity mismatch in {name}", code="parse_error")
        for g in result_groups:
            self.ssa_groups.add(g)
        results = [self.define(rn, t) for rn, t in zip(result_names, output_types)]
        if name == "arith.cmpf" and "predicate" in attributes:
            pred = attributes["predicate"]
            if not (
                isinstance(pred, dict)
                and pred.get("kind") == "integer"
                and pred.get("type") == "i64"
                and isinstance(pred.get("value"), int)
                and 0 <= pred["value"] <= 15
            ):
                raise Rejected("Unsupported floating comparison predicate", code="parse_error")
            attributes["predicate"] = {"kind": "floating_predicate", "value": pred["value"]}
        self.site += 1
        return {
            "name": name,
            "operands": operands,
            "results": results,
            "result_names": result_names,
            "attributes": attributes,
            "regions": regions,
            "site": self.site,
        }


def _run_mlir_opt(source: bytes, pins_path: Path = PINS) -> tuple[bytes, dict[str, Any]]:
    if not source or len(source) > MAX_PROGRAM_SOURCE_BYTES:
        raise Rejected("Source MLIR is empty or exceeds size limit", code="parse_error")
    pins = json.loads(pins_path.read_text(encoding="utf-8"))
    try:
        tool = toolchain.tool_path("mlir_opt", pins)
    except toolchain.ToolchainError as error:
        raise Rejected(str(error), code="toolchain_mismatch") from error
    version = file_memo(
        tool,
        "--version",
        lambda: subprocess.run([str(tool), "--version"], check=True, capture_output=True).stdout.decode(),
    )
    try:
        toolchain.check_llvm_version(version, pins.get("tools", {}).get("llvm_mlir"), "mlir_opt", tool)
    except toolchain.ToolchainError as error:
        raise Rejected(f"MLIR parser version differs from pins: {error}", code="toolchain_mismatch") from error
    res = subprocess.run(
        [str(tool), "--mlir-print-op-generic", "--mlir-print-local-scope"],
        input=source,
        capture_output=True,
    )
    if res.returncode != 0:
        raise Rejected(
            f"mlir-opt parse error: {res.stderr.decode(errors='replace').strip()}",
            code="parse_error",
            diagnostic={"code": "parse_error", "detail": res.stderr.decode(errors="replace").strip()},
        )
    receipt = {
        "source_sha256": sha256_bytes(source),
        "canonical_sha256": sha256_bytes(res.stdout),
        "pins_sha256": sha256_bytes(pins_path.read_bytes()),
        "parser_sha256": file_sha256(tool),
        "converter_sha256": sha256_bytes(
            Path(__file__).read_bytes()
            + b"\0"
            + Path(__file__).with_name("_floating_literals.py").read_bytes()
        ),
    }
    return res.stdout, receipt


_SAFE_INDEX_LIMIT = 1 << 62


def _normalize_stage_region(
    region: dict[str, Any],
    *,
    is_top: bool = False,
    stage_symbol: str = "",
    allow_subview_offset: bool = False,
    param_bounds: dict[int, tuple[int, int]] | None = None,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Normalize a stage function body region: canonicalize/flatten rank-N strided
    memrefs into rank-1 flat memrefs with explicit affine index arithmetic and proved
    per-dimension bounds (esm_in_bounds), convert func.return -> gpu.return, renumber
    SSA IDs & sites sequentially starting from 0, and retain {kcert.id} attributes."""
    ssa_map: dict[int, int] = {}
    memref_layouts: dict[int, StridedMemrefLayout] = {}
    index_bounds: dict[int, tuple[int, int]] = {}
    flattening_log: list[dict[str, Any]] = []
    next_id = [0]
    next_site = [0]

    def alloc_id() -> int:
        nid = next_id[0]
        next_id[0] += 1
        return nid

    def alloc_site() -> int:
        next_site[0] += 1
        return next_site[0]

    def _within_safe_index(lo: int, hi: int) -> bool:
        return -_SAFE_INDEX_LIMIT <= lo <= hi <= _SAFE_INDEX_LIMIT

    def map_def(binding: list[Any], *, param_pos: int | None = None) -> list[Any]:
        old_id, ty = binding
        nid = alloc_id()
        ssa_map[old_id] = nid
        layout = parse_strided_memref_type(ty)
        if layout is not None:
            if layout.offset != 0:
                if not allow_subview_offset or param_pos is None:
                    raise Rejected(
                        f"Non-zero or dynamic memref offset is not supported for {ty!r} in @{stage_symbol}",
                        code="unsupported_type",
                        diagnostic={
                            "code": "unsupported_type",
                            "detail": f"Unsupported offset memref {ty!r} in @{stage_symbol}",
                        },
                    )
            if layout.needs_flatten:
                if param_pos is None:
                    raise Rejected(
                        f"Flattened memref type {ty!r} is only permitted on top-level stage parameters",
                        code="unsupported_type",
                        diagnostic={
                            "code": "unsupported_type",
                            "detail": f"Flattened memref {ty!r} cannot be defined inside region",
                        },
                    )
                memref_layouts[old_id] = layout
                flattening_log.append(
                    {
                        "symbol": stage_symbol,
                        "param_index": param_pos,
                        "original_type": ty,
                        "flattened_type": layout.flat_type,
                        "extents": list(layout.extents),
                        "strides": list(layout.strides),
                        "offset": layout.offset,
                        "flat_extent": layout.flat_extent,
                    }
                )
        elif param_pos is not None and ty == "index" and param_bounds is not None:
            pb = param_bounds.get(param_pos)
            if pb is not None and _within_safe_index(pb[0], pb[1]):
                index_bounds[old_id] = pb
        return [nid, canonical_memref_type(ty)]

    def map_use(binding: list[Any]) -> list[Any]:
        old_id, ty = binding
        return [ssa_map[old_id], canonical_memref_type(ty)]

    def _reject_flattened_operands(op_name: str, bindings: list[list[Any]]) -> None:
        for b in bindings:
            if b[0] in memref_layouts:
                raise Rejected(
                    f"Flattened memref cannot be used in operation {op_name!r}; only memref.load and memref.store are supported",
                    code="unsupported_memref_use",
                    diagnostic={
                        "code": "unsupported_memref_use",
                        "detail": f"Disallowed use of flattened memref in {op_name!r}",
                    },
                )

    def _check_dim_bounds(layout: StridedMemrefLayout, raw_indices: list[list[Any]]) -> None:
        if len(raw_indices) != layout.rank:
            raise Rejected(
                f"Memref access rank mismatch: expected {layout.rank} indices, got {len(raw_indices)}",
                code="parse_error",
            )
        for dim_k, (idx_binding, ext) in enumerate(zip(raw_indices, layout.extents)):
            bounds = index_bounds.get(idx_binding[0])
            if bounds is None or bounds[0] < 0 or bounds[1] >= ext:
                raise Rejected(
                    f"Flattened memref access in @{stage_symbol} cannot prove dimension {dim_k} index in [0, {ext}): bounds={bounds}",
                    code="memref_dim_oob",
                    diagnostic={
                        "code": "memref_dim_oob",
                        "detail": f"Dimension {dim_k} index bounds {bounds} are not proved within [0, {ext})",
                    },
                )

    def _record_index_op_bounds(op: dict[str, Any]) -> None:
        results = op["results"]
        if len(results) != 1 or results[0][1] != "index":
            return
        res_old_id = results[0][0]
        oname = op["name"]
        opnds = op["operands"]
        if oname == "arith.constant":
            val_attr = op["attributes"].get("value", {})
            if (
                isinstance(val_attr, dict)
                and val_attr.get("kind") == "integer"
                and val_attr.get("type") == "index"
                and isinstance(val_attr.get("value"), int)
            ):
                c = int(val_attr["value"])
                if _within_safe_index(c, c):
                    index_bounds[res_old_id] = (c, c)
            return
        if oname == "arith.addi" and len(opnds) == 2:
            a = index_bounds.get(opnds[0][0])
            b = index_bounds.get(opnds[1][0])
            if a is not None and b is not None:
                lo, hi = a[0] + b[0], a[1] + b[1]
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return
        if oname == "arith.subi" and len(opnds) == 2:
            a = index_bounds.get(opnds[0][0])
            b = index_bounds.get(opnds[1][0])
            if a is not None and b is not None:
                lo, hi = a[0] - b[1], a[1] - b[0]
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return
        if oname == "arith.muli" and len(opnds) == 2:
            a = index_bounds.get(opnds[0][0])
            b = index_bounds.get(opnds[1][0])
            if a is not None and b is not None:
                if b[0] == b[1] and b[0] >= 0:
                    lo, hi = a[0] * b[0], a[1] * b[0]
                elif a[0] == a[1] and a[0] >= 0:
                    lo, hi = b[0] * a[0], b[1] * a[0]
                else:
                    return
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return
        if oname == "arith.divui" and len(opnds) == 2:
            a = index_bounds.get(opnds[0][0])
            b = index_bounds.get(opnds[1][0])
            if a is not None and b is not None and a[0] >= 0 and b[0] == b[1] and b[0] > 0:
                d = b[0]
                lo, hi = a[0] // d, a[1] // d
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return
        if oname == "arith.remui" and len(opnds) == 2:
            a = index_bounds.get(opnds[0][0])
            b = index_bounds.get(opnds[1][0])
            if a is not None and b is not None and a[0] >= 0 and b[0] == b[1] and b[0] > 0:
                d = b[0]
                if a[0] // d == a[1] // d:
                    lo, hi = a[0] % d, a[1] % d
                else:
                    lo, hi = 0, min(a[1], d - 1)
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return
        if oname == "arith.select" and len(opnds) == 3:
            t_b = index_bounds.get(opnds[1][0])
            f_b = index_bounds.get(opnds[2][0])
            if t_b is not None and f_b is not None:
                lo, hi = min(t_b[0], f_b[0]), max(t_b[1], f_b[1])
                if _within_safe_index(lo, hi):
                    index_bounds[res_old_id] = (lo, hi)
            return

    def _scf_for_iv_bounds(op: dict[str, Any]) -> tuple[int, int] | None:
        opnds = op["operands"]
        if len(opnds) < 3:
            return None
        lb = index_bounds.get(opnds[0][0])
        ub = index_bounds.get(opnds[1][0])
        st = index_bounds.get(opnds[2][0])
        if lb is None or ub is None or st is None:
            return None
        lb_lo, lb_hi = lb
        ub_lo, ub_hi = ub
        st_lo, st_hi = st
        if st_lo <= 0 or lb_lo >= ub_hi:
            return None
        if lb_lo == lb_hi and st_lo == st_hi:
            hi = lb_lo + ((ub_hi - lb_lo - 1) // st_lo) * st_lo
        else:
            hi = ub_hi - 1
        if _within_safe_index(lb_lo, hi):
            return (lb_lo, hi)
        return None

    def emit_flat_index(
        ops: list[dict[str, Any]],
        layout: StridedMemrefLayout,
        mapped_indices: list[list[Any]],
    ) -> list[Any]:
        if len(mapped_indices) != layout.rank:
            raise Rejected(
                f"Memref access rank mismatch: expected {layout.rank} indices, got {len(mapped_indices)}",
                code="parse_error",
            )
        assert layout.offset == 0
        terms: list[list[Any]] = []
        for idx_binding, stride in zip(mapped_indices, layout.strides):
            if stride == 1:
                terms.append(idx_binding)
            else:
                c_id = alloc_id()
                c_binding = [c_id, "index"]
                ops.append(
                    {
                        "name": "arith.constant",
                        "operands": [],
                        "results": [c_binding],
                        "attributes": {"value": {"kind": "integer", "value": stride, "type": "index"}},
                        "regions": [],
                        "site": alloc_site(),
                    }
                )
                p_id = alloc_id()
                p_binding = [p_id, "index"]
                ops.append(
                    {
                        "name": "arith.muli",
                        "operands": [idx_binding, c_binding],
                        "results": [p_binding],
                        "attributes": {},
                        "regions": [],
                        "site": alloc_site(),
                    }
                )
                terms.append(p_binding)
        acc = terms[0]
        for term in terms[1:]:
            s_id = alloc_id()
            s_binding = [s_id, "index"]
            ops.append(
                {
                    "name": "arith.addi",
                    "operands": [acc, term],
                    "results": [s_binding],
                    "attributes": {},
                    "regions": [],
                    "site": alloc_site(),
                }
            )
            acc = s_binding
        return acc

    def convert_reg(
        reg: dict[str, Any],
        top: bool,
        *,
        iv_bounds: tuple[int, int] | None = None,
    ) -> dict[str, Any]:
        saved_ssa = dict(ssa_map)
        saved_layouts = dict(memref_layouts)
        saved_bounds = dict(index_bounds)
        args = [map_def(b, param_pos=(i if top else None)) for i, b in enumerate(reg["arguments"])]
        if iv_bounds is not None and reg["arguments"] and reg["arguments"][0][1] == "index":
            index_bounds[reg["arguments"][0][0]] = iv_bounds
        ops: list[dict[str, Any]] = []
        for op in reg["operations"]:
            name = "gpu.return" if (top and op["name"] == "func.return") else op["name"]
            if name == "memref.load" and op["operands"]:
                mem_old_id = op["operands"][0][0]
                layout = memref_layouts.get(mem_old_id)
                if layout is not None:
                    _reject_flattened_operands(name, op["operands"][1:])
                    raw_indices = op["operands"][1:]
                    _check_dim_bounds(layout, raw_indices)
                    mapped_mem = map_use(op["operands"][0])
                    mapped_indices = [map_use(b) for b in raw_indices]
                    flat_idx = emit_flat_index(ops, layout, mapped_indices)
                    operands = [mapped_mem, flat_idx]
                else:
                    _reject_flattened_operands(name, op["operands"])
                    operands = [map_use(b) for b in op["operands"]]
            elif name == "memref.store" and len(op["operands"]) >= 2:
                mem_old_id = op["operands"][1][0]
                layout = memref_layouts.get(mem_old_id)
                if layout is not None:
                    _reject_flattened_operands(name, [op["operands"][0], *op["operands"][2:]])
                    raw_indices = op["operands"][2:]
                    _check_dim_bounds(layout, raw_indices)
                    mapped_val = map_use(op["operands"][0])
                    mapped_mem = map_use(op["operands"][1])
                    mapped_indices = [map_use(b) for b in raw_indices]
                    flat_idx = emit_flat_index(ops, layout, mapped_indices)
                    operands = [mapped_val, mapped_mem, flat_idx]
                else:
                    _reject_flattened_operands(name, op["operands"])
                    operands = [map_use(b) for b in op["operands"]]
            else:
                _reject_flattened_operands(name, op["operands"])
                operands = [map_use(b) for b in op["operands"]]
            if name == "scf.for" and op["regions"]:
                loop_iv_bounds = _scf_for_iv_bounds(op)
                regions = [convert_reg(op["regions"][0], False, iv_bounds=loop_iv_bounds)] + [
                    convert_reg(r, False) for r in op["regions"][1:]
                ]
            else:
                regions = [convert_reg(r, False) for r in op["regions"]]
            results = [map_def(b) for b in op["results"]]
            _record_index_op_bounds(op)
            if (
                name == "scf.if"
                and not results
                and len(regions) == 2
                and not regions[1]["arguments"]
                and not regions[1]["operations"]
            ):
                regions[1]["operations"].append(
                    {
                        "name": "scf.yield",
                        "operands": [],
                        "results": [],
                        "attributes": {},
                        "regions": [],
                        "site": alloc_site(),
                    }
                )
            attrs = copy.deepcopy(op["attributes"])
            ops.append(
                {
                    "name": name,
                    "operands": operands,
                    "results": results,
                    "attributes": attrs,
                    "regions": regions,
                    "site": alloc_site(),
                }
            )
        ssa_map.clear()
        ssa_map.update(saved_ssa)
        memref_layouts.clear()
        memref_layouts.update(saved_layouts)
        index_bounds.clear()
        index_bounds.update(saved_bounds)
        return {"arguments": args, "operations": ops}

    return convert_reg(region, is_top), flattening_log


def _extract_labels_from_region(region: dict[str, Any]) -> dict[str, list[int]]:
    labels: dict[str, list[int]] = {}

    def walk(reg: dict[str, Any], prefix: list[int]) -> None:
        for i, op in enumerate(reg["operations"]):
            path = prefix + [i]
            attrs = op.get("attributes", {})
            if "kcert.id" in attrs:
                lbl_attr = attrs["kcert.id"]
                lbl = lbl_attr["value"] if isinstance(lbl_attr, dict) else str(lbl_attr)
                if lbl in labels:
                    raise Rejected(
                        f"Duplicate kcert.id label {lbl!r} in stage",
                        code="duplicate_label",
                        diagnostic={"code": "duplicate_label", "detail": f"Duplicate label {lbl!r}"},
                    )
                labels[lbl] = path
            if op["name"] == "scf.for" and op["regions"]:
                walk(op["regions"][0], path)
            elif op["name"] == "scf.if":
                for b_idx, child in enumerate(op["regions"]):
                    walk(child, path + [b_idx])

    walk(region, [])
    return labels


def _analyze_stage_reads_writes(norm_stage: dict[str, Any]) -> tuple[list[int], list[int]]:
    """Inspect actual memref.load and memref.store operations in a normalized stage
    to determine which parameter positions are read and written."""
    param_pos = {b[0]: idx for idx, b in enumerate(norm_stage["parameters"])}
    reads: set[int] = set()
    writes: set[int] = set()

    def walk(reg: dict[str, Any]) -> None:
        for op in reg["operations"]:
            if op["name"] == "memref.load" and op["operands"]:
                vid = op["operands"][0][0]
                if vid in param_pos:
                    reads.add(param_pos[vid])
            elif op["name"] == "memref.store" and len(op["operands"]) >= 2:
                vid = op["operands"][1][0]
                if vid in param_pos:
                    writes.add(param_pos[vid])
            for child in op["regions"]:
                walk(child)

    walk(norm_stage["body"])
    return sorted(reads), sorted(writes)


def normalize_stage_func(
    op: dict[str, Any],
    *,
    text_binding: dict[str, Any],
    gpu_symbol: str = "device",
    flattening_out: list[dict[str, Any]] | None = None,
    allow_subview_offset: bool = False,
    param_bounds: dict[int, tuple[int, int]] | None = None,
) -> tuple[str, dict[str, Any], dict[str, list[int]], list[int], list[int]]:
    """Convert one parsed func.func or gpu.func operation into a kcert.normalized-source/v1 dict."""
    attrs = op["attributes"]
    sym = attrs.get("sym_name", {}).get("value")
    if not sym:
        raise Rejected("Stage function missing sym_name", code="parse_error")
    if len(op["regions"]) != 1:
        raise Rejected(f"Stage function @{sym} must have one body region", code="parse_error")
    sig = attrs.get("function_type", {})
    if sig.get("outputs", []):
        raise Rejected(f"Stage function @{sym} must have no return values", code="parse_error")
    norm_body, flat_log = _normalize_stage_region(
        op["regions"][0],
        is_top=True,
        stage_symbol=sym,
        allow_subview_offset=allow_subview_offset,
        param_bounds=param_bounds,
    )
    if flattening_out is not None and flat_log:
        flattening_out.extend(flat_log)
    decls: dict[str, Any] = {"gpu.kernel": {"kind": "unit"}}
    for k in ("known_block_size", "known_grid_size"):
        if k in attrs:
            decls[k] = copy.deepcopy(attrs[k])
    pure_binding = {
        k: text_binding[k]
        for k in ("source_sha256", "canonical_sha256", "pins_sha256", "parser_sha256", "converter_sha256")
        if k in text_binding
    }
    norm = {
        "schema": "kcert.normalized-source/v1",
        "gpu_symbol": gpu_symbol,
        "kernel_symbol": sym,
        "parameters": norm_body["arguments"],
        "body": norm_body,
        "declarations": decls,
        "text_binding": copy.deepcopy(pure_binding),
    }
    labels = _extract_labels_from_region(norm_body)
    reads, writes = _analyze_stage_reads_writes(norm)
    return sym, norm, labels, reads, writes


def parse_single_stage_mlir(source: bytes | str, *, pins_path: Path = PINS) -> tuple[str, dict[str, Any], dict[str, list[int]], list[int], list[int]]:
    """Parse a standalone func.func or gpu.func (e.g., custom candidate= in Session.fuse)."""
    raw = source.encode("ascii") if isinstance(source, str) else bytes(source)
    canonical, receipt = _run_mlir_opt(raw, pins_path=pins_path)
    parser = ProgramParser(canonical.decode("ascii"))
    mod = parser.operation()
    items = mod["regions"][0]["operations"]
    if len(items) == 1 and items[0]["name"] == "func.func":
        return normalize_stage_func(items[0], text_binding=receipt, allow_subview_offset=True)
    if len(items) == 1 and items[0]["name"] == "gpu.module":
        gname = items[0]["attributes"]["sym_name"]["value"]
        fns = items[0]["regions"][0]["operations"]
        if len(fns) == 1 and fns[0]["name"] == "gpu.func":
            return normalize_stage_func(fns[0], text_binding=receipt, gpu_symbol=gname, allow_subview_offset=True)
    raise Rejected("Expected a single func.func or gpu.func candidate", code="parse_error")


def _extract_pipeline_param_names(text: str, count: int) -> list[str]:
    """Extract cosmetic parameter names from `func.func @pipeline(%x: ..., %out: ...)`."""
    m = re.search(r"func\.func\s+@pipeline\s*\(([^)]*)\)", text, flags=re.DOTALL)
    if m:
        names = re.findall(r"%([A-Za-z0-9_.-]+)\s*:", m.group(1))
        if len(names) == count:
            return ["%" + n for n in names]
    return [f"%arg{i}" for i in range(count)]


def _extract_pipeline_body(text: str) -> str:
    """Extract the full brace-balanced body of `func.func @pipeline(...) { ... }`."""
    m = re.search(r"func\.func\s+@pipeline\b[^{]*\{", text, flags=re.DOTALL)
    if not m:
        return ""
    start = m.end()
    depth = 1
    in_str = False
    esc = False
    i = start
    n = len(text)
    while i < n and depth > 0:
        ch = text[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return text[start:i]
        i += 1
    return text[start:]


def _extract_pipeline_alloc_names(text: str) -> list[str]:
    body = _extract_pipeline_body(text)
    if not body:
        return []
    return re.findall(r"%([A-Za-z0-9_.-]+)\s*=\s*memref\.alloc\b", body)


def _extract_pipeline_subview_names(text: str) -> list[str]:
    body = _extract_pipeline_body(text)
    if not body:
        return []
    return re.findall(r"%([A-Za-z0-9_.-]+)\s*=\s*memref\.subview\b", body)


def parse_program_mlir(
    mlir: bytes | str | Path,
    *,
    pins_path: Path = PINS,
    scalar_bounds: dict[int, tuple[int, int]] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Parse a kcert.program/v1 module (or single-func / legacy gpu.func shorthand)
    into the structured program IR dictionary."""
    if isinstance(mlir, Path):
        source = mlir.read_bytes()
    elif isinstance(mlir, str):
        source = mlir.encode("ascii")
    else:
        source = bytes(mlir)

    canonical, receipt = _run_mlir_opt(source, pins_path=pins_path)
    parser = ProgramParser(canonical.decode("ascii"))
    module = parser.operation()
    if parser.peek() is not None or module["name"] != "builtin.module":
        raise Rejected("Expected a single top-level builtin.module", code="parse_error")
    top_ops = module["regions"][0]["operations"]

    flattening_log: list[dict[str, Any]] = []

    # Case 1: Legacy single gpu.module { gpu.func @k ... } shorthand
    if len(top_ops) == 1 and top_ops[0]["name"] == "gpu.module":
        gpu_mod = top_ops[0]
        gname = gpu_mod["attributes"]["sym_name"]["value"]
        fns = gpu_mod["regions"][0]["operations"]
        if len(fns) != 1 or fns[0]["name"] != "gpu.func":
            raise Rejected("Legacy gpu.module shorthand expects one gpu.func", code="parse_error")
        sym, norm, labels, reads, writes = normalize_stage_func(
            fns[0],
            text_binding=receipt,
            gpu_symbol=gname,
            flattening_out=flattening_log,
            allow_subview_offset=False,
            param_bounds=scalar_bounds,
        )
        if flattening_log:
            receipt["memref_flattening"] = flattening_log
        return _wrap_single_stage_program(sym, norm, labels, reads, writes, receipt), receipt

    # Collect func.func items
    funcs: dict[str, dict[str, Any]] = {}
    for item in top_ops:
        if item["name"] != "func.func":
            raise Rejected(f"Unsupported top-level operation {item['name']!r} in kcert.program/v1", code="parse_error")
        sym = item["attributes"]["sym_name"]["value"]
        if sym in funcs:
            raise Rejected(f"Duplicate function symbol @{sym}", code="parse_error")
        funcs[sym] = item

    # Case 2: Single func.func (without @pipeline) shorthand
    if "pipeline" not in funcs:
        if len(funcs) != 1:
            raise Rejected(
                "Module without func.func @pipeline must contain exactly one func.func (L1 shorthand)",
                code="parse_error",
            )
        only_op = next(iter(funcs.values()))
        sym, norm, labels, reads, writes = normalize_stage_func(
            only_op,
            text_binding=receipt,
            flattening_out=flattening_log,
            allow_subview_offset=False,
            param_bounds=scalar_bounds,
        )
        if flattening_log:
            receipt["memref_flattening"] = flattening_log
        return _wrap_single_stage_program(sym, norm, labels, reads, writes, receipt), receipt

    # Case 3: Multi-stage func.func @pipeline + stage func.func bodies
    pipeline_fn = funcs["pipeline"]
    pipe_reg = pipeline_fn["regions"][0]
    pipe_args = pipe_reg["arguments"]
    pipe_arg_names = _extract_pipeline_param_names(source.decode("ascii", errors="ignore"), len(pipe_args))
    alloc_names = _extract_pipeline_alloc_names(source.decode("ascii", errors="ignore"))
    subview_names = _extract_pipeline_subview_names(source.decode("ascii", errors="ignore"))

    public_params: list[dict[str, Any]] = []
    buffers: list[dict[str, Any]] = []
    buf_flattened: dict[int, bool] = {}
    ssa_to_buf: dict[int, int] = {}
    ssa_to_idx: dict[int, dict[str, Any]] = {}
    ssa_const_val: dict[int, int] = {}

    for pos, ((ssa_id, ty_str), raw_name) in enumerate(zip(pipe_args, pipe_arg_names)):
        layout = parse_strided_memref_type(ty_str)
        if layout is not None:
            if layout.offset != 0:
                raise Rejected(
                    f"Non-zero or dynamic memref offset is not supported on @pipeline parameter {pos}: {ty_str!r}",
                    code="unsupported_type",
                )
            ext, elem = layout.flat_extent, layout.elem
            b_idx = len(buffers)
            b_name = raw_name.lstrip("%")
            buffers.append(
                {
                    "kind": "public",
                    "name": b_name,
                    "param": pos,
                    "elem": elem,
                    "extent": ext,
                }
            )
            buf_flattened[b_idx] = layout.needs_flatten
            ssa_to_buf[ssa_id] = b_idx
            public_params.append({"param": pos, "kind": "memref", "name": b_name, "elem": elem, "extent": ext})
        elif ty_str == "index":
            p_name = raw_name.lstrip("%")
            ssa_to_idx[ssa_id] = {"kind": "index", "index_kind": "arg", "param": pos}
            public_params.append({"param": pos, "kind": "index", "name": p_name})
        elif ty_str in ("f32", "f16", "bf16"):
            p_name = raw_name.lstrip("%")
            ssa_to_idx[ssa_id] = {"kind": "float", "param": pos}
            public_params.append({"param": pos, "kind": "float", "name": p_name, "elem": ty_str})
        else:
            raise Rejected(
                f"Unsupported @pipeline parameter type {ty_str!r} at argument {pos}",
                code="unsupported_type",
            )

    next_internal_id = 0
    next_subview_id = 0
    stages: list[dict[str, Any]] = []
    used_stage_ids: set[str] = set()
    stage_call_bounds: dict[str, list[dict[int, tuple[int, int]]]] = {}
    ops = pipe_reg["operations"]
    if not ops or ops[-1]["name"] != "func.return":
        raise Rejected("@pipeline must terminate with func.return", code="parse_error")

    for op in ops[:-1]:
        oname = op["name"]
        if oname in ("scf.for", "scf.if"):
            raise Rejected(
                f"Control flow ({oname}) is forbidden inside @pipeline",
                code="invalid_pipeline_op",
                diagnostic={"code": "invalid_pipeline_op", "detail": f"{oname} is not permitted in @pipeline"},
            )
        if oname == "arith.constant":
            val_attr = op["attributes"].get("value", {})
            if val_attr.get("type") != "index":
                raise Rejected("@pipeline arith.constant must have type index", code="invalid_pipeline_op")
            cval = int(val_attr["value"])
            res_id = op["results"][0][0]
            ssa_const_val[res_id] = cval
            ssa_to_idx[res_id] = {"kind": "index", "index_kind": "const", "value": cval}
        elif oname == "arith.muli":
            if len(op["operands"]) != 2:
                raise Rejected("@pipeline arith.muli expects 2 operands", code="invalid_pipeline_op")
            lhs_id = op["operands"][0][0]
            rhs_id = op["operands"][1][0]
            lhs_idx = ssa_to_idx.get(lhs_id)
            rhs_idx = ssa_to_idx.get(rhs_id)
            if lhs_idx and lhs_idx["index_kind"] == "arg" and rhs_id in ssa_const_val:
                param_i, stride = lhs_idx["param"], ssa_const_val[rhs_id]
            elif rhs_idx and rhs_idx["index_kind"] == "arg" and lhs_id in ssa_const_val:
                param_i, stride = rhs_idx["param"], ssa_const_val[lhs_id]
            else:
                raise Rejected(
                    "@pipeline arith.muli is restricted to PScaledArg (%public_index * %positive_const)",
                    code="invalid_pipeline_op",
                    diagnostic={
                        "code": "invalid_pipeline_op",
                        "detail": "arith.muli in @pipeline must multiply a public index argument by a constant",
                    },
                )
            res_id = op["results"][0][0]
            ssa_to_idx[res_id] = {
                "kind": "index",
                "index_kind": "scaled",
                "param": param_i,
                "stride": stride,
            }
        elif oname == "memref.alloc":
            res_id, res_ty = op["results"][0]
            alloc_layout = parse_strided_memref_type(res_ty)
            if alloc_layout is None or alloc_layout.offset != 0:
                raise Rejected(f"Unsupported memref.alloc type {res_ty!r}", code="unsupported_type")
            ext, elem = alloc_layout.flat_extent, alloc_layout.elem
            b_idx = len(buffers)
            rname = (
                alloc_names[next_internal_id]
                if next_internal_id < len(alloc_names)
                else f"t{next_internal_id}"
            )
            buffers.append(
                {
                    "kind": "internal",
                    "name": rname,
                    "alloc_id": next_internal_id,
                    "elem": elem,
                    "extent": ext,
                }
            )
            buf_flattened[b_idx] = alloc_layout.needs_flatten
            next_internal_id += 1
            ssa_to_buf[res_id] = b_idx
        elif oname == "memref.subview":
            attrs = op["attributes"]
            offsets = attrs.get("static_offsets", {}).get("value", [])
            sizes = attrs.get("static_sizes", {}).get("value", [])
            strides = attrs.get("static_strides", {}).get("value", [])
            if len(offsets) != 1 or len(sizes) != 1 or strides != [1]:
                raise Rejected(
                    "memref.subview requires rank-1 static offset, size, and unit stride [1]",
                    code="invalid_pipeline_op",
                )
            base_ssa = op["operands"][0][0]
            if base_ssa not in ssa_to_buf:
                raise Rejected("memref.subview base must be a @pipeline buffer", code="invalid_pipeline_op")
            base_buf_id = ssa_to_buf[base_ssa]
            if buf_flattened.get(base_buf_id, False):
                raise Rejected(
                    "memref.subview is not supported on flattened strided/rank-N buffers",
                    code="invalid_pipeline_op",
                )
            k_dynamic = -(1 << 63)
            if len(op["operands"]) == 1:
                if int(offsets[0]) == k_dynamic or int(sizes[0]) == k_dynamic:
                    raise Rejected(
                        "Only static-offset, static-size, unit-stride memref.subview is supported in @pipeline",
                        code="invalid_pipeline_op",
                    )
                off_val = int(offsets[0])
            elif (
                len(op["operands"]) == 2
                and int(offsets[0]) == k_dynamic
                and int(sizes[0]) != k_dynamic
                and op["operands"][1][0] in ssa_const_val
            ):
                off_val = int(ssa_const_val[op["operands"][1][0]])
            else:
                raise Rejected(
                    "Only static-offset, static-size, unit-stride memref.subview is supported in @pipeline",
                    code="invalid_pipeline_op",
                )
            res_id = op["results"][0][0]
            b_idx = len(buffers)
            rname = (
                subview_names[next_subview_id]
                if next_subview_id < len(subview_names)
                else f"slice{b_idx}"
            )
            next_subview_id += 1
            buffers.append(
                {
                    "kind": "subview",
                    "name": rname,
                    "base": base_buf_id,
                    "offset": off_val,
                    "len": int(sizes[0]),
                }
            )
            buf_flattened[b_idx] = False
            ssa_to_buf[res_id] = b_idx
        elif oname == "memref.cast":
            if len(op["operands"]) != 1 or len(op["results"]) != 1:
                raise Rejected("memref.cast expects 1 operand and 1 result", code="invalid_pipeline_op")
            src_ssa, src_ty = op["operands"][0]
            res_ssa, res_ty = op["results"][0]
            src_layout = parse_strided_memref_type(src_ty)
            res_layout = parse_strided_memref_type(res_ty)
            if (
                src_ssa not in ssa_to_buf
                or src_layout is None
                or res_layout is None
                or src_layout.needs_flatten
                or res_layout.needs_flatten
                or (src_layout.flat_extent, src_layout.elem) != (res_layout.flat_extent, res_layout.elem)
            ):
                raise Rejected(
                    "memref.cast in @pipeline must preserve static rank-1 shape and element type",
                    code="invalid_pipeline_op",
                )
            ssa_to_buf[res_ssa] = ssa_to_buf[src_ssa]
        elif oname == "func.call":
            callee = op["attributes"].get("callee", {}).get("value")
            if not callee or callee == "pipeline" or callee not in funcs:
                raise Rejected(f"func.call references unknown stage symbol @{callee}", code="parse_error")
            stage_attr = op["attributes"].get("kcert.stage")
            if stage_attr is not None:
                sid = stage_attr["value"]
            else:
                sid = f"s{len(stages)}"
            if not re.fullmatch(r"[A-Za-z0-9_.-]+", sid):
                raise Rejected(f"Invalid stage ID {sid!r}", code="parse_error")
            if sid in used_stage_ids:
                raise Rejected(
                    f"Duplicate stage ID {sid!r} in @pipeline",
                    code="duplicate_stage",
                    diagnostic={"code": "duplicate_stage", "detail": f"Duplicate stage ID {sid!r}"},
                )
            used_stage_ids.add(sid)
            call_args: list[dict[str, Any]] = []
            call_idx_bounds: dict[int, tuple[int, int]] = {}
            for arg_pos, (opnd_id, _) in enumerate(op["operands"]):
                if opnd_id in ssa_to_buf:
                    call_args.append({"kind": "buffer", "buf": ssa_to_buf[opnd_id]})
                elif opnd_id in ssa_to_idx:
                    idx_info = copy.deepcopy(ssa_to_idx[opnd_id])
                    call_args.append(idx_info)
                    if idx_info.get("kind") == "index":
                        ik = idx_info.get("index_kind")
                        if ik == "const":
                            cv = int(idx_info["value"])
                            call_idx_bounds[arg_pos] = (cv, cv)
                        elif ik == "arg" and scalar_bounds is not None:
                            pb = scalar_bounds.get(int(idx_info["param"]))
                            if pb is not None:
                                call_idx_bounds[arg_pos] = pb
                        elif ik == "scaled" and scalar_bounds is not None:
                            pb = scalar_bounds.get(int(idx_info["param"]))
                            st_v = int(idx_info["stride"])
                            if pb is not None and st_v >= 0:
                                call_idx_bounds[arg_pos] = (pb[0] * st_v, pb[1] * st_v)
                else:
                    raise Rejected(f"Unsupported argument passed to @{callee} in stage {sid!r}", code="invalid_pipeline_op")
            stage_call_bounds.setdefault(callee, []).append(call_idx_bounds)
            stages.append(
                {
                    "id": sid,
                    "symbol": callee,
                    "args": call_args,
                    "reads": [],
                    "writes": [],
                    "policy": "exact",
                    "schedule": [],
                    "labels": {},
                }
            )
        else:
            raise Rejected(
                f"Operation {oname!r} is not permitted inside @pipeline",
                code="invalid_pipeline_op",
                diagnostic={"code": "invalid_pipeline_op", "detail": f"Disallowed op {oname!r} in @pipeline"},
            )

    stage_symbols: dict[str, dict[str, Any]] = {}
    stage_labels_by_sym: dict[str, dict[str, list[int]]] = {}
    stage_rw_by_sym: dict[str, tuple[list[int], list[int]]] = {}
    for sym, op in funcs.items():
        if sym == "pipeline":
            continue
        calls = stage_call_bounds.get(sym, [])
        merged_bounds: dict[int, tuple[int, int]] | None = None
        if calls:
            common_keys = set(calls[0].keys())
            for c_b in calls[1:]:
                common_keys &= set(c_b.keys())
            merged_bounds = {
                k: (min(c_b[k][0] for c_b in calls), max(c_b[k][1] for c_b in calls))
                for k in common_keys
            }
        _, norm, labels, reads, writes = normalize_stage_func(
            op,
            text_binding=receipt,
            flattening_out=flattening_log,
            allow_subview_offset=True,
            param_bounds=merged_bounds,
        )
        stage_symbols[sym] = norm
        stage_labels_by_sym[sym] = labels
        stage_rw_by_sym[sym] = (reads, writes)
    if flattening_log:
        receipt["memref_flattening"] = flattening_log

    for st in stages:
        callee = st["symbol"]
        reads, writes = stage_rw_by_sym[callee]
        st["reads"] = list(reads)
        st["writes"] = list(writes)
        st["labels"] = copy.deepcopy(stage_labels_by_sym[callee])

    program_ir = {
        "schema": "kcert.program/v1",
        "public_arity": len(public_params),
        "public_params": public_params,
        "buffers": buffers,
        "stages": stages,
        "symbols": stage_symbols,
    }
    return program_ir, receipt


def _wrap_single_stage_program(
    sym: str,
    norm: dict[str, Any],
    labels: dict[str, list[int]],
    reads: list[int],
    writes: list[int],
    receipt: dict[str, Any],
) -> dict[str, Any]:
    public_params: list[dict[str, Any]] = []
    buffers: list[dict[str, Any]] = []
    call_args: list[dict[str, Any]] = []
    for pos, (_, ty_str) in enumerate(norm["parameters"]):
        mem = parse_memref_type(ty_str)
        if mem is not None:
            ext, elem = mem
            b_idx = len(buffers)
            b_name = f"arg{pos}"
            buffers.append({"kind": "public", "name": b_name, "param": pos, "elem": elem, "extent": ext})
            public_params.append({"param": pos, "kind": "memref", "name": b_name, "elem": elem, "extent": ext})
            call_args.append({"kind": "buffer", "buf": b_idx})
        elif ty_str == "index":
            p_name = f"arg{pos}"
            public_params.append({"param": pos, "kind": "index", "name": p_name})
            call_args.append({"kind": "index", "index_kind": "arg", "param": pos})
        elif ty_str in ("f32", "f16", "bf16"):
            p_name = f"arg{pos}"
            public_params.append({"param": pos, "kind": "float", "name": p_name, "elem": ty_str})
            call_args.append({"kind": "float", "param": pos})
        else:
            raise Rejected(f"Unsupported single-kernel parameter type {ty_str!r}", code="unsupported_type")
    return {
        "schema": "kcert.program/v1",
        "public_arity": len(public_params),
        "public_params": public_params,
        "buffers": buffers,
        "stages": [
            {
                "id": sym,
                "symbol": sym,
                "args": call_args,
                "reads": list(reads),
                "writes": list(writes),
                "policy": "exact",
                "schedule": [],
                "labels": copy.deepcopy(labels),
            }
        ],
        "symbols": {sym: norm},
    }


def resolve_buffer_info(buffers: list[dict[str, Any]], buf_idx: int) -> dict[str, Any]:
    b = buffers[buf_idx]
    if b["kind"] == "public":
        return {"root": buf_idx, "is_internal": False, "param": b["param"], "elem": b["elem"], "offset": 0, "len": b["extent"]}
    if b["kind"] == "internal":
        return {"root": buf_idx, "is_internal": True, "alloc_id": b["alloc_id"], "elem": b["elem"], "offset": 0, "len": b["extent"]}
    base = resolve_buffer_info(buffers, b["base"])
    return {
        "root": base["root"],
        "is_internal": base["is_internal"],
        "param": base.get("param"),
        "alloc_id": base.get("alloc_id"),
        "elem": base["elem"],
        "offset": base["offset"] + b["offset"],
        "len": b["len"],
    }


# ---------------------------------------------------------------------------
# Clean MLIR pretty-printer for s.mlir() and s.mlir(stage=...)
# ---------------------------------------------------------------------------
_CMPF_PREDS = {
    0: "false",
    1: "oeq",
    2: "ogt",
    3: "oge",
    4: "olt",
    5: "ole",
    6: "one",
    7: "ord",
    8: "ueq",
    9: "ugt",
    10: "uge",
    11: "ult",
    12: "ule",
    13: "une",
    14: "uno",
    15: "true",
}
_CMPI_PREDS = {
    0: "eq",
    1: "ne",
    2: "slt",
    3: "sle",
    4: "sgt",
    5: "sge",
    6: "ult",
    7: "ule",
    8: "ugt",
    9: "uge",
}
_CAST_OPS = frozenset(
    {
        "arith.index_cast",
        "arith.index_castui",
        "arith.sitofp",
        "arith.uitofp",
        "arith.fptosi",
        "arith.fptoui",
        "arith.extsi",
        "arith.extui",
        "arith.trunci",
        "arith.extf",
        "arith.truncf",
        "arith.bitcast",
    }
)


def _format_op_pretty(
    op: dict[str, Any],
    indent: str,
    label_by_path: dict[tuple[int, ...], str],
    path: tuple[int, ...],
    param_ty_overrides: dict[int, str] | None = None,
) -> list[str]:
    name = op["name"]
    res_str = ", ".join(f"%v{r[0]}" for r in op["results"])
    prefix = f"{res_str} = " if res_str else ""
    opnds = [f"%v{o[0]}" for o in op["operands"]]
    opnd_tys = [o[1] for o in op["operands"]]
    res_tys = [r[1] for r in op["results"]]
    attrs = op.get("attributes", {})
    lbl = label_by_path.get(path)
    if lbl is None and "kcert.id" in attrs:
        lbl_attr = attrs["kcert.id"]
        lbl = lbl_attr["value"] if isinstance(lbl_attr, dict) else str(lbl_attr)
    lbl_suffix = f' {{kcert.id = "{lbl}"}}' if lbl else ""
    overrides = param_ty_overrides or {}

    if name in ("gpu.return", "func.return"):
        return [f"{indent}return"]
    if name == "scf.yield":
        if opnds:
            return [f"{indent}scf.yield {', '.join(opnds)} : {', '.join(opnd_tys)}"]
        return []
    if name == "arith.constant":
        val = attrs["value"]
        if val["kind"] == "integer":
            if val["type"] == "i1":
                lit = "true" if val["value"] else "false"
                return [f"{indent}{prefix}arith.constant {lit}"]
            return [f"{indent}{prefix}arith.constant {val['value']} : {val['type']}"]
        if val["kind"] == "floating":
            width = 2 * ELEM_BYTES[val["type"]]
            return [f"{indent}{prefix}arith.constant 0x{val['raw']:0{width}X} : {val['type']}"]
    if name == "memref.load":
        mty = overrides.get(op["operands"][0][0], opnd_tys[0])
        return [f"{indent}{prefix}memref.load {opnds[0]}[{', '.join(opnds[1:])}] : {mty}{lbl_suffix}"]
    if name == "memref.store":
        mty = overrides.get(op["operands"][1][0], opnd_tys[1])
        return [f"{indent}memref.store {opnds[0]}, {opnds[1]}[{', '.join(opnds[2:])}] : {mty}{lbl_suffix}"]
    if name == "scf.for":
        reg = op["regions"][0]
        iv = f"%v{reg['arguments'][0][0]}"
        iter_args = reg["arguments"][1:]
        iter_init = opnds[3:]
        iter_clause = ""
        if iter_args:
            pairs = ", ".join(f"%v{a[0]} = {ini}" for a, ini in zip(iter_args, iter_init))
            iter_clause = f" iter_args({pairs}) -> ({', '.join(res_tys)})"
        lines = [f"{indent}{prefix}scf.for {iv} = {opnds[0]} to {opnds[1]} step {opnds[2]}{iter_clause} {{"]
        for ci, child in enumerate(reg["operations"]):
            lines.extend(_format_op_pretty(child, indent + "  ", label_by_path, path + (ci,), overrides))
        lines.append(f"{indent}}}{lbl_suffix}")
        return lines
    if name == "scf.if":
        res_clause = f" -> ({', '.join(res_tys)})" if res_tys else ""
        lines = [f"{indent}{prefix}scf.if {opnds[0]}{res_clause} {{"]
        for ci, child in enumerate(op["regions"][0]["operations"]):
            lines.extend(_format_op_pretty(child, indent + "  ", label_by_path, path + (0, ci), overrides))
        if len(op["regions"]) > 1 and op["regions"][1]["operations"]:
            else_lines: list[str] = []
            for ci, child in enumerate(op["regions"][1]["operations"]):
                else_lines.extend(_format_op_pretty(child, indent + "  ", label_by_path, path + (1, ci), overrides))
            if else_lines:
                lines.append(f"{indent}}} else {{")
                lines.extend(else_lines)
        lines.append(f"{indent}}}{lbl_suffix}")
        return lines
    if name == "arith.cmpf":
        pred_val = attrs["predicate"]["value"]
        pred_name = _CMPF_PREDS.get(pred_val, str(pred_val))
        return [f"{indent}{prefix}arith.cmpf {pred_name}, {', '.join(opnds)} : {opnd_tys[0]}{lbl_suffix}"]
    if name == "arith.cmpi":
        pred_val = attrs["predicate"]["value"]
        pred_name = _CMPI_PREDS.get(pred_val, str(pred_val))
        return [f"{indent}{prefix}arith.cmpi {pred_name}, {', '.join(opnds)} : {opnd_tys[0]}{lbl_suffix}"]
    if name in _CAST_OPS and opnd_tys and res_tys:
        return [f"{indent}{prefix}{name} {opnds[0]} : {opnd_tys[0]} to {res_tys[0]}{lbl_suffix}"]
    if name.startswith(("arith.", "math.")):
        ty_tail = res_tys[0] if res_tys else (opnd_tys[0] if opnd_tys else "")
        extra_attr = ""
        if "kcert.arithmetic" in attrs:
            extra_attr = f' {{kcert.arithmetic = "{attrs["kcert.arithmetic"]["value"]}"}}'
        return [f"{indent}{prefix}{name} {', '.join(opnds)}{extra_attr} : {ty_tail}{lbl_suffix}"]
    return [f'{indent}{prefix}"{name}"({", ".join(opnds)}) : ({", ".join(opnd_tys)}) -> ({", ".join(res_tys)}){lbl_suffix}']


def format_stage_mlir(
    symbol: str,
    norm: dict[str, Any],
    labels: dict[str, list[int]] | None = None,
    *,
    param_ty_overrides: dict[int, str] | None = None,
) -> str:
    label_by_path = {tuple(p): lbl for lbl, p in (labels or {}).items()}
    overrides = param_ty_overrides or {}
    params = ", ".join(f"%v{b[0]}: {overrides.get(b[0], b[1])}" for b in norm["parameters"])
    lines = [f"  func.func @{symbol}({params}) {{"]
    for i, op in enumerate(norm["body"]["operations"]):
        lines.extend(_format_op_pretty(op, "    ", label_by_path, (i,), overrides))
    lines.append("  }")
    return "\n".join(lines)


def _extract_gpu_func_lines(emission_text: str) -> list[str]:
    """Extract indented gpu.func block(s) from a checked GPU module emission string (zero regex).

    Accepts both the custom (`gpu.func @k(...) kernel {`) and the generic
    (`"gpu.func"() <{...}> ({`) spellings; the checked emitter prints generic
    MLIR, so dropping its `builtin.module`/`gpu.module` wrapper is what keeps the
    kernel visible to `gpu.launch_func @device::@k`.
    """
    lines = emission_text.splitlines()
    out: list[str] = []
    i = 0
    while i < len(lines):
        stripped = lines[i].lstrip()
        if stripped.startswith("gpu.func ") or stripped.startswith('"gpu.func"('):
            base_indent = len(lines[i]) - len(stripped)
            depth = 0
            block: list[str] = []
            while i < len(lines):
                ln = lines[i]
                depth += ln.count("{") - ln.count("}")
                if ln.strip():
                    rem = ln[base_indent:] if len(ln) >= base_indent and ln[:base_indent].isspace() else ln.lstrip()
                    block.append("    " + rem)
                else:
                    block.append("")
                i += 1
                if depth <= 0:
                    break
            if out:
                out.append("")
            out.extend(block)
            continue
        i += 1
    if out:
        return out
    return ["    " + ln.lstrip() for ln in lines if ln.strip()]


def format_program_mlir(
    program_ir: dict[str, Any],
    stage: str | None = None,
    *,
    stage_emissions: dict[str, str] | None = None,
) -> str:
    if stage is not None:
        st = next((s for s in program_ir["stages"] if s["id"] == stage), None)
        if st is None:
            raise Rejected(
                f"Unknown stage {stage!r}",
                code="unknown_stage",
                diagnostic={"code": "unknown_stage", "stage": stage},
            )
        if st.get("kind") == "native_launch" and "emission" in st:
            em = str(st["emission"])
            return em if em.endswith("\n") else em + "\n"
        if stage_emissions and st["id"] in stage_emissions:
            em = str(stage_emissions[st["id"]])
            return em if em.endswith("\n") else em + "\n"
        return format_stage_mlir(st["symbol"], program_ir["symbols"][st["symbol"]], st.get("labels")) + "\n"

    def _is_lowered(st: dict[str, Any]) -> bool:
        return st.get("kind") == "native_launch" or bool(st.get("schedule"))

    has_lowered = any(_is_lowered(st) for st in program_ir["stages"])
    if has_lowered:
        lines = ['module attributes {gpu.container_module, kcert.schema = "kcert.program/v1"} {']
    else:
        lines = ['module attributes {kcert.schema = "kcert.program/v1"} {']

    # Format @pipeline header
    pub_params = program_ir["public_params"]
    param_strs = []
    for p in pub_params:
        if p["kind"] == "memref":
            param_strs.append(f"%{p['name']}: memref<{p['extent']}x{p['elem']}>")
        elif p["kind"] == "float":
            param_strs.append(f"%{p['name']}: {p['elem']}")
        else:
            param_strs.append(f"%{p['name']}: index")
    lines.append(f"  func.func @pipeline({', '.join(param_strs)}) {{")

    # Emit constants, scaled index args, allocs, subviews, and layout casts before calls
    const_lines: list[str] = []
    scaled_lines: list[str] = []
    alloc_lines: list[str] = []
    subview_lines: list[str] = []
    cast_lines: list[str] = []
    call_lines: list[str] = []

    used_ssa_names: set[str] = {p["name"] for p in pub_params} | {b["name"] for b in program_ir["buffers"]}

    def fresh_ssa(base: str) -> str:
        cand = base
        idx_s = 0
        while cand in used_ssa_names:
            cand = f"{base}_{idx_s}"
            idx_s += 1
        used_ssa_names.add(cand)
        return f"%{cand}"

    const_ssa: dict[int, str] = {}
    scaled_ssa: dict[tuple[int, int], str] = {}
    smem_const_ssa: dict[int, str] = {}
    cast_ssa: dict[int, tuple[str, str]] = {}

    def ensure_const(val: int) -> str:
        if val not in const_ssa:
            cname = fresh_ssa(f"c{val}")
            const_ssa[val] = cname
            const_lines.append(f"    {cname} = arith.constant {val} : index")
        return const_ssa[val]

    def ensure_i32_const(val: int) -> str:
        if val not in smem_const_ssa:
            cname = fresh_ssa(f"smem_{val}")
            smem_const_ssa[val] = cname
            const_lines.append(f"    {cname} = arith.constant {val} : i32")
        return smem_const_ssa[val]

    def ensure_scaled(param: int, stride: int) -> str:
        key = (param, stride)
        if key not in scaled_ssa:
            c_ssa = ensure_const(stride)
            p_name = pub_params[param]["name"]
            sname = fresh_ssa(f"scaled_{p_name}_{stride}")
            scaled_ssa[key] = sname
            scaled_lines.append(f"    {sname} = arith.muli %{p_name}, {c_ssa} : index")
        return scaled_ssa[key]

    # Collect referenced internal / subview buffers
    used_bufs: set[int] = set()
    for st in program_ir["stages"]:
        for a in st["args"]:
            if a["kind"] == "buffer":
                cur = a["buf"]
                while cur not in used_bufs:
                    used_bufs.add(cur)
                    b = program_ir["buffers"][cur]
                    if b["kind"] == "subview":
                        cur = b["base"]
                    else:
                        break

    # Determine which parameters of each serial symbol ever receive a subview
    sym_subview_params: dict[str, set[int]] = {}
    for st in program_ir["stages"]:
        if _is_lowered(st):
            continue
        sym = st["symbol"]
        sp = sym_subview_params.setdefault(sym, set())
        for pi, a in enumerate(st["args"]):
            if a["kind"] == "buffer" and program_ir["buffers"][a["buf"]]["kind"] == "subview":
                sp.add(pi)

    buf_names: dict[int, str] = {}
    buf_types: dict[int, str] = {}
    for bi, b in enumerate(program_ir["buffers"]):
        bname = f"%{b['name']}"
        buf_names[bi] = bname
        if b["kind"] == "public":
            buf_types[bi] = f"memref<{b['extent']}x{b['elem']}>"
        elif b["kind"] == "internal":
            ty = f"memref<{b['extent']}x{b['elem']}>"
            buf_types[bi] = ty
            if bi in used_bufs:
                alloc_lines.append(f"    {bname} = memref.alloc() : {ty}")
        elif b["kind"] == "subview":
            rb = resolve_buffer_info(program_ir["buffers"], bi)
            base_ty = buf_types[b["base"]]
            sub_ty = f"memref<{b['len']}x{rb['elem']}, strided<[1], offset: ?>>"
            buf_types[bi] = sub_ty
            if bi in used_bufs:
                off_ssa = ensure_const(int(b["offset"]))
                subview_lines.append(
                    f"    {bname} = memref.subview {buf_names[b['base']]}[{off_ssa}][{b['len']}][1] : {base_ty} to {sub_ty}"
                )

    def ensure_strided_cast(bi: int) -> tuple[str, str]:
        if bi not in cast_ssa:
            b = program_ir["buffers"][bi]
            src_ty = buf_types[bi]
            rb = resolve_buffer_info(program_ir["buffers"], bi)
            dst_ty = f"memref<{rb['len']}x{rb['elem']}, strided<[1], offset: ?>>"
            cname = fresh_ssa(f"cast_{b['name']}")
            cast_lines.append(f"    {cname} = memref.cast {buf_names[bi]} : {src_ty} to {dst_ty}")
            cast_ssa[bi] = (cname, dst_ty)
        return cast_ssa[bi]

    for st in program_ir["stages"]:
        arg_ssas: list[str] = []
        arg_tys: list[str] = []
        is_low = _is_lowered(st)
        sv_params = sym_subview_params.get(st["symbol"], set()) if not is_low else set()
        for pi, a in enumerate(st["args"]):
            if a["kind"] == "buffer":
                bi = a["buf"]
                if (not is_low) and (pi in sv_params) and program_ir["buffers"][bi]["kind"] != "subview":
                    c_ssa, c_ty = ensure_strided_cast(bi)
                    arg_ssas.append(c_ssa)
                    arg_tys.append(c_ty)
                else:
                    arg_ssas.append(buf_names[bi])
                    arg_tys.append(buf_types[bi])
            elif a["kind"] == "float":
                p = pub_params[a["param"]]
                arg_ssas.append(f"%{p['name']}")
                arg_tys.append(p["elem"])
            else:
                ik = a["index_kind"]
                if ik == "const":
                    arg_ssas.append(ensure_const(a["value"]))
                elif ik == "arg":
                    arg_ssas.append(f"%{pub_params[a['param']]['name']}")
                elif ik == "scaled":
                    arg_ssas.append(ensure_scaled(a["param"], a["stride"]))
                arg_tys.append("index")
        pol_attr = f', kcert.policy = "{st["policy"]}"' if st.get("policy", "exact") != "exact" else ""
        if not is_low:
            call_lines.append(
                f'    func.call @{st["symbol"]}({", ".join(arg_ssas)}) {{kcert.stage = "{st["id"]}"{pol_attr}}} : ({", ".join(arg_tys)}) -> ()'
            )
        else:
            launch = st.get("launch") or {"grid": [1, 1, 1], "block": [1, 1, 1], "dynamic_smem": 0}
            gx, gy, gz = (ensure_const(int(v)) for v in launch["grid"])
            bx, by, bz = (ensure_const(int(v)) for v in launch["block"])
            smem = int(launch.get("dynamic_smem", 0))
            smem_clause = f"dynamic_shared_memory_size {ensure_i32_const(smem)} " if smem > 0 else ""
            args_str = ", ".join(f"{s} : {t}" for s, t in zip(arg_ssas, arg_tys))
            sym_ast = program_ir.get("symbols", {}).get(st["symbol"])
            launch_sym = (
                str(sym_ast["kernel_symbol"])
                if st.get("kind") != "native_launch"
                and isinstance(sym_ast, dict)
                and sym_ast.get("kernel_symbol")
                else st["symbol"]
            )
            call_lines.append(
                f'    gpu.launch_func @device::@{launch_sym} blocks in ({gx}, {gy}, {gz}) threads in ({bx}, {by}, {bz}) {smem_clause}args({args_str}) {{kcert.stage = "{st["id"]}"{pol_attr}}}'
            )

    lines.extend(const_lines)
    lines.extend(scaled_lines)
    lines.extend(alloc_lines)
    lines.extend(subview_lines)
    lines.extend(cast_lines)
    lines.extend(call_lines)
    lines.append("    return")
    lines.append("  }")

    emitted_syms: set[str] = set()
    for st in program_ir["stages"]:
        if _is_lowered(st):
            continue
        sym = st["symbol"]
        if sym in emitted_syms:
            continue
        emitted_syms.add(sym)
        norm_sym = program_ir["symbols"][sym]
        sv_params = sym_subview_params.get(sym, set())
        ty_overrides: dict[int, str] = {}
        for pi in sv_params:
            if pi < len(norm_sym["parameters"]):
                p_ssa, p_ty = norm_sym["parameters"][pi]
                mem = parse_memref_type(p_ty)
                if mem is not None:
                    ext, elem = mem
                    ty_overrides[p_ssa] = f"memref<{ext}x{elem}, strided<[1], offset: ?>>"
        lines.append("")
        lines.append(format_stage_mlir(sym, norm_sym, st.get("labels"), param_ty_overrides=ty_overrides or None))

    if has_lowered:
        lines.append("")
        lines.append("  gpu.module @device {")
        emitted_gpu: set[tuple[str, str]] = set()
        # Stages that reuse one symbol (e.g. conv0/conv1 -> @conv2d) can carry distinct
        # stage identities yet emit the same kernel text; print such a kernel once so the
        # gpu.module keeps unique symbols.
        emitted_text: dict[str, list[list[str]]] = {}
        first_gpu = True
        for st in program_ir["stages"]:
            if not _is_lowered(st):
                continue
            key = (st["symbol"], str(st.get("stage_identity", st["id"])))
            if key in emitted_gpu:
                continue
            emitted_gpu.add(key)
            em_text = st.get("emission")
            if em_text is None and stage_emissions is not None:
                em_text = stage_emissions.get(st["id"])
            if em_text:
                func_lines = _extract_gpu_func_lines(str(em_text))
            else:
                func_lines = [f'    gpu.func @{st["symbol"]}() kernel {{ gpu.return }}']
            seen = emitted_text.setdefault(st["symbol"], [])
            if func_lines in seen:
                continue
            seen.append(func_lines)
            if not first_gpu:
                lines.append("")
            first_gpu = False
            lines.extend(func_lines)
        lines.append("  }")

    lines.append("}")
    return "\n".join(lines) + "\n"


def parse_extended_program_mlir(
    source: bytes | str,
    *,
    pins_path: Path = PINS,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Parse real MLIR text into an ExtendedSourceIR descriptor + normalization receipt.

    Uses the pinned `mlir-opt --mlir-print-op-generic --mlir-print-local-scope`
    and `kcert._mlir_parser.extract_extended_descriptor`.
    """
    from kcert._mlir_parser import ConversionError, extract_extended_descriptor

    raw = source.encode("utf-8") if isinstance(source, str) else bytes(source)
    canonical, receipt = _run_mlir_opt(raw, pins_path=pins_path)
    try:
        descriptor = extract_extended_descriptor(canonical.decode("ascii"))
    except (ConversionError, UnicodeDecodeError) as exc:
        msg = str(exc)
        code = "missing_variant_bound" if "missing_variant_bound" in msg else "extended_parse_rejected"
        raise Rejected(msg, code=code, diagnostic={"code": code, "detail": msg}) from exc
    receipt["extended_family"] = descriptor["family"]
    receipt["descriptor_sha256"] = sha256_bytes(
        json.dumps(descriptor, sort_keys=True, separators=(",", ":")).encode("utf-8")
    )
    return descriptor, receipt

