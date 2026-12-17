"""Restricted structural conversion after the pinned MLIR parser.

The converter rejects unknown syntax and retains types, operand order, and
attributes. Parser and conversion correspondence are external premises; this
module does not assert a theorem about its own implementation.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
from typing import Any

from kcert._floating_literals import floating_literal_bits
from runtime import toolchain
from runtime.toolchain import PINS
from runtime.file_digest import file_memo, file_sha256

ROOT = Path(__file__).resolve().parents[1]
MAX_SOURCE_TOKENS = 500000
TOKEN = re.compile(r'\s+|//[^\n]*|"(?:[^"\\]|\\.)*"|->|[%^][A-Za-z0-9_.$-]+(?:#[0-9]+)?|[(){}<>:=,]|[^\s(){}<>:=,"]+')


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class ConversionError(ValueError):
    pass


class Parser:
    def __init__(self, text: str, *, emitted_gpu_axes: bool = False, allow_extended: bool = False):
        self.emitted_gpu_axes = emitted_gpu_axes
        self.allow_extended = allow_extended
        self.tokens: list[str] = []
        position = 0
        for match in TOKEN.finditer(text):
            if match.start() != position:
                raise ConversionError("Unrecognized MLIR bytes")
            position = match.end()
            token = match.group()
            if not token.isspace() and not token.startswith("//"):
                self.tokens.append(token)
        if position != len(text) or len(self.tokens) > MAX_SOURCE_TOKENS:
            raise ConversionError("Unrecognized or excessive MLIR text")
        self.position = 0
        self.ssa: dict[str, tuple[int, str]] = {}
        self.ssa_groups: set[str] = set()
        self.site = 0
        self.next_ssa = 0

    def peek(self) -> str | None:
        return self.tokens[self.position] if self.position < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        token = self.peek()
        if token is None or expected is not None and token != expected:
            raise ConversionError(f"Expected {expected!r}, found {token!r}")
        self.position += 1
        return token

    def quoted(self) -> str:
        token = self.take()
        if not token.startswith('"'):
            raise ConversionError("Expected a quoted operation or symbol")
        value = json.loads(token)
        if not isinstance(value, str) or not value.isascii():
            raise ConversionError("Only ASCII source names are supported")
        return value

    def ty(self) -> str:
        value = self.take()
        allowed_floats = ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32", "f64") if self.allow_extended else ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32")
        if value in allowed_floats or re.fullmatch(r"i(?:1|8|16|32|64)", value):
            return value
        if value == "memref":
            self.take("<")
            shape = self.take()
            self.take(">")
            elem_pat = r"(?:i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32|f64)" if self.allow_extended else r"(?:i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32)"
            if not re.fullmatch(rf"[0-9]+x{elem_pat}", shape):
                raise ConversionError("Only static rank-one integer, FP16, or FP32 identity memrefs are supported")
            return f"memref<{shape}>"
        raise ConversionError(f"Unsupported source type {value!r}")

    def types(self) -> list[str]:
        self.take("(")
        result = []
        if self.peek() != ")":
            while True:
                result.append(self.ty())
                if self.peek() != ",":
                    break
                self.take(",")
        self.take(")")
        return result

    def attributes(self) -> dict[str, Any]:
        self.take("{")
        result: dict[str, Any] = {}
        while self.peek() != "}":
            key = self.take()
            if key in result:
                raise ConversionError("Duplicate source attribute")
            if self.peek() != "=":
                result[key] = {"kind": "unit"}
            else:
                self.take("=")
                value = self.peek()
                if value and value.startswith('"'):
                    result[key] = {"kind": "string", "value": self.quoted()}
                elif key == "function_type":
                    inputs = self.types()
                    self.take("->")
                    result[key] = {"kind": "function_type", "inputs": inputs, "outputs": self.types()}
                elif value == "#llvm.loop_annotation":
                    if key != "loop_annotation":
                        raise ConversionError("Unsupported LLVM loop annotation key")
                    self.take(); self.take("<"); self.take("unroll"); self.take("=")
                    self.take("<"); self.take("count"); self.take("=")
                    count = self.integer(); self.take(":"); self.take("i32")
                    self.take(">"); self.take(">")
                    result[key] = {"kind": "loop_unroll_count", "count": count}
                elif value == "#arith.overflow":
                    self.take(); self.take("<")
                    flag = self.take(); self.take(">")
                    if flag != "none":
                        raise ConversionError("Unsupported integer overflow flags")
                    result[key] = {"kind": "overflow", "nsw": False, "nuw": False}
                elif value == "#arith.fastmath":
                    self.take(); self.take("<")
                    flag = self.take(); self.take(">")
                    if key != "fastmath" or flag != "none":
                        raise ConversionError("Floating-point fast-math flags are excluded")
                    result[key] = {"kind": "fastmath", "flags": []}
                elif value == "#gpu":
                    self.take(); self.take("<"); self.take("dim")
                    axis = self.take(); self.take(">")
                    if key != "dimension" or axis not in (("x", "y", "z") if self.emitted_gpu_axes else ("x",)):
                        raise ConversionError("Only the modeled GPU x dimension is supported")
                    result[key] = {"kind": "dimension", "axis": axis}
                elif value == "array":
                    self.take(); self.take("<"); self.take("i32"); self.take(":")
                    dimensions = [self.integer()]
                    while self.peek() == ",":
                        self.take(); dimensions.append(self.integer())
                    self.take(">")
                    result[key] = {"kind": "dimensions", "value": dimensions}
                else:
                    literal = self.take()
                    if literal in ("true", "false") and self.peek() != ":":
                        ty = "i1"
                    else:
                        self.take(":")
                        ty = self.ty()
                    if ty == "f64" and self.allow_extended:
                        if key != "value":
                            raise ConversionError("Unsupported floating attribute")
                        try:
                            fval = float.fromhex(literal) if literal.lower().startswith(("0x", "-0x", "+0x")) else float(literal)
                            raw = struct.unpack(">Q", struct.pack(">d", fval))[0]
                        except ValueError as error:
                            raise ConversionError(str(error)) from error
                        result[key] = {"kind": "floating", "raw": raw, "type": ty}
                    elif ty in ("f16", "bf16", "f8E4M3FN", "f8E5M2", "f32"):
                        if key != "value":
                            raise ConversionError("Unsupported floating attribute")
                        try:
                            raw = floating_literal_bits(literal, ty)
                        except ValueError as error:
                            raise ConversionError(str(error)) from error
                        result[key] = {"kind": "floating", "raw": raw, "type": ty}
                    elif ty == "i1" and literal in ("true", "false"):
                        result[key] = {"kind": "integer", "value": int(literal == "true"), "type": ty}
                    elif re.fullmatch(r"-?[0-9]+", literal):
                        result[key] = {"kind": "integer", "value": int(literal), "type": ty}
                    else:
                        raise ConversionError("Expected an integer literal")
            if self.peek() != ",":
                break
            self.take(",")
        self.take("}")
        return result

    def integer(self) -> int:
        value = self.take()
        if not re.fullmatch(r"-?[0-9]+", value):
            raise ConversionError("Expected an integer literal")
        return int(value)

    def define(self, name: str, ty: str) -> list[Any]:
        if not name.startswith("%") or name in self.ssa or name in self.ssa_groups:
            raise ConversionError("Duplicate or malformed SSA definition")
        binding = (self.next_ssa, ty)
        self.next_ssa += 1
        self.ssa[name] = binding
        return list(binding)

    def region(self) -> dict[str, Any]:
        self.take("{")
        outer_ssa, outer_groups = self.ssa, self.ssa_groups
        self.ssa, self.ssa_groups = outer_ssa.copy(), outer_groups.copy()
        arguments = []
        if self.peek() and self.peek().startswith("^"):
            self.take()
            self.take("(")
            if self.peek() != ")":
                while True:
                    name = self.take(); self.take(":")
                    arguments.append(self.define(name, self.ty()))
                    if self.peek() != ",":
                        break
                    self.take(",")
            self.take(")"); self.take(":")
        operations = []
        while self.peek() != "}":
            operations.append(self.operation())
        self.take("}")
        self.ssa, self.ssa_groups = outer_ssa, outer_groups
        return {"arguments": arguments, "operations": operations}

    def operation(self) -> dict[str, Any]:
        result_names = []
        result_groups = []
        if self.peek() and self.peek().startswith("%"):
            while True:
                result_name = self.take()
                if not re.fullmatch(r"%[A-Za-z0-9_.$-]+", result_name):
                    raise ConversionError("Malformed SSA result definition")
                count = 1
                grouped = self.peek() == ":"
                if grouped:
                    self.take(":"); count = self.integer()
                    if count <= 0 or count > 100000:
                        raise ConversionError("Unsupported SSA result group size")
                    result_groups.append(result_name)
                result_names.extend([f"{result_name}#{index}" for index in range(count)]
                                    if grouped else [result_name])
                if self.peek() != ",":
                    break
                self.take(",")
            self.take("=")
        name = self.quoted()
        self.take("(")
        operands = []
        if self.peek() != ")":
            while True:
                operand = self.take()
                if operand in self.ssa_groups:
                    operand += "#0"
                if operand not in self.ssa:
                    raise ConversionError("Missing SSA operand")
                operands.append(list(self.ssa[operand]))
                if self.peek() != ",":
                    break
                self.take(",")
        self.take(")")
        attributes = {}
        if self.peek() == "<":
            self.take(); attributes = self.attributes(); self.take(">")
        regions = []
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
            if attributes.keys() & extra.keys():
                raise ConversionError("Duplicate property and attribute")
            attributes.update(extra)
        self.take(":")
        input_types = self.types(); self.take("->")
        output_types = self.types() if self.peek() == "(" else [self.ty()]
        if [binding[1] for binding in operands] != input_types:
            raise ConversionError("Operand annotations disagree with SSA types")
        if len(result_names) != len(output_types):
            raise ConversionError("Result names and types have different arities")
        if name == "scf.for":
            scalar_floats = ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32", "f64") if self.allow_extended else ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32")
            scalar = lambda ty: ty in scalar_floats or re.fullmatch(r"i(?:1|8|16|32|64)", ty)
            if (len(input_types) != 3 + len(output_types) or input_types[:3] != ["index"] * 3
                    or input_types[3:] != output_types or not all(scalar(ty) for ty in output_types)
                    or len(regions) != 1
                    or [binding[1] for binding in regions[0]["arguments"]] != ["index"] + output_types
                    or not regions[0]["operations"]
                    or regions[0]["operations"][-1]["name"] != "scf.yield"
                    or [binding[1] for binding in regions[0]["operations"][-1]["operands"]] != output_types):
                raise ConversionError("Unsupported scalar loop carry shape")
        elif name == "scf.while" and self.allow_extended:
            if (len(regions) != 2
                    or not regions[0]["operations"]
                    or regions[0]["operations"][-1]["name"] != "scf.condition"
                    or not regions[1]["operations"]
                    or regions[1]["operations"][-1]["name"] != "scf.yield"):
                raise ConversionError("Malformed scf.while regions")
        elif name == "scf.if" and len(output_types) == 0 and len(regions) == 2:
            if not regions[1]["arguments"] and not regions[1]["operations"]:
                self.site += 1
                regions[1]["operations"].append(
                    {
                        "name": "scf.yield",
                        "operands": [],
                        "results": [],
                        "attributes": {},
                        "regions": [],
                        "site": self.site,
                    }
                )
        elif name == "scf.if" and len(output_types) > 1:
            scalar = lambda ty: ty in ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32") or re.fullmatch(r"i(?:1|8|16|32|64)", ty)
            if (input_types != ["i1"] or not all(scalar(ty) for ty in output_types)
                    or len(regions) != 2
                    or any(region["arguments"] or not region["operations"]
                           or region["operations"][-1]["name"] != "scf.yield"
                           or [binding[1] for binding in region["operations"][-1]["operands"]] != output_types
                           for region in regions)):
                raise ConversionError("Unsupported scalar conditional result shape")
        elif len(output_types) > 1:
            raise ConversionError("Multiple results require scalar scf.for or scf.if")
        for group in result_groups:
            if group in self.ssa or group in self.ssa_groups:
                raise ConversionError("Duplicate SSA result group")
            self.ssa_groups.add(group)
        results = [self.define(result_name, ty) for result_name, ty in zip(result_names, output_types)]
        if name == "arith.cmpf" and "predicate" in attributes:
            predicate = attributes["predicate"]
            allowed_preds = range(0, 16) if self.allow_extended else (2, 5, 14)
            if predicate not in ({"kind": "integer", "value": value, "type": "i64"}
                                 for value in allowed_preds):
                raise ConversionError("Only OGT, OLE and UNO floating predicates are supported")
            attributes["predicate"] = {"kind": "floating_predicate", "value": predicate["value"]}
        self.site += 1
        return {"name": name, "operands": operands, "results": results, "attributes": attributes,
                "regions": regions, "site": self.site}


def convert_canonical(text: str) -> dict[str, Any]:
    parser = Parser(text)
    module = parser.operation()
    if parser.peek() is not None:
        raise ConversionError("Extra source operations or trailing syntax")
    def envelope(op: dict[str, Any], name: str) -> list[dict[str, Any]]:
        if op["name"] != name or op["operands"] or op["results"] or len(op["regions"]) != 1 or op["regions"][0]["arguments"]:
            raise ConversionError("Unsupported module envelope")
        return op["regions"][0]["operations"]
    items = envelope(module, "builtin.module")
    if module["attributes"] != {"gpu.container_module": {"kind": "unit"}} or len(items) != 1:
        raise ConversionError("Expected one GPU container module")
    gpu = items[0]
    functions = envelope(gpu, "gpu.module")
    if set(gpu["attributes"]) != {"sym_name"} or gpu["attributes"]["sym_name"]["kind"] != "string" or len(functions) != 1:
        raise ConversionError("Expected one named GPU module and one function")
    function = functions[0]
    attrs = function["attributes"]
    allowed = {"function_type", "gpu.kernel", "sym_name", "workgroup_attributions", "known_block_size", "known_grid_size"}
    if function["name"] != "gpu.func" or function["operands"] or function["results"] or len(function["regions"]) != 1 or not set(attrs)<=allowed:
        raise ConversionError("Unsupported GPU function declaration")
    if attrs.get("gpu.kernel") != {"kind": "unit"} or attrs.get("workgroup_attributions") != {"kind": "integer", "value": 0, "type": "i64"}:
        raise ConversionError("The function must be a kernel without scratch attributions")
    signature = attrs.get("function_type", {})
    body = function["regions"][0]
    if signature.get("kind") != "function_type" or signature.get("outputs") != [] or signature.get("inputs") != [binding[1] for binding in body["arguments"]]:
        raise ConversionError("The function signature differs from its entry block")
    if attrs.get("sym_name", {}).get("kind") != "string":
        raise ConversionError("Missing function symbol")
    return {"schema": "kcert.normalized-source/v1", "gpu_symbol": gpu["attributes"]["sym_name"]["value"],
            "kernel_symbol": attrs["sym_name"]["value"], "parameters": body["arguments"], "body": body,
            "declarations": {key: value for key, value in attrs.items() if key in {"gpu.kernel", "known_block_size", "known_grid_size"}}}


def normalize_source(source: bytes, *, pins_path: Path = PINS) -> tuple[dict[str, Any], dict[str, Any]]:
    if not source or len(source) > 4*1024*1024:
        raise ConversionError("Source text is empty or exceeds the supported size")
    pins = json.loads(pins_path.read_text())
    try:
        tool = toolchain.tool_path("mlir_opt", pins)
        version = file_memo(tool, "--version", lambda: subprocess.run([str(tool), "--version"], check=True, capture_output=True).stdout.decode())
        toolchain.check_llvm_version(version, pins.get("tools", {}).get("llvm_mlir"), "mlir_opt", tool)
    except toolchain.ToolchainError as error:
        raise ConversionError(f"The MLIR parser version differs from the pins: {error}") from error
    # Local scope prints advisory LLVM attributes inline; aliases would escape
    # the restricted converter's module grammar and obscure retained metadata.
    result = subprocess.run([str(tool), "--mlir-print-op-generic", "--mlir-print-local-scope"], input=source, capture_output=True)
    if result.returncode:
        raise ConversionError(result.stderr.decode(errors="replace"))
    canonical = result.stdout
    normalized = convert_canonical(canonical.decode("ascii"))
    receipt = {"schema": "kcert.mlir-normalization/v1", "source_sha256": sha256(source),
               "canonical_sha256": sha256(canonical), "normalized_sha256": sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()),
               "parser": {"path": str(tool), "sha256": file_sha256(tool), "version": version},
               "pins_sha256": sha256(pins_path.read_bytes()),
               "converter_sha256": sha256(Path(__file__).read_bytes() + b"\0" + Path(__file__).with_name("_floating_literals.py").read_bytes()),
               "correspondence": "external-premise", "canonical_text": canonical.decode("ascii")}
    normalized["text_binding"] = {key: receipt[key] for key in ("source_sha256", "canonical_sha256", "pins_sha256", "converter_sha256")}
    normalized["text_binding"]["parser_sha256"] = receipt["parser"]["sha256"]
    receipt["normalized_sha256"] = sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())
    return normalized, receipt


_ATOMIC_RMW_KIND_MAP: dict[int, str] = {
    0: "addf",
    1: "addi",
    6: "maxs",
    10: "mins",
}

_EXT_F64_OP_NAMES: dict[str, str] = {
    "arith.addf": "addf",
    "arith.subf": "subf",
    "arith.mulf": "mulf",
    "arith.divf": "divf",
    "math.sqrt": "sqrt",
    "arith.cmpf": "cmpf",
    "arith.select": "select",
}


def _parse_rank1_memref_shape(ty: str) -> tuple[int, str] | None:
    m = re.fullmatch(r"memref<([0-9]+)x(i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32|f64)>", ty)
    if not m:
        return None
    return int(m.group(1)), m.group(2)


_EXT_F64_BOILERPLATE_OPS: frozenset[str] = frozenset({
    "arith.constant",
    "arith.addi",
    "arith.muli",
    "arith.cmpi",
    "arith.index_cast",
    "arith.index_castui",
    "memref.load",
    "memref.store",
    "scf.for",
    "scf.if",
    "scf.yield",
    "func.return",
    "gpu.return",
    "gpu.block_id",
    "gpu.block_dim",
    "gpu.thread_id",
})

_ATOMIC_RMW_EXPECTED_TY: dict[str, str] = {
    "addf": "f32",
    "addi": "i32",
    "maxs": "i32",
    "mins": "i32",
}


def extract_extended_descriptor(canonical_text: str) -> dict[str, Any]:
    """Extract a structured ExtendedSourceIR descriptor from canonical generic MLIR.

    Supports both `func.func` (host-style serial MLIR) and `gpu.module`/`gpu.func`
    envelopes, strictly validating:
      1. `bounded_while`: single `scf.while` with mandatory `kcert.variant_bound`,
         `arith.cmpi sgt` guard, explicit positive constant-RHS `arith.subi` decrement,
         `arith.addi` accumulation, and 2 matching `memref<Nxi32>` arguments
      2. `atomic_rmw`: single `memref.atomic_rmw` (`addf`/`addi`/`maxs`/`mins`) with
         exact matching element type (`f32` for `addf`, `i32` for `addi`/`maxs`/`mins`)
      3. `varlen_indirect`: `memref<(B+1)xi32>` `cu_seqlens` feeding `scf.for` bounds
         over `memref<Txf32>` with `arith.addf` reduction into `memref<Bxf32>`
      4. `f64`: exact `memref<Nxf64>` arity/shapes and single checked `f64` op
         (`addf`/`subf`/`mulf`/`divf`/`sqrt`/`cmpf ogt + select` or `dot`)
    """
    parser = Parser(canonical_text, emitted_gpu_axes=True, allow_extended=True)
    module = parser.operation()
    if parser.peek() is not None:
        raise ConversionError("Extra source operations or trailing syntax")
    if module["name"] != "builtin.module" or len(module["regions"]) != 1:
        raise ConversionError("Expected builtin.module envelope")
    top_ops = module["regions"][0]["operations"]
    func_op: dict[str, Any] | None = None
    for op in top_ops:
        if op["name"] == "func.func":
            func_op = op
            break
        if op["name"] == "gpu.module" and len(op["regions"]) == 1:
            for sub in op["regions"][0]["operations"]:
                if sub["name"] == "gpu.func":
                    func_op = sub
                    break
            if func_op is not None:
                break
    if func_op is None or len(func_op["regions"]) != 1:
        raise ConversionError("Expected a func.func or gpu.func kernel")

    attrs = func_op["attributes"]
    sym = attrs.get("sym_name", {}).get("value")
    if not isinstance(sym, str) or not sym:
        raise ConversionError("Missing function symbol")
    body = func_op["regions"][0]
    params: list[list[Any]] = body["arguments"]

    # Collect all operations and SSA definitions across nested regions.
    all_ops: list[dict[str, Any]] = []
    def_op_by_ssa: dict[int, dict[str, Any]] = {}
    int_const_by_ssa: dict[int, int] = {}

    def walk(region: dict[str, Any]) -> None:
        for op in region["operations"]:
            all_ops.append(op)
            for res in op["results"]:
                def_op_by_ssa[int(res[0])] = op
            if op["name"] == "arith.constant":
                val_attr = op["attributes"].get("value", {})
                if val_attr.get("kind") == "integer" and op["results"]:
                    int_const_by_ssa[int(op["results"][0][0])] = int(val_attr["value"])
            for subreg in op["regions"]:
                walk(subreg)

    walk(body)

    # 1. Check for scf.while (bounded_while family)
    while_ops = [op for op in all_ops if op["name"] == "scf.while"]
    if while_ops:
        if len(while_ops) != 1:
            raise ConversionError(
                f"bounded_while requires exactly 1 scf.while loop, found {len(while_ops)}"
            )
        wop = while_ops[0]
        bound_attr = wop["attributes"].get("kcert.variant_bound")
        if not isinstance(bound_attr, dict) or bound_attr.get("kind") != "integer":
            raise ConversionError(
                "missing_variant_bound: scf.while requires explicit integer kcert.variant_bound attribute"
            )
        max_iters = int(bound_attr["value"])

        # Require exact 2 memref<Nxi32> parameters with matching extent N > 0
        if len(params) != 2:
            raise ConversionError(
                f"bounded_while requires exactly 2 memref<Nxi32> arguments, found {len(params)}"
            )
        parsed_while_params = [_parse_rank1_memref_shape(p[1]) for p in params]
        if (
            any(ps is None or ps[1] != "i32" or ps[0] <= 0 for ps in parsed_while_params)
            or parsed_while_params[0][0] != parsed_while_params[1][0]  # type: ignore[index]
        ):
            raise ConversionError(
                "bounded_while requires 2 matching memref<Nxi32> arguments with N > 0"
            )
        n = parsed_while_params[0][0]  # type: ignore[index]

        # Validate `before` region: requires arith.cmpi sgt (%k, %c0) feeding scf.condition
        before_reg = wop["regions"][0]
        before_args = before_reg["arguments"]
        if len(before_args) != 2 or [a[1] for a in before_args] != ["i32", "i32"]:
            raise ConversionError("bounded_while before region must carry (i32, i32)")
        before_k_ssa = int(before_args[0][0])
        cond_op = before_reg["operations"][-1]
        if cond_op["name"] != "scf.condition" or len(cond_op["operands"]) != 3:
            raise ConversionError("bounded_while before region must terminate with scf.condition(%c) %k, %acc")
        cond_ssa = int(cond_op["operands"][0][0])
        cmp_op = def_op_by_ssa.get(cond_ssa)
        if (
            cmp_op is None
            or cmp_op["name"] != "arith.cmpi"
            or cmp_op["attributes"].get("predicate") != {"kind": "integer", "value": 4, "type": "i64"}
            or len(cmp_op["operands"]) != 2
            or int(cmp_op["operands"][0][0]) != before_k_ssa
            or int_const_by_ssa.get(int(cmp_op["operands"][1][0])) != 0
        ):
            raise ConversionError(
                "bounded_while condition must be `arith.cmpi sgt, %k, %c0 : i32`"
            )

        # Validate `do` region: requires explicit positive constant-RHS arith.subi decrement
        # on %kb and arith.addi accumulation on (%accb, %kb) yielded as (%next_k, %next_acc)
        do_reg = wop["regions"][1]
        do_args = do_reg["arguments"]
        if len(do_args) != 2 or [a[1] for a in do_args] != ["i32", "i32"]:
            raise ConversionError("bounded_while do region must carry (i32, i32)")
        do_k_ssa = int(do_args[0][0])
        do_acc_ssa = int(do_args[1][0])
        yield_op = do_reg["operations"][-1]
        if yield_op["name"] != "scf.yield" or len(yield_op["operands"]) != 2:
            raise ConversionError("bounded_while do region must yield (%next_k, %next_acc)")
        next_k_op = def_op_by_ssa.get(int(yield_op["operands"][0][0]))
        next_acc_op = def_op_by_ssa.get(int(yield_op["operands"][1][0]))
        if (
            next_k_op is None
            or next_k_op["name"] != "arith.subi"
            or len(next_k_op["operands"]) != 2
            or int(next_k_op["operands"][0][0]) != do_k_ssa
            or int(next_k_op["operands"][1][0]) not in int_const_by_ssa
        ):
            raise ConversionError(
                "bounded_while do region must decrement variant via `arith.subi %k, %cStep` with constant RHS"
            )
        step_dec = int_const_by_ssa[int(next_k_op["operands"][1][0])]
        if step_dec <= 0:
            raise ConversionError(
                f"bounded_while decrement step must be strictly positive, got {step_dec}"
            )
        if (
            next_acc_op is None
            or next_acc_op["name"] != "arith.addi"
            or len(next_acc_op["operands"]) != 2
            or {int(next_acc_op["operands"][0][0]), int(next_acc_op["operands"][1][0])} != {do_acc_ssa, do_k_ssa}
        ):
            raise ConversionError(
                "bounded_while do region must accumulate `arith.addi %acc, %k`"
            )

        return {
            "family": "bounded_while",
            "entry": sym,
            "params": {
                "n": n,
                "max_iters": max_iters,
                "step_dec": step_dec,
            },
        }

    # 2. Check for memref.atomic_rmw (atomic_rmw family)
    rmw_ops = [op for op in all_ops if op["name"] == "memref.atomic_rmw"]
    if rmw_ops:
        if len(rmw_ops) != 1:
            raise ConversionError(
                f"atomic_rmw requires exactly 1 memref.atomic_rmw op, found {len(rmw_ops)}"
            )
        rop = rmw_ops[0]
        kind_attr = rop["attributes"].get("kind", {})
        if kind_attr.get("kind") == "integer":
            raw_kind = int(kind_attr["value"])
            op_name = _ATOMIC_RMW_KIND_MAP.get(raw_kind, f"unsupported_rmw_{raw_kind}")
        else:
            op_name = "unsupported_rmw"

        if len(rop["operands"]) < 2:
            raise ConversionError("Malformed memref.atomic_rmw operands")
        val_ty = rop["operands"][0][1]
        parsed_out = _parse_rank1_memref_shape(rop["operands"][1][1])
        if parsed_out is None:
            raise ConversionError("Unsupported memref.atomic_rmw target memref")
        out_len, out_elem_ty = parsed_out
        if val_ty != out_elem_ty:
            raise ConversionError(
                f"memref.atomic_rmw value type {val_ty!r} mismatches target element type {out_elem_ty!r}"
            )
        expected_ty = _ATOMIC_RMW_EXPECTED_TY.get(op_name)
        if expected_ty is not None and out_elem_ty != expected_ty:
            raise ConversionError(
                f"memref.atomic_rmw {op_name!r} requires element type {expected_ty!r}, got {out_elem_ty!r}"
            )

        if len(params) != 3:
            raise ConversionError(
                f"atomic_rmw requires exactly 3 memref arguments (%indices, %vals, %out), found {len(params)}"
            )
        parsed_rmw_params = [_parse_rank1_memref_shape(p[1]) for p in params]
        if any(ps is None for ps in parsed_rmw_params):
            raise ConversionError("atomic_rmw arguments must be static rank-1 memrefs")
        idx_ext, idx_ty = parsed_rmw_params[0]  # type: ignore[misc]
        val_ext, val_param_ty = parsed_rmw_params[1]  # type: ignore[misc]
        out_param_ext, out_param_ty = parsed_rmw_params[2]  # type: ignore[misc]
        if (
            idx_ty != "i32"
            or val_param_ty != out_elem_ty
            or out_param_ty != out_elem_ty
            or idx_ext != val_ext
            or out_param_ext != out_len
        ):
            raise ConversionError(
                "atomic_rmw arguments must be (memref<Nxi32>, memref<NxT>, memref<OLxT>)"
            )
        return {
            "family": "atomic_rmw",
            "entry": sym,
            "params": {
                "op": op_name,
                "n_elems": idx_ext,
                "out_len": out_len,
            },
        }

    # 3. Check for varlen cu_seqlens indirect indexing (varlen_indirect family)
    def trace_memref_load_source(ssa_id: int) -> int | None:
        op = def_op_by_ssa.get(ssa_id)
        if op is None:
            return None
        if op["name"] == "memref.load" and op["operands"]:
            return int(op["operands"][0][0])
        if op["name"] in ("arith.index_cast", "arith.index_castui") and op["operands"]:
            return trace_memref_load_source(int(op["operands"][0][0]))
        return None

    for op in all_ops:
        if op["name"] == "scf.for" and len(op["operands"]) >= 2 and len(op["regions"]) == 1:
            lb_src = trace_memref_load_source(int(op["operands"][0][0]))
            ub_src = trace_memref_load_source(int(op["operands"][1][0]))
            if lb_src is not None and ub_src is not None and lb_src == ub_src:
                for_reg = op["regions"][0]
                if not for_reg["arguments"]:
                    continue
                iv_ssa = int(for_reg["arguments"][0][0])
                # Look for an indirect memref.load indexed by iv_ssa
                data_memref_ty: str | None = None
                for body_op in for_reg["operations"]:
                    if body_op["name"] == "memref.load" and len(body_op["operands"]) >= 2:
                        if int(body_op["operands"][1][0]) == iv_ssa:
                            data_memref_ty = body_op["operands"][0][1]
                            break
                if data_memref_ty is not None:
                    if len(params) != 3:
                        raise ConversionError(
                            f"varlen_indirect requires exactly 3 memref arguments (%cu_seqlens, %data, %out), found {len(params)}"
                        )
                    parsed_v_params = [_parse_rank1_memref_shape(p[1]) for p in params]
                    if any(ps is None for ps in parsed_v_params):
                        raise ConversionError("varlen_indirect arguments must be static rank-1 memrefs")
                    cu_ext, cu_ty = parsed_v_params[0]  # type: ignore[misc]
                    data_ext, data_ty = parsed_v_params[1]  # type: ignore[misc]
                    out_ext, out_ty = parsed_v_params[2]  # type: ignore[misc]
                    if cu_ty != "i32" or cu_ext < 2:
                        raise ConversionError(
                            "varlen_indirect %cu_seqlens must be memref<(B+1)xi32> with B >= 1"
                        )
                    batch_count = cu_ext - 1
                    if data_ty != "f32" or out_ty != "f32":
                        raise ConversionError(
                            f"varlen_indirect %data and %out must have element type f32, got {data_ty!r} and {out_ty!r}"
                        )
                    if out_ext != batch_count:
                        raise ConversionError(
                            f"varlen_indirect %out extent ({out_ext}) must equal batch_count ({batch_count})"
                        )
                    # Verify inner scf.for carries f32 and reduces strictly via arith.addf
                    if [r[1] for r in op["results"]] != ["f32"]:
                        raise ConversionError("varlen_indirect inner scf.for must reduce a single f32 accumulator")
                    inner_compute = [
                        bo for bo in for_reg["operations"]
                        if bo["name"] not in ("memref.load", "scf.yield", "arith.constant")
                    ]
                    if len(inner_compute) != 1 or inner_compute[0]["name"] != "arith.addf":
                        raise ConversionError(
                            "varlen_indirect inner scf.for body must perform a single arith.addf reduction"
                        )
                    return {
                        "family": "varlen_indirect",
                        "entry": sym,
                        "params": {
                            "total_tokens": data_ext,
                            "batch_count": batch_count,
                        },
                    }

    # 4. Check for f64 memrefs & ops (f64 family)
    f64_memrefs: list[int] = []
    for p in params:
        parsed = _parse_rank1_memref_shape(p[1])
        if parsed is not None and parsed[1] == "f64":
            f64_memrefs.append(parsed[0])

    if f64_memrefs:
        if len(f64_memrefs) != len(params):
            raise ConversionError("f64 kernel parameters must all be static rank-1 f64 memrefs")

        detected_op_nodes: list[tuple[str, dict[str, Any]]] = []
        has_f64_for_carry = False
        for op in all_ops:
            name = op["name"]
            if name == "scf.for" and any(r[1] == "f64" for r in op["results"]):
                has_f64_for_carry = True
            if name in _EXT_F64_OP_NAMES:
                has_f64_ty = any(x[1] == "f64" for x in op["operands"]) or any(
                    x[1] == "f64" for x in op["results"]
                )
                if not has_f64_ty:
                    raise ConversionError(f"Non-f64 compute op {name!r} is disallowed in f64 kernel")
                detected_op_nodes.append((_EXT_F64_OP_NAMES[name], op))
            elif name not in _EXT_F64_BOILERPLATE_OPS:
                raise ConversionError(f"Unsupported operation {name!r} in f64 kernel")

        detected_ops = [op_name for op_name, _ in detected_op_nodes]
        if not detected_ops:
            raise ConversionError("f64 kernel has no checked f64 operations")

        if has_f64_for_carry:
            # Ordered f64 dot product: exactly 3 memrefs [N, N, 1] and ops {mulf, addf}
            if len(f64_memrefs) != 3 or f64_memrefs[0] != f64_memrefs[1] or f64_memrefs[2] != 1:
                raise ConversionError(
                    f"f64 dot kernel requires 3 f64 memrefs [N, N, 1], got {f64_memrefs}"
                )
            if sorted(detected_ops) != ["addf", "mulf"]:
                raise ConversionError(
                    f"f64 dot kernel must contain exactly one mulf and one addf, got {detected_ops}"
                )
            kind = "dot"
            primary_op = "mulf"
            n = f64_memrefs[0]
            memref_descs = [
                {"extent": n, "base_byte": 0},
                {"extent": n, "base_byte": 8 * n},
                {"extent": 1, "base_byte": 16 * n},
            ]
        elif detected_ops == ["cmpf", "select"]:
            if len(f64_memrefs) != 3 or len(set(f64_memrefs)) != 1:
                raise ConversionError(
                    f"f64 cmpf+select kernel requires 3 matching f64 memrefs [N, N, N], got {f64_memrefs}"
                )
            cmp_node = detected_op_nodes[0][1]
            sel_node = detected_op_nodes[1][1]
            if cmp_node["attributes"].get("predicate") != {"kind": "floating_predicate", "value": 2}:
                raise ConversionError(
                    "f64 cmpf+select requires strictly ordered greater-than predicate `ogt`"
                )
            if (
                len(cmp_node["operands"]) != 2
                or len(cmp_node["results"]) != 1
                or len(sel_node["operands"]) != 3
                or int(sel_node["operands"][0][0]) != int(cmp_node["results"][0][0])
                or int(sel_node["operands"][1][0]) != int(cmp_node["operands"][0][0])
                or int(sel_node["operands"][2][0]) != int(cmp_node["operands"][1][0])
            ):
                raise ConversionError(
                    "f64 cmpf+select requires `select %cmp, %va, %vb` matching `cmpf ogt, %va, %vb`"
                )
            kind = "elementwise"
            primary_op = "select"
            n = f64_memrefs[0]
            memref_descs = [
                {"extent": n, "base_byte": 0},
                {"extent": n, "base_byte": 8 * n},
                {"extent": n, "base_byte": 16 * n},
            ]
        elif detected_ops == ["sqrt"]:
            if len(f64_memrefs) not in (2, 3) or len(set(f64_memrefs)) != 1:
                raise ConversionError(
                    f"f64 sqrt kernel requires 2 or 3 matching f64 memrefs, got {f64_memrefs}"
                )
            kind = "elementwise"
            primary_op = "sqrt"
            n = f64_memrefs[0]
            memref_descs = [
                {"extent": n, "base_byte": 0},
                {"extent": n, "base_byte": 8 * n},
                {"extent": n, "base_byte": 16 * n},
            ]
        elif len(detected_ops) == 1 and detected_ops[0] in ("addf", "subf", "mulf", "divf"):
            if len(f64_memrefs) != 3 or len(set(f64_memrefs)) != 1:
                raise ConversionError(
                    f"f64 binary elementwise kernel requires 3 matching f64 memrefs [N, N, N], got {f64_memrefs}"
                )
            kind = "elementwise"
            primary_op = detected_ops[0]
            n = f64_memrefs[0]
            memref_descs = [
                {"extent": n, "base_byte": 0},
                {"extent": n, "base_byte": 8 * n},
                {"extent": n, "base_byte": 16 * n},
            ]
        else:
            raise ConversionError(
                f"Unsupported f64 operation combination: {detected_ops}"
            )

        return {
            "family": "f64",
            "entry": sym,
            "params": {
                "kind": kind,
                "op": primary_op,
                "ops": detected_ops,
                "n": n,
                "memrefs": memref_descs,
            },
        }

    raise ConversionError("Unsupported or unrecognized ExtendedSourceIR MLIR pattern")
