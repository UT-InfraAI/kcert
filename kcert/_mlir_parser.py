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
    def __init__(self, text: str, *, emitted_gpu_axes: bool = False):
        self.emitted_gpu_axes = emitted_gpu_axes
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
        if value in ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32") or re.fullmatch(r"i(?:1|8|16|32|64)", value):
            return value
        if value == "memref":
            self.take("<")
            shape = self.take()
            self.take(">")
            if not re.fullmatch(r"[0-9]+x(?:i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32)", shape):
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
                    if ty in ("f16", "bf16", "f8E4M3FN", "f8E5M2", "f32"):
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
            scalar = lambda ty: ty in ("index", "f16", "bf16", "f8E4M3FN", "f8E5M2", "f32") or re.fullmatch(r"i(?:1|8|16|32|64)", ty)
            if (len(input_types) != 3 + len(output_types) or input_types[:3] != ["index"] * 3
                    or input_types[3:] != output_types or not all(scalar(ty) for ty in output_types)
                    or len(regions) != 1
                    or [binding[1] for binding in regions[0]["arguments"]] != ["index"] + output_types
                    or not regions[0]["operations"]
                    or regions[0]["operations"][-1]["name"] != "scf.yield"
                    or [binding[1] for binding in regions[0]["operations"][-1]["operands"]] != output_types):
                raise ConversionError("Unsupported scalar loop carry shape")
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
            if predicate not in ({"kind": "integer", "value": value, "type": "i64"}
                                 for value in (2, 5, 14)):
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
