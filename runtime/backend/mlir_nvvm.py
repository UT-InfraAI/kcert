"""Build complete compiler-emitted GPU MLIR with the pinned NVVM backend.

The backend does not replace the kernel body or generate CUDA source.
The receipt records downstream evidence. It is not native acceptance evidence.
The target profile (runtime/target_profiles.json) gives the PTX target and
version, the ptxas architecture, the cubin check, the launch limits and the
tested toolkit contents; the compiler's target selection chooses it.

runtime/toolchain.py locates mlir-opt, ptxas, cuobjdump and libdevice on the
host (#1626). The receipt's ``toolchain`` section records each tool's path,
source, version and sha256 and labels it ``tested`` or ``untested`` against the
profile; ``KCERT_STRICT_TOOLCHAIN=1`` refuses untested tools and versions other
than the pinned ones.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from typing import Any

from runtime.deploy.cubin_inspector import check_deployment_obligations, parse_cuobjdump_output
from runtime import profiles
from runtime import toolchain
from runtime.toolchain import PINS
from runtime.file_digest import file_sha256

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_PROFILE = profiles.DEFAULT_PROFILE
_LOWERING_TEMPLATE = (
    "builtin.module(nvvm-attach-target{{chip={chip} features={features} O=3 fast=false ftz=false}},"
    "gpu.module(convert-scf-to-cf,convert-gpu-to-nvvm{{use-bare-ptr-memref-call-conv=true}},"
    "reconcile-unrealized-casts))"
)


# The pinned MLIR translates the sm_90a PTX-builder operations (nvvm.wgmma.mma_async, #581) only through
# convert-nvvm-to-llvm, which rewrites them to inline PTX. The pass runs for the sm_90a targets only; it
# leaves the PTX of every recorded h100@v0 build of #577 unchanged, and the a100@v0 pipeline is unchanged.
_NVVM_TO_LLVM_TARGETS = frozenset({"sm_90a"})


def profile_lowering_pipeline(profile: str = DEFAULT_PROFILE) -> str:
    description = profiles.profile(profile)
    pipeline = _LOWERING_TEMPLATE.format(chip=description["sm_target"], features=description["ptx_feature"])
    if description["sm_target"] in _NVVM_TO_LLVM_TARGETS:
        pipeline = pipeline.replace(",reconcile-unrealized-casts))", ",convert-nvvm-to-llvm,reconcile-unrealized-casts))")
    return pipeline


def ptxas_flags(profile: str = DEFAULT_PROFILE) -> list[str]:
    return ["-arch=" + profiles.profile(profile)["sm_target"], "-O3", "--fmad=false"]


# The default-profile (a100@v0) recipe. Existing callers and receipts use these values.
LOWERING_PIPELINE = profile_lowering_pipeline()
PTXAS_FLAGS = ptxas_flags()

# These are ordinary pinned backend passes, within the existing external
# lowering correspondence boundary. They never replace compiler emission.
OPTIMIZATION_RECIPES = {
    "baseline": "",
    "opt2": "",
    "opt1": "",
    "range": "canonicalize,cse,int-range-optimizations,arith-unsigned-when-equivalent,canonicalize,cse,loop-invariant-code-motion",
    "range32": "canonicalize,cse,int-range-optimizations,arith-unsigned-when-equivalent,arith-int-range-narrowing{int-bitwidths-supported=32},canonicalize,cse,loop-invariant-code-motion",
}
PINNED_LIBDEVICE_SHA256 = profiles.profile()["toolkit"]["libdevice_sha256"]


def lowering_pipeline(recipe: str = "baseline", profile: str = DEFAULT_PROFILE) -> str:
    if type(recipe) is not str or recipe not in OPTIMIZATION_RECIPES:
        raise ValueError("unknown pinned backend optimization recipe")
    passes = OPTIMIZATION_RECIPES[recipe]
    pipeline = profile_lowering_pipeline(profile).replace("O=3", "O=" + {"opt2": "2", "opt1": "1"}.get(recipe, "3"))
    if not passes:
        return pipeline
    return pipeline.replace("gpu.module(convert-scf-to-cf,", "gpu.module(gpu.func(" + passes + "),convert-scf-to-cf,")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def backend_libraries(ptxas: Path, recipe: str, profile: str = DEFAULT_PROFILE) -> dict[str, dict[str, str]]:
    """The libdevice of the ptxas toolkit, labelled ``tested`` or ``untested`` (strict mode refuses untested)."""
    lowering_pipeline(recipe, profile)
    toolkit = profiles.profile(profile)["toolkit"]
    library = toolchain.libdevice_path(ptxas)
    if not library.is_file():
        if recipe != "baseline":
            raise ValueError(f"named optimization recipes require the CUDA libdevice next to {ptxas}")
        return {}
    digest = sha256(library.read_bytes())
    status = toolchain.classify(digest, [toolkit["libdevice_sha256"]])
    if status != "tested" and toolchain.strict():
        raise ValueError(f"libdevice differs from the pinned CUDA{toolkit['cuda']} library "
                         f"({toolchain.STRICT_ENV} is set)")
    return {"libdevice": {"path": str(library), "sha256": digest, "status": status}}


def decode_assembly_string(encoded: str) -> bytes:
    """Decode the exact MLIR assembly string and reject unknown escapes."""
    output = bytearray()
    position = 0
    while position < len(encoded):
        value = encoded[position]
        if value != "\\":
            if ord(value) > 127:
                raise ValueError("PTX must use ASCII bytes")
            output.append(ord(value))
            position += 1
        elif encoded[position + 1:position + 3] and re.fullmatch(r"[0-9A-Fa-f]{2}", encoded[position + 1:position + 3]):
            output.append(int(encoded[position + 1:position + 3], 16))
            position += 3
        elif encoded[position + 1:position + 2] in ('"', "\\"):
            output.append(ord(encoded[position + 1]))
            position += 2
        else:
            raise ValueError("Unknown MLIR string escape")
    return bytes(output)


def extract_ptx(container: str) -> bytes:
    if container.count("#gpu.object<") != 1:
        raise ValueError("The backend requires exactly one GPU object")
    matches = re.findall(r'\bassembly\s*=\s*"((?:[^"\\]|\\[0-9A-Fa-f]{2}|\\["\\])*)"', container)
    if len(matches) != 1:
        raise ValueError("The GPU object does not contain one complete assembly string")
    return decode_assembly_string(matches[0])


# Declared hardware arithmetic profiles (#370, #373) and the only approximate PTX
# instruction each may contribute. Everything else with .approx or .ftz is refused.
HARDWARE_APPROXIMATIONS = {"fp32-erf-hw/v1": "ex2.approx.f32", "fp32-exp-hw/v1": "ex2.approx.f32", "fp32-div-hw/v1": "rcp.approx.f32",
                           "fp32-log-hw/v1": "lg2.approx.f32",
                           "h100-div-fp32-swish/v1": "div.approx.f32",
                           "h100-tanh-fp32/v1": "tanh.approx.f32",
                           "h100-rsqrt-fp32-positive-normal/v1": "rsqrt.approx.f32"}
HOPPER_SCALAR_APPROXIMATIONS = frozenset({"h100-tanh-fp32/v1", "h100-rsqrt-fp32-positive-normal/v1"})
HOPPER_GROUPNORM_APPROXIMATIONS = frozenset({"h100-div-fp32-swish/v1", "h100-rsqrt-fp32-positive-normal/v1"})


def declared_approximations(binding: dict[str, Any]) -> frozenset[str]:
    """Approximate instructions declared by the source-bound arithmetic profiles."""
    contract = binding.get("numerical_contract")
    profiles = contract.get("arithmetic_profiles", []) if isinstance(contract, dict) else []
    allowed = set()
    for profile in profiles if isinstance(profiles, list) else []:
        if (isinstance(profile, dict) and profile.get("semantics") == "declared-hardware-permitted-set"
                and profile.get("profile") in HARDWARE_APPROXIMATIONS):
            name = profile["profile"]
            if name in HOPPER_GROUPNORM_APPROXIMATIONS | HOPPER_SCALAR_APPROXIMATIONS:
                operands = profile.get("source_operands")
                groupnorm = (name in HOPPER_GROUPNORM_APPROXIMATIONS
                             and contract.get("profile") in ("hopper-rna-groupnorm/v1", "hopper-vector-groupnorm/v1"))
                scalar = (name in HOPPER_SCALAR_APPROXIMATIONS
                          and profile.get("scope") == "scalar-operation"
                          and isinstance(operands, list) and len(operands) == 1
                          and profile.get("device_premise") == name)
                if binding.get("target", {}).get("architecture") != "sm_90a" or not (groupnorm or scalar):
                    raise ValueError("The Hopper approximate operation is outside its declared contract")
            allowed.add(HARDWARE_APPROXIMATIONS[name])
    return frozenset(allowed)


_FLOAT_TYPES = {"f16": "f16", "f16x2": "f16", "bf16": "bf16", "bf16x2": "bf16", "f32": "f32", "f32x2": "f32", "f64": "f64"}
_IEEE_ROUNDING = {"rn", "rz", "rm", "rp"}


def ptx_instructions(code: str) -> list[str]:
    """The opcode of every PTX instruction in comment-free PTX text.

    Operand lists in braces and string literals are removed, then each
    statement or line is stripped of labels and a predicate guard. Directives
    begin with a dot and are not instructions.
    """
    code = re.sub(r'"[^"\n]*"', '""', code)
    code = re.sub(r"\{[^{};]*\}", " ", code)
    opcodes = []
    for statement in re.split(r"[;{}\n]", code):
        statement = re.sub(r"^\s*(?:[\w$]+\s*:\s*)*(?:@!?%[\w$]+\s+)?", "", statement)
        match = re.match(r"([a-z][a-z0-9_.]*)(?:\s|$)", statement)
        if match:
            opcodes.append(match.group(1))
    return opcodes


def source_fma_types(source: bytes) -> frozenset[str]:
    """Element types of the fused multiply-adds the printed MLIR source requests.

    These are ``math.fma`` and ``llvm.intr.fma`` (typed by their annotation),
    the ``nvvm`` fma intrinsics, and fma instructions in inline PTX. MLIR
    comments are ignored. Every other PTX fma would be contraction.
    """
    text = re.sub(r'("(?:[^"\\]|\\.)*")|//[^\n]*', lambda match: match.group(1) or "", source.decode("utf-8"))
    types = set()
    for line in text.splitlines():
        operation = re.search(r"\b(?:math\.fma|llvm\.intr\.fma)\b", line)
        if operation and ":" in line[operation.end():]:
            annotation = line[operation.end():].rsplit(":", 1)[1]
            types.update(re.findall(r"(?:\b|(?<=\dx))(bf16|f16|f32|f64)\b", annotation))
    for name in re.findall(r"\bnvvm\.fma\.rn\.(bf16x2|bf16|f16x2|f16|f|d)\b", text):
        types.add({"f": "f32", "d": "f64"}.get(name, _FLOAT_TYPES[name]))
    for assembly in re.findall(r'\bllvm\.inline_asm\b[^"\n]*"((?:[^"\\]|\\.)*)"', text):
        for opcode in ptx_instructions(assembly):
            parts = opcode.split(".")
            if parts[0] == "fma" and parts[-1] in _FLOAT_TYPES:
                types.add(_FLOAT_TYPES[parts[-1]])
    return frozenset(types)


def check_ptx_arithmetic(code: str, approximations: frozenset[str], fma_types: frozenset[str]) -> None:
    """Refuse unrequested fused or non-IEEE floating arithmetic, found by opcode.

    A floating fma must be ``fma.rn.<type>`` of a type the source fuses; a
    floating ``mad`` is refused. A floating div, sqrt, rcp or rsqrt must use an
    IEEE rounding mode (so ``div.full`` and every approximate form are refused)
    unless it is a declared hardware approximation.
    """
    for opcode in ptx_instructions(code):
        parts = opcode.split(".")
        floating = any(part in _FLOAT_TYPES for part in parts[1:])
        if (parts[0] == "mad" and floating) or (parts[0] == "fma" and (
                len(parts) != 3 or parts[1] != "rn" or _FLOAT_TYPES.get(parts[2]) not in fma_types)):
            raise ValueError("The PTX contains a fused multiply-add the source does not request: " + opcode)
        if floating and parts[0] in ("div", "sqrt", "rcp", "rsqrt") and opcode not in approximations and (
                not _IEEE_ROUNDING.intersection(parts) or {"approx", "full"}.intersection(parts)):
            raise ValueError("The PTX contains a non-IEEE division or root: " + opcode)


def validate_ptx(ptx: bytes, entry_point: str, argument_abi: list[str],
                 approximations: frozenset[str] = frozenset(), profile: str = DEFAULT_PROFILE,
                 source: bytes = b"", *, tensor_maps_by_value: bool = False) -> None:
    description = profiles.profile(profile)
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", entry_point):
        raise ValueError("Unsupported entry point name")
    legacy_relu = argument_abi == ["input:pointer", "output:pointer"]
    if not legacy_relu and (any(item not in ("pointer", "i1", "i8", "i16", "i32", "i64", "index64", "f32", "f16", "bf16", "tensormap")
                                for item in argument_abi)):
        raise ValueError("Unsupported typed argument ABI")
    # A "tensormap" argument (#585) is the global address of a host-encoded CUtensorMap: a pointer parameter
    # after every source argument. TMA bulk tensor copies require one, and one is accepted only with them.
    maps = argument_abi.count("tensormap")
    if maps and argument_abi[-maps:] != ["tensormap"] * maps:
        raise ValueError("Tensor-map arguments must follow the source arguments")
    text = ptx.decode("ascii")
    code = re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.DOTALL)
    if not re.search(r"(?m)^\s*\.version\s+" + re.escape(description["ptx_version"]) + r"\s*$", code):
        raise ValueError("PTX version differs from the pinned recipe")
    if not re.search(r"(?m)^\s*\.target\s+" + re.escape(description["sm_target"]) + r"\s*$", code):
        raise ValueError("PTX target differs from " + description["sm_target"])
    if not re.search(r"(?m)^\s*\.address_size\s+64\s*$", code):
        raise ValueError("PTX address size differs from the ABI")
    entries = re.findall(r"\.visible\s+\.entry\s+(\w+)\s*\((.*?)\)", code, flags=re.DOTALL)
    if len(entries) != 1 or entries[0][0] != entry_point:
        raise ValueError("The PTX entry differs from the compiler plan")
    parameters = [item.strip() for item in entries[0][1].split(",") if item.strip()]
    if len(parameters) != len(argument_abi):
        raise ValueError("The PTX parameter count differs from the source signature")
    for item, abi in zip(parameters, argument_abi):
        if abi == "tensormap" and tensor_maps_by_value:
            pattern = r"\.param\s+\.align\s+64\s+\.b8\s+\w+\[128\]"
        elif abi in ("pointer", "tensormap") or legacy_relu:
            pattern = r"\.param\s+\.u64\s+\.ptr\s+\.align\s+1\s+\w+"
        elif abi == "f32":
            pattern = r"\.param\s+\.[bfu]32\s+\w+"
        elif abi in ("f16", "bf16"):
            pattern = r"\.param\s+(?:\.[bfu]16\s+\w+|\.align\s+2\s+\.b8\s+\w+\[2\])"
        else:
            width = 64 if abi == "index64" else max(8, int(abi[1:]))
            pattern = rf"\.param\s+\.[bu]{width}\s+\w+"
        if not re.fullmatch(pattern, item):
            raise ValueError("The PTX parameter representation differs from the typed source ABI")
    if bool(maps) != bool(re.search(r"\bcp\.async\.bulk\.tensor\.", code)):
        raise ValueError("TMA bulk tensor copies and tensor-map arguments must appear together")
    # D2 (#990): the only admitted TMA prefetch is the 2-D L2 tile prefetch (h100_tma_prefetch_conformance).
    for opcode in re.findall(r"\bcp\.async\.bulk\.prefetch\.[\w.]+", code):
        if opcode != "cp.async.bulk.prefetch.tensor.2d.L2.global.tile":
            raise ValueError("The PTX contains a TMA prefetch outside h100_tma_prefetch_conformance: " + opcode)
    remaining = code
    for instruction in approximations:
        if instruction not in HARDWARE_APPROXIMATIONS.values():
            raise ValueError("Unknown declared approximate instruction")
        remaining = re.sub(r"(?<![\w.])" + re.escape(instruction) + r"(?=\s)", "declared_hardware", remaining)
    if re.search(r"\.ftz\b|\.approx\b", remaining):
        raise ValueError("The PTX contains a prohibited numerical modifier")
    check_ptx_arithmetic(code, approximations, source_fma_types(source))
    if legacy_relu and (not re.search(r"\bsetp\.le\.f32\b", code) or not re.search(r"\bselp\.f32\b", code)):
        raise ValueError("The PTX does not retain scalar ordered comparison and selection")
    if legacy_relu and (not re.search(r"\bld\.global\.b32\b", code) or not re.search(r"\bst\.global\.b32\b", code)):
        raise ValueError("The PTX does not retain scalar FP32 byte transport")


def source_dynamic_shared_memory(description_bytes: int, emission: bytes) -> int:
    """Resolve and cross-check the dynamic workgroup arena declared by checked source emission.

    Supports both legacy comment markers (``// kcert.dynamic_smem_bytes = N``, where the legacy
    description reports 0) and G3 Form (b) function attributes (``kcert.dynamic_smem_bytes = N : i64``,
    where the checked description carries ``N`` and the attribute is cross-checked against it).
    """
    comment_requests = re.findall(rb"^ +// kcert\.dynamic_smem_bytes = ([1-9][0-9]*)$", emission, re.MULTILINE)
    attr_requests = re.findall(rb"\bkcert\.dynamic_smem_bytes\s*=\s*([1-9][0-9]*)\s*:\s*i64\b", emission)
    arenas = re.findall(rb"^ +%[a-zA-Z0-9_]+ = gpu\.dynamic_shared_memory :", emission, re.MULTILINE)
    if comment_requests and attr_requests:
        raise ValueError("The checked emission has an inconsistent dynamic shared memory arena")
    if attr_requests:
        if len(attr_requests) != 1 or len(arenas) != 1:
            raise ValueError("The checked emission has an inconsistent dynamic shared memory arena")
        declared = int(attr_requests[0])
        if description_bytes != declared:
            raise ValueError("The checked emission has an inconsistent dynamic shared memory arena")
        return declared
    if not (comment_requests or arenas):
        return description_bytes
    if len(comment_requests) != 1 or len(arenas) != 1 or description_bytes != 0:
        raise ValueError("The checked emission has an inconsistent dynamic shared memory arena")
    return int(comment_requests[0])


GRID_COUNTER_ARGUMENT = b"%kgrid_counter: memref<1xi32>"


def source_cooperative_launch(description: dict[str, Any], emission: bytes) -> bool:
    """Bind the hidden counter only on a checked grid-barrier emission."""
    if "cooperative" not in description:
        if GRID_COUNTER_ARGUMENT in emission:
            raise ValueError("A hidden grid-barrier counter requires a checked cooperative launch")
        return False
    if (description["cooperative"] is not True
            or description.get("target_profile") not in ("a100@v0", "h100@v0")
            or description.get("argument_abi") != ["pointer"] * 8
            or "tensor_maps" in description
            or emission.count(GRID_COUNTER_ARGUMENT) != 1
            or not re.search(rb"function_type = \((?:memref<[1-9][0-9]*xf32>, ){8}memref<1xi32>\) -> \(\)", emission)
            or b"atom.add.release.gpu.global.u32" not in emission):
        raise ValueError("The checked cooperative emission has an inconsistent grid-barrier ABI")
    return True


def source_launch_binding(description: dict[str, Any], emission: bytes) -> dict[str, Any]:
    """Reconstruct native-only launch bindings from the checked description and emission."""
    keys = ("entry_point", "argument_abi", "grid_dim", "block_dim", "dynamic_smem_bytes", "target",
            "numerical_contract", "numerical_evidence")
    binding = {key: description[key] for key in keys}
    if "tensor_maps" in description:
        binding["tensor_maps"] = description["tensor_maps"]
    if "tensor_map_passing" in description:
        map_count = binding["argument_abi"].count("tensormap")
        stores = b"nvvm.cp.async.bulk.tensor.global.shared.cta " in emission
        if (description["tensor_map_passing"] != "grid-constant"
                or binding["entry_point"] not in ("wide_pointwise_tma_rne", "wide_pointwise_tma_rne_register",
                                                  "wide_strided_reduction", "wide_tma_rne_gemm",
                                                  "wide_tma_rne_gemm_rs")
                or description.get("target_profile") != "h100@v0"
                or (stores and binding["entry_point"] in ("wide_strided_reduction", "wide_pointwise_tma_rne_register"))
                or map_count != (3 if stores else 2)
                or binding["argument_abi"][-map_count:] != ["tensormap"] * map_count):
            raise ValueError("The grid-constant tensor map ABI is scoped to the checked Hopper RNE route")
        binding["tensor_map_passing"] = "grid-constant"
    # D2 (#990): a TMA prefetch is admitted only on the in-kernel TN B map (h100_tma_prefetch_conformance).
    prefetches = re.findall(rb"^ *nvvm\.cp\.async\.bulk\.tensor\.prefetch [^\n]*$", emission, re.MULTILINE)
    if prefetches:
        maps = description.get("tensor_maps") or {}
        maps = maps.get("maps", []) if isinstance(maps, dict) else maps
        if (any(not re.fullmatch(rb" *nvvm\.cp\.async\.bulk\.tensor\.prefetch %kwp_tmbp, "
                                 rb"box\[%kwi_\w+, %kwi_\w+\] : !llvm\.ptr", line) for line in prefetches)
                or not any(isinstance(m, dict) and m.get("operand") == "B" and list(m.get("box", [])) == [32, 160]
                           and m.get("swizzle") == "128B" for m in maps)):
            raise ValueError("A TMA prefetch is admitted only on the in-kernel TN B map")
    if source_cooperative_launch(description, emission):
        binding["cooperative"] = True
    declared_bytes = binding["dynamic_smem_bytes"]
    dynamic_bytes = source_dynamic_shared_memory(declared_bytes, emission)
    if dynamic_bytes != declared_bytes or dynamic_bytes > 0:
        binding.update(dynamic_smem_bytes=dynamic_bytes, smem_optin=True)
    return binding


def grid_constant_tensor_maps(nvvm: Path, entry: str, abi: list[str]) -> None:
    """Pass the trailing Hopper maps as inline CUtensorMap parameters."""
    source = nvvm.read_text()
    tag = r"(llvm\.func @" + re.escape(entry) + r"\()([^)]*)\)( attributes .*nvvm\.kernel.*\{)"
    signature = re.search(tag, source)
    if signature is None:
        raise ValueError("The lowered RNE kernel has no expected native signature")
    args = signature.group(2).split(", ")
    count = abi.count("tensormap")
    if (count not in (2, 3) or abi[-count:] != ["tensormap"] * count or len(args) != len(abi)
            or not all(re.fullmatch(r"%\w+: !llvm\.ptr", arg) for arg in args[-count:])):
        raise ValueError("The lowered RNE kernel has no matching tensor map operands")
    attributes = " {llvm.byval = !llvm.array<128 x i8>, llvm.align = 64 : i64, nvvm.grid_constant}"
    args[-count:] = [arg + attributes for arg in args[-count:]]
    nvvm.write_text(source[:signature.start(2)] + ", ".join(args) + source[signature.end(2):])


def externalize_dynamic_shared_memory(nvvm: Path) -> None:
    """Make the pinned MLIR lowering's zero-length arena a CUDA extern symbol."""
    text, count = re.subn(
        r"^( +llvm\.mlir\.global )internal( @__dynamic_shmem__\d+\(\) "
        r"\{addr_space = 3 : i32, alignment = 16 : i64\} : !llvm\.array<0 x i8>)$",
        r"\1external\2", nvvm.read_text(), flags=re.MULTILINE,
    )
    if count != 1:
        raise ValueError("NVVM lowering did not produce one aligned dynamic shared memory arena")
    nvvm.write_text(text)


# Profiles whose target capabilities declare a native per-block shared memory opt-in
# (capability_native_optin_workgroup_bytes): A100, and H100 since #599.
OPTIN_PROFILES = ("a100@v0", "h100@v0")


def validate_launch(binding: dict[str, Any], profile: str = DEFAULT_PROFILE) -> None:
    limits = profiles.profile(profile)["limits"]
    for name, axis_limits in (("block_dim", limits["block_dim"]), ("grid_dim", limits["grid_dim"])):
        dimensions = binding.get(name)
        if not isinstance(dimensions, list) or len(dimensions) != 3:
            raise ValueError("The compiler launch must contain three dimensions")
        if any(type(value) is not int or not 0 < value <= limit for value, limit in zip(dimensions, axis_limits)):
            raise ValueError("The compiler launch dimension is invalid")
    if binding["block_dim"][0] * binding["block_dim"][1] * binding["block_dim"][2] > limits["block_threads"]:
        raise ValueError("The compiler launch exceeds the block thread limit")
    shared = binding.get("dynamic_smem_bytes", 0)
    optin = binding.get("smem_optin", False)
    if (type(shared) is not int or not 0 <= shared <= limits["optin_workgroup_bytes_per_block"]
            or optin is not (shared > 0) or (optin and profile not in OPTIN_PROFILES)):
        raise ValueError("The compiler launch has an invalid shared memory opt-in")


def binding_profile(binding: dict[str, Any], compiler_provenance: dict[str, Any] | None = None) -> str:
    """The target profile of a backend binding: its compiler target selection chooses it.

    The legacy ReLU binding has no target and uses the default profile. A
    description that records ``target_profile`` must agree with the target.
    """
    try:
        if not isinstance(binding, dict):
            raise ValueError("the backend binding is missing")
        if "target" not in binding:
            return DEFAULT_PROFILE
        description = compiler_provenance.get("description") if isinstance(compiler_provenance, dict) else None
        if isinstance(description, dict) and "target_profile" in description:
            return profiles.profile_for_description({**description, "target": binding["target"]})
        return profiles.profile_for_target(binding["target"])
    except ValueError as error:
        raise ValueError("The compiler target names no admitted profile: " + str(error)) from error


def command(arguments: list[Any], *, env: dict[str, str] | None = None) -> str:
    result = subprocess.run([str(argument) for argument in arguments], capture_output=True, text=True, env=env)
    if result.returncode:
        raise RuntimeError(f"Backend command failed: {arguments[0]}\n{result.stderr}")
    return result.stdout


def build_compiler_emission(emitted: bytes, destination: Path, *, binding: dict[str, Any],
                            compiler_provenance: dict[str, Any], pins_path: Path = PINS,
                            optimization_recipe: str = "baseline", disassemble: bool = True) -> Path:
    """Lower exact checked compiler emission without a source-body adapter.

    ``disassemble=False`` skips the SASS listing (``candidate.sass``), a diagnostic that nothing checks; the
    receipt then records ``"disassembly": false`` and omits that file. Search candidates use it.

    The caller must obtain emission and its launch from the compiler API.
    This function checks byte provenance but does not prove that API's contract.
    """
    if type(emitted) is not bytes or not emitted:
        raise ValueError("The compiler emission must contain bytes")
    lowering_pipeline(optimization_recipe)
    if compiler_provenance.get("emission_sha256") != sha256(emitted):
        raise ValueError("Compiler emission provenance does not match these bytes")
    if not isinstance(compiler_provenance.get("compiler_executable_sha256"), str) or not re.fullmatch(
            r"[0-9a-f]{64}", compiler_provenance["compiler_executable_sha256"]):
        raise ValueError("The compiler executable identity is missing")
    entry_point = binding.get("entry_point")
    if not isinstance(entry_point, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", entry_point):
        raise ValueError("The compiler entry point is invalid")
    argument_abi = binding.get("argument_abi")
    if not isinstance(argument_abi, list):
        raise ValueError("The compiler ABI is missing")
    hopper_groupnorm = compiler_provenance.get("schema") in (
        "kcert.hopper-rna-groupnorm-binding/v1", "kcert.hopper-vector-groupnorm-binding/v1")
    packed_groupnorm_fp32 = compiler_provenance.get("schema") == "kcert.packed-groupnorm32-fp32-binding/v1"
    packed_groupnorm = packed_groupnorm_fp32 or compiler_provenance.get("schema") == "kcert.packed-groupnorm32-binding/v1"
    groupnorm_statistics = compiler_provenance.get("schema") == "kcert.ordered-groupnorm16-statistics-binding/v1"
    ordered_groupnorm = groupnorm_statistics or compiler_provenance.get("schema") == "kcert.ordered-groupnorm16-binding/v1"
    groupnorm512 = compiler_provenance.get("schema") == "kcert.ordered-groupnorm512-binding/v1"
    wide_pointwise = compiler_provenance.get("schema") == "kcert.wide-pointwise-binding/v1"
    rne_pointwise = compiler_provenance.get("schema") == "kcert.wide-pointwise-tma-rne-binding/v1"
    compact_volume = compiler_provenance.get("schema") == "kcert.hopper-compact-volume-binding/v1"
    strided_reduction = compiler_provenance.get("schema") == "kcert.strided-reduction-fusion-binding/v1"
    ordered_row = compiler_provenance.get("schema") == "kcert.ordered-row-pipeline-binding/v1"
    stable_row = compiler_provenance.get("schema") == "kcert.stable-row-pipeline-binding/v1"
    pooled_row = compiler_provenance.get("schema") == "kcert.pooled-row-max-binding/v1"
    stable_row_tail = compiler_provenance.get("schema") == "kcert.stable-row-tail-binding/v1"
    reduction_placement = compiler_provenance.get("schema") == "kcert.reduction-placement-binding/v1"
    ordered_instance_norm = compiler_provenance.get("schema") == "kcert.ordered-instance-norm-binding/v1"
    column_batch_norm = compiler_provenance.get("schema") == "kcert.column-batch-norm-binding/v1"
    generic = (compiler_provenance.get("schema") == "kcert.source-replay/v1" or hopper_groupnorm or packed_groupnorm
               or ordered_groupnorm or groupnorm512 or wide_pointwise or rne_pointwise or strided_reduction or ordered_row
               or stable_row or pooled_row or stable_row_tail or reduction_placement
               or compact_volume or ordered_instance_norm or column_batch_norm)
    experimental = compiler_provenance.get("schema") == "kcert.experimental-replay/v1"
    if experimental:
        if compiler_provenance.get("assurance") != "experimental-unverified" or compiler_provenance.get("formal_refinement") is not False:
            raise ValueError("Experimental assurance status is missing")
        description = compiler_provenance.get("description", {})
        for key in ("entry_point", "argument_abi", "grid_dim", "block_dim", "dynamic_smem_bytes", "target", "comparison_policy"):
            if binding.get(key) != description.get(key):
                raise ValueError("Experimental binding differs from the proposal manifest")
    elif generic:
        description = compiler_provenance.get("description", {})
        expected_binding = source_launch_binding(description, emitted)
        if (any(binding.get(key) != expected_binding.get(key) for key in (*expected_binding, "tensor_maps", "cooperative"))
                or binding.get("smem_optin", False) != expected_binding.get("smem_optin", False)):
            raise ValueError("The backend binding differs from the replayed source plan")
        contract = description.get("numerical_contract")
        evidence = description.get("numerical_evidence")
        if (not isinstance(contract, dict) or contract.get("schema") != "kcert.source-numerical-policy/v1"
                or not isinstance(evidence, dict) or evidence.get("schema") != "kcert.numerical-stage-evidence/v1"
                or compiler_provenance.get("problem", {}).get("numerical_contract") != contract
                or compiler_provenance.get("problem", {}).get("numerical_policy") != contract.get("profile")):
            raise ValueError("The source numerical policy or stage evidence is missing or inconsistent")
        if hopper_groupnorm and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile")) not in (
                    ("prepare_rna", "exact"), ("groupnorm_rna", "hopper-rna-groupnorm/v1"),
                    ("groupnorm_vector", "hopper-vector-groupnorm/v1"))):
            raise ValueError("The Hopper GroupNorm replay differs from the bound launch")
        packed_precision = (
            contract.get("contraction") == "ordered-fp32-materialized/v1"
            and "operand_precision" not in contract and "input_domain" not in contract
            if packed_groupnorm_fp32 else
            contract.get("contraction") == "tf32-rne-wgmma-wide-output-budget/v1"
            and contract.get("operand_precision") == "tf32-rne/v1"
            and contract.get("input_domain", {}).get("condition_status") == "caller-precondition")
        if packed_groupnorm and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile"), description.get("role")) !=
                    ("groupnorm_quad32", "packed-groupnorm32/v1", "groupnorm")
                or not packed_precision
                or contract.get("epilogue") != "fp32-centered-source-order-word/v1"
                or contract.get("arithmetic_profiles") not in (
                    ["fp32-exp-approx/v1"], ["fp32-exp-approx/v1", "fp32-log1p-approx/v1"])
                or argument_abi != ["pointer"] * 6 + ["index64"]
                or binding.get("grid_dim") != [16384, 1, 1] or binding.get("block_dim") != [128, 1, 1]
                or binding.get("dynamic_smem_bytes") != 0 or binding.get("tensor_maps") is not None):
            raise ValueError("The packed GroupNorm replay differs from the bound launch")
        groupnorm_spec = (
            ("ordered_groupnorm16_statistics", "ordered-groupnorm16-statistics/v1", "groupnorm-statistics",
             "fp32-ordered-width16-groupnorm-statistics-word/v1", 4) if groupnorm_statistics else
            ("ordered_groupnorm16", "ordered-groupnorm16/v1", "groupnorm",
             "fp32-ordered-width16-groupnorm-word/v1", 5))
        if ordered_groupnorm and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile"), description.get("role")) != groupnorm_spec[:3]
                or contract.get("contraction") != "retained-materialized-fp32/v1"
                or contract.get("epilogue") != groupnorm_spec[3]
                or argument_abi != ["pointer"] * groupnorm_spec[4] + ["index64"]
                or binding.get("grid_dim") != [4096, 1, 1] or binding.get("block_dim") != [128, 1, 1]
                or binding.get("dynamic_smem_bytes") != 0 or binding.get("tensor_maps") is not None):
            raise ValueError("The ordered width-16 GroupNorm replay differs from the bound launch")
        if groupnorm512 and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile")) != ("ordered_groupnorm512", "ordered-groupnorm512/v1")
                or contract.get("contraction") != "retained-materialized-fp32/v1"
                or contract.get("epilogue") != "fp32-ordered-width512-groupnorm-word/v1"
                or argument_abi != ["pointer"] * 5 + ["index64"]
                or binding.get("grid_dim") != [16384, 1, 1] or binding.get("block_dim") != [128, 1, 1]
                or binding.get("dynamic_smem_bytes") != 1032 or binding.get("tensor_maps") is not None):
            raise ValueError("The ordered width-512 GroupNorm replay differs from the bound launch")
        if wide_pointwise and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile")) != ("wide_pointwise", "wide-pointwise/v1")
                or contract.get("contraction") != "tf32-wgmma-wide-output-budget/v1"
                or contract.get("epilogue") != "same-index-fp32-word/v1"):
            raise ValueError("The wide pointwise replay differs from the bound launch")
        rne_entries = ("wide_strided_reduction",) if strided_reduction else (
            "wide_pointwise_tma_rne", "wide_pointwise_tma_rne_register")
        rne_relation = ("strided-reduction-fusion/v1", "fp32-ordered-strided-leaf/v1") if strided_reduction else (
            "wide-pointwise-tma-rne/v1", "same-index-fp32-word/v1")
        if (rne_pointwise or strided_reduction) and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or entry_point not in rne_entries
                or (contract.get("profile"), contract.get("epilogue")) != rne_relation
                or contract.get("contraction") != "tf32-rne-wgmma-wide-output-budget/v1"
                or contract.get("operand_precision") != "tf32-rne/v1"
                or binding.get("tensor_map_passing") != "grid-constant"
                or contract.get("input_domain", {}).get("condition_status") != "caller-precondition"):
            raise ValueError("The wide TMA RNE replay differs from the bound launch")
        if ordered_row or stable_row:
            row_profile, row_relation, row_entry = (
                ("stable-row-pipeline/v1", "fp32-stable-source-order-word/v1", "stable_row_reduce") if stable_row else
                ("ordered-row-pipeline/v1", "fp32-ordered-row-tree/v1", "ordered_row_reduce"))
        if (ordered_row or stable_row) and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or contract.get("profile") != row_profile
                or contract.get("contraction") != "tf32-rne-wgmma-wide-output-budget/v1"
                or contract.get("epilogue") != row_relation
                or contract.get("operand_precision") != "tf32-rne/v1"
                or contract.get("input_domain", {}).get("condition_status") != "caller-precondition"
                or (description.get("role"), entry_point, binding.get("tensor_map_passing")) not in (
                    ("gemm", "wide_tma_rne_gemm", "grid-constant"), ("row", row_entry, None))):
            raise ValueError("The row reduction replay differs from the bound launches")
        if stable_row_tail and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") not in ("a100@v0", "h100@v0")  # a100@v0: #1387
                or contract.get("profile") != "stable-row-tail/v1"
                or contract.get("contraction") != "materialized-row-input/v1"
                or contract.get("epilogue") != "fp32-stable-source-order-word/v1"
                or contract.get("operand_precision") is not None or "input_domain" in contract
                or (description.get("role"), entry_point, binding.get("tensor_map_passing")) != (
                    "row", "stable_row_reduce", None)):
            raise ValueError("The stable softmax replay differs from the checked tail")
        if reduction_placement and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or contract.get("profile") != "reduction-placement/v1"
                or contract.get("contraction") != "tf32-rne-wgmma-wide-output-budget/v1"
                or contract.get("operand_precision") != "tf32-rne/v1"
                or contract.get("input_domain", {}).get("condition_status") != "caller-precondition"
                or (contract.get("epilogue"), description.get("role"), entry_point,
                    binding.get("tensor_map_passing")) not in (
                    ("materialized-source-stages/v1", "gemm", "wide_tma_rne_gemm", "grid-constant"),
                    # #1384: the opt-in register-A direct RNE GEMM (WgmmaDirectRneGemmRs.drg_bind_rs)
                    ("materialized-source-stages/v1", "gemm", "wide_tma_rne_gemm_rs", "grid-constant"),
                    ("materialized-source-stages/v1", "transpose", "nt_transpose_tile", None),
                    ("materialized-source-stages/v1", "pad", "irregular_pad_operands", None),
                    # #1517: the streaming 1x1's W' pad (residue-last) before its one register-A launch
                    ("materialized-source-stages/v1", "pad", "stream_pad_weight", None),
                    # #1384 #6: split K into a declared workspace, then the fixed-order (s = 0 .. S - 1) reduce
                    ("split-k-ordered-partials/v1", "gemm", "wide_tma_rne_gemm_rs", "grid-constant"),
                    ("split-k-ordered-partials/v1", "reduce", "split_k_ordered_reduce", None),
                    ("fp32-ordered-column-batchnorm/v1", "gemm", "wide_tma_rne_gemm", "grid-constant"),
                    ("fp32-ordered-serial-row-residual/v1", "gemm", "wide_tma_rne_gemm", "grid-constant"),
                    ("fp32-ordered-serial-row-residual/v1", "row", "ordered_serial_row_reduce", None),
                    ("fp32-ordered-instance-norm/v1", "gemm", "wide_tma_rne_gemm", "grid-constant"),
                    ("fp32-ordered-instance-norm/v1", "instance-norm", "ordered_instance_norm", None))):
            raise ValueError("The reduction placement replay differs from the bound launches")
        if reduction_placement and entry_point == "ordered_instance_norm" and argument_abi != ["pointer"] * 4 + ["index64"]:
            raise ValueError("The ordered InstanceNorm placement has an inconsistent launch ABI")
        if pooled_row and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile"), description.get("role")) !=
                    ("pooled_row_max", "pooled-row-max/v1", "row")
                or contract.get("contraction") != "tf32-rne-wgmma-wide-output-budget/v1"
                or contract.get("epilogue") != "fp32-ordered-pooled-maximum-word/v1"
                or contract.get("operand_precision") != "tf32-rne/v1"
                or contract.get("arithmetic_profiles") != ["fp32-erf-approx/v1"]
                or contract.get("input_domain", {}).get("condition_status") != "caller-precondition"
                or argument_abi != ["pointer"] * 3 + ["index64"]
                or binding.get("block_dim") != [128, 1, 1] or binding.get("dynamic_smem_bytes") != 2560
                or binding.get("tensor_maps") is not None):
            raise ValueError("The pooled row maximum replay differs from its bound launch")
        if ordered_instance_norm and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile")) != ("ordered_instance_norm", "ordered-instance-norm/v1")
                or argument_abi != ["pointer"] * 4 + ["index64"]):
            raise ValueError("The ordered InstanceNorm replay differs from the bound launch")
        if column_batch_norm and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile"), description.get("role")) !=
                    ("ordered_column_batch_norm", "ordered-column-batch-norm/v1", "column-batch-norm")
                or argument_abi not in (["pointer"] * 11, ["pointer"] * 12)
                or binding.get("tensor_maps") is not None or binding.get("dynamic_smem_bytes") != 0):
            raise ValueError("The ordered BatchNorm replay differs from the bound launch")
        if compact_volume and (
                not isinstance(compiler_provenance.get("binding_identity"), str)
                or contract.get("source_binding") != compiler_provenance["binding_identity"]
                or description.get("target_profile") != "h100@v0"
                or (entry_point, contract.get("profile")) not in (
                    ("conv3d", "hopper-compact-volume-phase/v1"),
                    ("compact_volume_channel", "hopper-compact-volume-channel/v1"))):
            raise ValueError("The Hopper compact volume replay differs from the bound launch")
    elif argument_abi != ["input:pointer", "output:pointer"]:
        raise ValueError("The legacy compiler ABI is unsupported")
    profile = binding_profile(binding, compiler_provenance)
    pipeline = lowering_pipeline(optimization_recipe, profile)
    flags = ptxas_flags(profile)
    target_description = profiles.profile(profile)
    validate_launch(binding, profile)
    if binding.get("smem_optin", False) and (not generic or compiler_provenance.get("argument_metadata") != "contract-facts"):
        raise ValueError("Shared memory opt-in requires checked native emission with contract facts")
    pins = json.loads(pins_path.read_text())
    resolved = profiles.resolve_pins(pins, profile)
    tools, versions, toolchain_record = toolchain.backend_toolchain(
        resolved, lambda name: profiles.expected_tool_sha256(resolved, name), lambda tool: command([tool, "--version"]))
    mlir_opt, ptxas, cuobjdump = tools["mlir_opt"], tools["ptxas"], tools["cuobjdump"]
    libraries = backend_libraries(ptxas, optimization_recipe, profile)
    destination = Path(destination).resolve()
    destination.mkdir(parents=True, exist_ok=True)
    files = {name: destination / filename for name, filename in (
        ("compiler_emission", "candidate.mlir"), ("parsed", "candidate.parsed.mlir"),
        ("nvvm", "nvvm.mlir"), ("assembly_container", "assembly.mlir"),
        ("ptx", "candidate.ptx"), ("cubin", "candidate.cubin"),
        ("inspection", "inspection.txt"), ("sass", "candidate.sass"))}
    if type(disassemble) is not bool:
        raise ValueError("disassemble must be boolean")
    if not disassemble:
        del files["sass"]
    files["compiler_emission"].write_bytes(emitted)
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")
    commands = [
        [mlir_opt, files["compiler_emission"], "-o", files["parsed"]],
        [mlir_opt, files["compiler_emission"], "--pass-pipeline=" + pipeline, "-o", files["nvvm"]],
        [mlir_opt, files["nvvm"], f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}", "-o", files["assembly_container"]],
    ]
    for arguments in commands[:2]:
        command(arguments, env=env)
    if binding.get("smem_optin", False):
        externalize_dynamic_shared_memory(files["nvvm"])
    tensor_maps_by_value = binding.get("tensor_map_passing") == "grid-constant"
    if tensor_maps_by_value:
        grid_constant_tensor_maps(files["nvvm"], entry_point, argument_abi)
    command(commands[2], env=env)
    ptx = extract_ptx(files["assembly_container"].read_text())
    native_abi = binding["argument_abi"] + (["pointer"] if binding.get("cooperative") else [])
    validate_ptx(ptx, entry_point, native_abi, declared_approximations(binding), profile, emitted,
                 tensor_maps_by_value=tensor_maps_by_value)
    if binding.get("smem_optin", False):
        arenas = re.findall(rb"\.extern\s+\.shared\s+\.align\s+(\d+)\s+\.b8\s+\w+\[\]", ptx)
        if len(arenas) != 1 or int(arenas[0]) < 16:
            raise ValueError("PTX does not preserve the aligned dynamic shared memory arena")
    files["ptx"].write_bytes(ptx)
    assembler_command = [ptxas, *flags, files["ptx"], "-o", files["cubin"]]
    command(assembler_command, env=env)
    commands.append(assembler_command)
    inspected = command([cuobjdump, "-res-usage", files["cubin"]]) + "\n" + command([cuobjdump, "-elf", files["cubin"]])
    if not re.search(r"\bsm=" + re.escape(target_description["cubin_sm"]) + r"(?:,|\s|$)", inspected):
        raise ValueError("The cubin architecture differs from " + target_description["sm_target"])
    resources = parse_cuobjdump_output(inspected, entry_point=entry_point, profile=profile)
    if not check_deployment_obligations(resources, binding, profile):
        raise ValueError("The compiler candidate exceeds the deployment bounds")
    files["inspection"].write_text(inspected)
    if disassemble:
        files["sass"].write_text(command([cuobjdump, "--dump-sass", files["cubin"]]))
    receipt = {
        "schema": ("kcert.experimental-mlir-nvvm-build/v1" if experimental else
                   "kcert.source-mlir-nvvm-build/v1" if generic else "kcert.relu-mlir-nvvm-build/v1"),
        "assurance": "experimental-unverified" if experimental else "compiler-emission-recorded; downstream-external",
        "compiler_provenance": compiler_provenance, "binding": binding, "pins": pins,
        "pins_sha256": sha256(pins_path.read_bytes()), "versions": versions,
        "optimization_recipe": optimization_recipe,
        "lowering_pipeline": pipeline, "ptxas_flags": flags,
        "libraries": libraries,
        "commands": [[str(argument) for argument in arguments] for arguments in commands],
        "resources": resources, "backend_source_sha256": sha256(Path(__file__).read_bytes()),
        "tools": {name: {"path": str(path), "sha256": file_sha256(path)}
                  for name, path in (("mlir_opt", mlir_opt), ("ptxas", ptxas), ("cuobjdump", cuobjdump))},
        "toolchain": toolchain_record,
        "files": {name: {"path": str(path), "sha256": sha256(path.read_bytes())} for name, path in files.items()},
    }
    if not disassemble:
        receipt["disassembly"] = False
    if experimental:
        receipt["formal_refinement"] = False
    receipt["receipt_sha256"] = sha256(json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode())
    result = destination / "build.json"
    result.write_text(json.dumps(receipt, indent=2) + "\n")
    return result
