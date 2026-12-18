"""KCert backend receipt builder for certified multi-GPU collective kernels.

Runs KCert's genuine MLIR -> NVVM -> PTX -> ``validate_ptx`` -> ``ptxas`` ->
``cubin`` -> ``cuobjdump`` inspection + SASS collective-hygiene audit pipeline
for emissions produced by ``outputs/public/multigpu_core``, producing a signed
``build.json`` receipt with schema ``kcert.multigpu-collective-build/v1``.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
from typing import Any

from runtime import profiles
from runtime import toolchain
from runtime.backend import mlir_nvvm
from runtime.deploy.cubin_inspector import check_deployment_obligations, parse_cuobjdump_output
from runtime.file_digest import file_sha256

SCHEMA = "kcert.multigpu-collective-build/v1"
DEFAULT_PROFILE = mlir_nvvm.DEFAULT_PROFILE

_SHA256_RE = re.compile(r"[0-9a-f]{64}")
_SASS_INSTR_RE = re.compile(
    r"^\s*/\*[0-9a-fA-F]+\*/\s+(?:@!?U?P\d+\s+)?([A-Z][A-Z0-9_.]*)"
)


def _is_executable(path: Path) -> bool:
    try:
        return path.is_file() and os.access(path, os.X_OK)
    except OSError:
        return False


def _toolchain_root() -> Path | None:
    root = os.environ.get("KCERT_TOOLCHAIN_ROOT") or os.environ.get("KDSL_TOOLCHAIN_ROOT")
    return Path(root).expanduser() if root else None


def _resolve_pins_file(pins_path: Path | None) -> Path:
    if pins_path is not None:
        return Path(pins_path).expanduser().resolve()
    for var in ("KCERT_TOOLCHAIN_PINS", "KDSL_TOOLCHAIN_PINS"):
        env_pins = os.environ.get(var)
        if env_pins:
            return Path(env_pins).expanduser().resolve()
    tc_root = _toolchain_root()
    if tc_root is not None:
        candidate = tc_root / "toolchain_pins.json"
        if candidate.is_file():
            return candidate.resolve()
    return toolchain.PINS


def _resolve_multigpu_toolchain(
    pins_path: Path | None,
    profile: str,
) -> tuple[Path, dict[str, Any], dict[str, Path], dict[str, str], dict[str, Any]]:
    """Resolve pinned backend tools via env overrides, pins, toolchain root, and PATH."""
    pins_file = _resolve_pins_file(pins_path)
    pins = json.loads(pins_file.read_text())
    resolved = profiles.resolve_pins(pins, profile)
    paths_map = dict(resolved.get("paths") or {})

    tc_root = _toolchain_root()
    if tc_root is not None:
        root_hints = {
            "mlir_opt": tc_root / "llvm" / "bin" / "mlir-opt",
            "ptxas": tc_root.parent / "cuda-12.3" / "bin" / "ptxas",
            "cuobjdump": tc_root.parent / "cuda-12.3" / "bin" / "cuobjdump",
        }
        for name, hint_path in root_hints.items():
            if os.environ.get(toolchain.ENV_OVERRIDES[name]):
                continue
            pinned_hint = paths_map.get(name)
            if isinstance(pinned_hint, str) and _is_executable(Path(pinned_hint).expanduser()):
                continue
            if _is_executable(hint_path):
                paths_map[name] = str(hint_path)

    resolved["paths"] = paths_map
    tools, versions, toolchain_record = toolchain.backend_toolchain(
        resolved,
        lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: mlir_nvvm.command([tool, "--version"]),
    )
    return pins_file, pins, tools, versions, toolchain_record


def audit_sass_collective_hygiene(sass_text: str) -> dict[str, Any]:
    """Summarize multi-GPU collective & numerical SASS instructions from cuobjdump output."""
    opcode_counts: dict[str, int] = {}
    total_instructions = 0

    for line in sass_text.splitlines():
        match = _SASS_INSTR_RE.match(line)
        if not match:
            continue
        opcode = match.group(1)
        opcode_counts[opcode] = opcode_counts.get(opcode, 0) + 1
        total_instructions += 1

    def _count_matching(predicate) -> int:
        return sum(count for op, count in opcode_counts.items() if predicate(op))

    membar_all_sys = _count_matching(lambda op: op == "MEMBAR.ALL.SYS" or op.startswith("MEMBAR.ALL.SYS."))
    membar_all_gpu = _count_matching(lambda op: op == "MEMBAR.ALL.GPU" or op.startswith("MEMBAR.ALL.GPU."))
    membar_any_sys = _count_matching(lambda op: op.startswith("MEMBAR") and ".SYS" in op)
    stg_strong_sys = _count_matching(
        lambda op: op.startswith("STG") and ".STRONG.SYS" in op
    )
    ldg_strong_sys = _count_matching(
        lambda op: op.startswith("LDG") and ".STRONG.SYS" in op
    )
    bar_sync = _count_matching(lambda op: op == "BAR.SYNC" or op.startswith("BAR.SYNC."))
    ffma = _count_matching(lambda op: op == "FFMA" or op.startswith("FFMA."))
    atomg_sys = _count_matching(lambda op: op.startswith("ATOMG") and ".SYS" in op)
    atomg_gpu = _count_matching(lambda op: op.startswith("ATOMG") and ".GPU" in op)
    redg_sys = _count_matching(lambda op: op.startswith("REDG") and ".SYS" in op)
    stg_total = _count_matching(lambda op: op == "STG" or op.startswith("STG."))
    ldg_total = _count_matching(lambda op: op == "LDG" or op.startswith("LDG."))
    sys_scope_total = membar_any_sys + stg_strong_sys + ldg_strong_sys + atomg_sys + redg_sys

    return {
        "MEMBAR.ALL.SYS": membar_all_sys,
        "STG.E.STRONG.SYS": stg_strong_sys,
        "LDG.E.STRONG.SYS": ldg_strong_sys,
        "MEMBAR.ALL.GPU": membar_all_gpu,
        "BAR.SYNC": bar_sync,
        "FFMA": ffma,
        "ATOMG_SYS": atomg_sys,
        "ATOMG_GPU": atomg_gpu,
        "REDG_SYS": redg_sys,
        "STG_TOTAL": stg_total,
        "LDG_TOTAL": ldg_total,
        "SYS_SCOPE_TOTAL": sys_scope_total,
        "has_sys_scope_ops": sys_scope_total > 0,
        "total_instructions": total_instructions,
        "opcode_counts": dict(sorted(opcode_counts.items())),
    }


def invoke_multigpu_core(core_path: Path, args: list[str]) -> dict[str, Any]:
    """Invoke ``outputs/public/multigpu_core`` and enforce certification status."""
    executable = Path(core_path).expanduser().resolve()
    if not executable.is_file():
        raise FileNotFoundError(f"multigpu_core executable not found: {executable}")

    executable_sha256 = file_sha256(executable)
    proc = subprocess.run(
        [str(executable), *[str(arg) for arg in args]],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip()
        raise RuntimeError(
            f"multigpu_core failed with exit code {proc.returncode}: {detail}"
        )

    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"multigpu_core produced invalid JSON stdout: {exc}\n{proc.stdout[:512]}"
        ) from exc

    if not isinstance(payload, dict):
        raise RuntimeError("multigpu_core stdout JSON must be an object")

    status = payload.get("status")
    if status != "certified":
        raise RuntimeError(
            f"multigpu_core did not certify emission (status={status!r}): {payload}"
        )
    if payload.get("protocol_verified") is not True:
        raise RuntimeError(
            "multigpu_core emission failed protocol verification "
            f"(protocol_verified={payload.get('protocol_verified')!r})"
        )

    result = dict(payload)
    result["compiler_executable_sha256"] = executable_sha256
    result["compiler_executable_path"] = str(executable)
    return result


def build_multigpu_emission(
    emitted: bytes,
    destination: Path,
    *,
    binding: dict[str, Any],
    compiler_provenance: dict[str, Any],
    pins_path: Path | None = None,
    profile: str = DEFAULT_PROFILE,
    optimization_recipe: str = "baseline",
    disassemble: bool = True,
) -> dict[str, Any]:
    """Lower, validate, assemble, inspect, and sign a certified multi-GPU MLIR emission."""
    if type(emitted) is not bytes or not emitted:
        raise ValueError("The compiler emission must contain non-empty bytes")
    if not isinstance(binding, dict):
        raise ValueError("The backend binding must be a dict")
    if not isinstance(compiler_provenance, dict):
        raise ValueError("The compiler provenance must be a dict")
    if type(disassemble) is not bool:
        raise ValueError("disassemble must be boolean")

    entry_point = binding.get("entry_point")
    if not isinstance(entry_point, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", entry_point):
        raise ValueError(f"Invalid entry_point: {entry_point!r}")
    argument_abi = binding.get("argument_abi")
    if not isinstance(argument_abi, list) or not all(isinstance(a, str) for a in argument_abi):
        raise ValueError("The compiler argument_abi must be a list of ABI type names")

    normalized_binding = dict(binding)
    dynamic_smem = int(normalized_binding.get("dynamic_smem_bytes", 0))
    normalized_binding["dynamic_smem_bytes"] = dynamic_smem
    if "smem_optin" not in normalized_binding:
        normalized_binding["smem_optin"] = dynamic_smem > 0
    else:
        normalized_binding["smem_optin"] = bool(normalized_binding["smem_optin"])
    normalized_binding["cooperative"] = bool(normalized_binding.get("cooperative", False))
    if "requires_coresidency" in normalized_binding:
        normalized_binding["requires_coresidency"] = bool(
            normalized_binding["requires_coresidency"]
        )

    emission_digest = mlir_nvvm.sha256(emitted)
    provenance = dict(compiler_provenance)
    if "emission_sha256" in provenance:
        if provenance["emission_sha256"] != emission_digest:
            raise ValueError("Compiler emission provenance does not match these bytes")
    else:
        provenance["emission_sha256"] = emission_digest

    if "compiler_executable_sha256" in provenance:
        exe_sha = provenance["compiler_executable_sha256"]
        if not isinstance(exe_sha, str) or not _SHA256_RE.fullmatch(exe_sha):
            raise ValueError("The compiler executable sha256 is malformed")

    pipeline = mlir_nvvm.lowering_pipeline(optimization_recipe, profile)
    flags = mlir_nvvm.ptxas_flags(profile)
    target_description = profiles.profile(profile)
    mlir_nvvm.validate_launch(normalized_binding, profile)

    pins_file, pins, tools, versions, toolchain_record = _resolve_multigpu_toolchain(
        pins_path, profile
    )
    mlir_opt = tools["mlir_opt"]
    ptxas = tools["ptxas"]
    cuobjdump = tools["cuobjdump"]
    libraries = mlir_nvvm.backend_libraries(ptxas, optimization_recipe, profile)

    dest = Path(destination).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    files: dict[str, Path] = {
        "compiler_emission": dest / "candidate.mlir",
        "parsed": dest / "candidate.parsed.mlir",
        "nvvm": dest / "nvvm.mlir",
        "assembly_container": dest / "assembly.mlir",
        "ptx": dest / "candidate.ptx",
        "cubin": dest / "candidate.cubin",
        "inspection": dest / "inspection.txt",
    }
    if disassemble:
        files["sass"] = dest / "candidate.sass"

    files["compiler_emission"].write_bytes(emitted)

    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    cmd_parse = [mlir_opt, files["compiler_emission"], "-o", files["parsed"]]
    cmd_lower = [
        mlir_opt,
        files["compiler_emission"],
        "--pass-pipeline=" + pipeline,
        "-o",
        files["nvvm"],
    ]
    cmd_binary = [
        mlir_opt,
        files["nvvm"],
        f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
        "-o",
        files["assembly_container"],
    ]

    mlir_nvvm.command(cmd_parse, env=env)
    mlir_nvvm.command(cmd_lower, env=env)
    if normalized_binding["smem_optin"] and b"gpu.dynamic_shared_memory" in emitted:
        mlir_nvvm.externalize_dynamic_shared_memory(files["nvvm"])
    mlir_nvvm.command(cmd_binary, env=env)

    ptx = mlir_nvvm.extract_ptx(files["assembly_container"].read_text())
    native_abi = list(normalized_binding["argument_abi"]) + (
        ["pointer"] if normalized_binding["cooperative"] else []
    )
    mlir_nvvm.validate_ptx(
        ptx,
        entry_point,
        native_abi,
        mlir_nvvm.declared_approximations(normalized_binding),
        profile,
        emitted,
    )
    if normalized_binding["smem_optin"] and b"gpu.dynamic_shared_memory" in emitted:
        arenas = re.findall(rb"\.extern\s+\.shared\s+\.align\s+(\d+)\s+\.b8\s+\w+\[\]", ptx)
        if len(arenas) != 1 or int(arenas[0]) < 16:
            raise ValueError("PTX does not preserve the aligned dynamic shared memory arena")

    files["ptx"].write_bytes(ptx)

    cmd_ptxas = [ptxas, *flags, files["ptx"], "-o", files["cubin"]]
    mlir_nvvm.command(cmd_ptxas, env=env)

    commands = [cmd_parse, cmd_lower, cmd_binary, cmd_ptxas]

    inspected = (
        mlir_nvvm.command([cuobjdump, "-res-usage", files["cubin"]])
        + "\n"
        + mlir_nvvm.command([cuobjdump, "-elf", files["cubin"]])
    )
    if not re.search(r"\bsm=" + re.escape(target_description["cubin_sm"]) + r"(?:,|\s|$)", inspected):
        raise ValueError("The cubin architecture differs from " + target_description["sm_target"])
    resources = parse_cuobjdump_output(inspected, entry_point=entry_point, profile=profile)
    if not check_deployment_obligations(resources, normalized_binding, profile):
        raise ValueError("The compiler candidate exceeds the deployment bounds")
    files["inspection"].write_text(inspected)

    sass_audit: dict[str, Any] | None = None
    if disassemble:
        sass_text = mlir_nvvm.command([cuobjdump, "--dump-sass", files["cubin"]])
        files["sass"].write_text(sass_text)
        sass_audit = audit_sass_collective_hygiene(sass_text)

    receipt: dict[str, Any] = {
        "schema": SCHEMA,
        "assurance": "compiler-emission-recorded; downstream-external",
        "profile": profile,
        "compiler_provenance": provenance,
        "binding": normalized_binding,
        "pins": pins,
        "pins_sha256": mlir_nvvm.sha256(pins_file.read_bytes()),
        "versions": versions,
        "optimization_recipe": optimization_recipe,
        "lowering_pipeline": pipeline,
        "ptxas_flags": flags,
        "libraries": libraries,
        "commands": [[str(arg) for arg in cmd] for cmd in commands],
        "resources": resources,
        "sass_audit": sass_audit,
        "backend_source_sha256": mlir_nvvm.sha256(Path(__file__).read_bytes()),
        "tools": {
            name: {"path": str(path), "sha256": file_sha256(path)}
            for name, path in (("mlir_opt", mlir_opt), ("ptxas", ptxas), ("cuobjdump", cuobjdump))
        },
        "toolchain": toolchain_record,
        "files": {
            name: {"path": str(path), "sha256": mlir_nvvm.sha256(path.read_bytes())}
            for name, path in files.items()
        },
    }
    if not disassemble:
        receipt["disassembly"] = False

    receipt["receipt_sha256"] = mlir_nvvm.sha256(
        json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode()
    )
    receipt_path = dest / "build.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")

    return {**receipt, "receipt_path": str(receipt_path)}


def verify_multigpu_receipt(receipt_path: Path) -> dict[str, Any]:
    """Verify the ``receipt_sha256`` and every recorded file digest of a ``build.json`` receipt."""
    path = Path(receipt_path).resolve()
    data = json.loads(path.read_text())
    if data.get("schema") != SCHEMA:
        raise ValueError(f"Unexpected receipt schema: {data.get('schema')!r}")
    recorded_sha = data.get("receipt_sha256")
    if not isinstance(recorded_sha, str) or not _SHA256_RE.fullmatch(recorded_sha):
        raise ValueError("Missing or malformed receipt_sha256")

    unsigned = {k: v for k, v in data.items() if k != "receipt_sha256"}
    expected_sha = mlir_nvvm.sha256(
        json.dumps(unsigned, sort_keys=True, separators=(",", ":")).encode()
    )
    if recorded_sha != expected_sha:
        raise ValueError(
            f"Receipt digest mismatch: recorded {recorded_sha}, computed {expected_sha}"
        )

    for name, info in data.get("files", {}).items():
        file_path = Path(info["path"])
        if not file_path.is_file():
            raise FileNotFoundError(f"Receipt file {name!r} is missing: {file_path}")
        actual = mlir_nvvm.sha256(file_path.read_bytes())
        if actual != info["sha256"]:
            raise ValueError(
                f"Receipt file {name!r} digest mismatch: recorded {info['sha256']}, actual {actual}"
            )

    return data


def compile_certified_multigpu_kernel(
    core_path: Path,
    kernel_args: list[str],
    destination: Path,
    *,
    profile: str = DEFAULT_PROFILE,
    optimization_recipe: str = "baseline",
    pins_path: Path | None = None,
    disassemble: bool = True,
) -> dict[str, Any]:
    """Invoke ``multigpu_core``, verify certification, and build the signed cubin receipt."""
    core_output = invoke_multigpu_core(core_path, kernel_args)

    raw_mlir = (
        core_output.get("mlir")
        or core_output.get("emission")
        or core_output.get("emitted_mlir")
    )
    if isinstance(raw_mlir, str):
        emitted = raw_mlir.encode("utf-8")
    elif isinstance(raw_mlir, bytes):
        emitted = raw_mlir
    else:
        raise RuntimeError(
            "multigpu_core certified output did not include an MLIR emission "
            "(expected 'mlir', 'emission', or 'emitted_mlir')"
        )
    if not emitted:
        raise RuntimeError("multigpu_core returned an empty MLIR emission")

    if isinstance(core_output.get("binding"), dict):
        binding = dict(core_output["binding"])
    else:
        binding = {
            key: core_output[key]
            for key in (
                "entry_point",
                "argument_abi",
                "grid_dim",
                "block_dim",
                "dynamic_smem_bytes",
                "cooperative",
                "requires_coresidency",
                "smem_optin",
                "target",
                "numerical_contract",
                "numerical_evidence",
                "world_size",
                "num_channels",
                "max_ep_per_launch",
            )
            if key in core_output
        }

    base_prov = (
        dict(core_output["compiler_provenance"])
        if isinstance(core_output.get("compiler_provenance"), dict)
        else {}
    )
    compiler_provenance: dict[str, Any] = {
        **base_prov,
        "schema": base_prov.get("schema", "kcert.multigpu-core-emission/v1"),
        "status": core_output["status"],
        "protocol_verified": core_output["protocol_verified"],
        "compiler_executable_sha256": core_output["compiler_executable_sha256"],
        "compiler_executable_path": core_output["compiler_executable_path"],
        "emission_sha256": mlir_nvvm.sha256(emitted),
        "kernel_args": [str(arg) for arg in kernel_args],
    }
    for meta_key in (
        "kernel",
        "collective",
        "protocol",
        "world_size",
        "certificates",
        "check_and_emit_ms",
        "entry_point",
    ):
        if meta_key in core_output and meta_key not in compiler_provenance:
            compiler_provenance[meta_key] = core_output[meta_key]

    receipt = build_multigpu_emission(
        emitted,
        destination,
        binding=binding,
        compiler_provenance=compiler_provenance,
        pins_path=pins_path,
        profile=profile,
        optimization_recipe=optimization_recipe,
        disassemble=disassemble,
    )
    return {
        **receipt,
        "cubin_path": receipt["files"]["cubin"]["path"],
        "core_output": core_output,
    }


__all__ = [
    "DEFAULT_PROFILE",
    "SCHEMA",
    "audit_sass_collective_hygiene",
    "build_multigpu_emission",
    "compile_certified_multigpu_kernel",
    "invoke_multigpu_core",
    "verify_multigpu_receipt",
]
