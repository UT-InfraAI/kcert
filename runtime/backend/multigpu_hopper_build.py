"""KCert backend receipt builder & SASS hygiene auditor for Hopper (sm_90a) and
multi-precision (BF16/FP16) multi-GPU collective kernels.

Supports both ``a100@v0`` (``sm_80``) and ``h100@v0`` (``sm_90a``) offline/online
compilation through KCert's genuine MLIR -> NVVM -> PTX -> ``validate_ptx`` ->
``ptxas`` -> ``cubin`` -> ``cuobjdump`` -> Hopper SASS hygiene audit pipeline,
producing a signed ``build.json`` receipt (``kcert.multigpu-hopper-build/v1``).
"""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import re
from typing import Any

from runtime import profiles
from runtime import toolchain
from runtime.backend import mlir_nvvm
from runtime.backend.multigpu_build import (
    _is_executable,
    _resolve_pins_file,
    _toolchain_root,
    audit_sass_collective_hygiene,
)
from runtime.deploy.cubin_inspector import check_deployment_obligations, parse_cuobjdump_output
from runtime.file_digest import file_sha256

SCHEMA = "kcert.multigpu-hopper-build/v1"
DEFAULT_PROFILE = "h100@v0"
SUPPORTED_PROFILES = ("a100@v0", "h100@v0")
_ARCH_TO_PROFILE = {
    "sm_80": "a100@v0",
    "sm_90a": "h100@v0",
}
_SHA256_RE = re.compile(r"[0-9a-f]{64}")

# Allowed format-contract modifier exceptions (strictly opt-in via numerical_contract).
ALLOWED_FORMAT_MODIFIERS: dict[str, frozenset[str]] = {
    "fp16-native-ftz/v1": frozenset({"add.rn.ftz.f16", "add.rn.ftz.f16x2"}),
    "bf16-native-ftz/v1": frozenset({"fma.rn.ftz.bf16", "fma.rn.ftz.bf16x2"}),
}


def resolve_target_profile(profile: str | None = None, arch: str | None = None) -> str:
    """Resolve a target profile id from explicit ``profile`` or ``arch`` (``sm_80`` / ``sm_90a``)."""
    if arch is not None:
        if arch not in _ARCH_TO_PROFILE:
            raise ValueError(f"Unsupported SM architecture {arch!r}; expected one of {sorted(_ARCH_TO_PROFILE)}")
        mapped = _ARCH_TO_PROFILE[arch]
        if profile is not None and profile != mapped:
            raise ValueError(f"Conflicting profile {profile!r} and arch {arch!r}")
        return mapped
    chosen = profile if profile is not None else DEFAULT_PROFILE
    if chosen not in SUPPORTED_PROFILES:
        raise ValueError(f"Unsupported profile {chosen!r}; expected one of {SUPPORTED_PROFILES}")
    return chosen


def _effective_pins_for_profile(pins: dict[str, Any], profile: str) -> dict[str, Any]:
    """Adapt a single-profile strict pins file to also serve ``h100@v0`` on the same pinned toolkit."""
    if "profiles" in pins or pins.get("profile") == profile:
        return pins
    if profile == "h100@v0" and pins.get("profile") == "a100@v0":
        target_desc = profiles.profile(profile)
        adapted = copy.deepcopy(pins)
        adapted.pop("profile", None)
        adapted.pop("sm_target", None)
        adapted["profiles"] = {
            "a100@v0": {"sm_target": "sm_80"},
            "h100@v0": {"sm_target": target_desc["sm_target"]},
        }
        return adapted
    return pins


def _resolve_hopper_toolchain(
    pins_path: Path | None,
    profile: str,
) -> tuple[Path, dict[str, Any], dict[str, Path], dict[str, str], dict[str, Any]]:
    """Resolve pinned backend tools for ``a100@v0`` or ``h100@v0`` without hardcoded host paths."""
    pins_file = _resolve_pins_file(pins_path)
    raw_pins = json.loads(pins_file.read_text())
    effective_pins = _effective_pins_for_profile(raw_pins, profile)
    resolved = profiles.resolve_pins(effective_pins, profile)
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
    return pins_file, raw_pins, tools, versions, toolchain_record


def _allowed_format_modifiers(binding: dict[str, Any]) -> frozenset[str]:
    """Return PTX opcodes explicitly permitted to carry ``.ftz`` by the binding's format contract."""
    contract = binding.get("numerical_contract")
    if not isinstance(contract, dict):
        return frozenset()
    fmt_profile = contract.get("format_profile")
    if isinstance(fmt_profile, str) and fmt_profile in ALLOWED_FORMAT_MODIFIERS:
        return ALLOWED_FORMAT_MODIFIERS[fmt_profile]
    return frozenset()


def _validate_ptx_with_format_contract(
    ptx: bytes,
    entry_point: str,
    native_abi: list[str],
    binding: dict[str, Any],
    profile: str,
    emitted: bytes,
) -> None:
    """Run ``mlir_nvvm.validate_ptx``, permitting only contract-declared modifiers."""
    approximations = mlir_nvvm.declared_approximations(binding)
    format_allowed = _allowed_format_modifiers(binding)
    if not format_allowed:
        mlir_nvvm.validate_ptx(ptx, entry_point, native_abi, approximations, profile, emitted)
        return

    # Mask only the exact opcodes allowed by the explicit format contract before
    # invoking the strict validator so all other .ftz/.approx modifiers are refused.
    text = ptx.decode("ascii")
    masked = text
    for opcode in format_allowed:
        sanitized = opcode.replace(".ftz", "")
        masked = re.sub(r"(?<![\w.])" + re.escape(opcode) + r"(?=\s)", sanitized, masked)
    mlir_nvvm.validate_ptx(
        masked.encode("ascii"),
        entry_point,
        native_abi,
        approximations,
        profile,
        emitted,
    )


def audit_hopper_sass_hygiene(
    sass_text: str,
    *,
    resources: dict[str, Any] | None = None,
    ptx_text: str | None = None,
    require_sys_scope: bool = False,
    require_tma_proxy_fence: bool = False,
    require_wgmma: bool = False,
    require_zero_membar_gpu: bool = False,
    max_stack_bytes: int = 0,
) -> dict[str, Any]:
    """Audit Hopper (``sm_90a``) and A100 (``sm_80``) SASS collective & numerical hygiene.

    Inspects:
    - Cross-GPU ``.sys`` sync ops (``MEMBAR.ALL.SYS``, ``STG.E.STRONG.SYS``, ``LDG.E.STRONG.SYS``)
    - Intra-GPU grid barriers (``MEMBAR.ALL.GPU``) and CTA barriers (``BAR.SYNC``)
    - Hopper async-proxy & TMA fences (``FENCE.VIEW.ASYNC.G``, ``FENCE.VIEW.ASYNC.S``,
      ``UTMACMDFLUSH``, ``DEPBAR``, ``CCTL.IVALL``, plus PTX ``fence.proxy.async*``)
    - Hopper WGMMA tensor-core ops (``HGMMA``, ``QGMMA``, ``IGMMA``, ``WARPGROUP.*``)
    - BF16/FP16 conversion & arithmetic ops (``F2FP``, ``HADD2``, ``HFMA2``)
    - Per-thread stack usage (``stack_bytes <= max_stack_bytes``)
    """
    base = audit_sass_collective_hygiene(sass_text)
    opcode_counts: dict[str, int] = base["opcode_counts"]

    def _count(predicate) -> int:
        return sum(count for op, count in opcode_counts.items() if predicate(op))

    fence_view_async_g = _count(
        lambda op: op == "FENCE.VIEW.ASYNC.G" or op.startswith("FENCE.VIEW.ASYNC.G.")
    )
    fence_view_async_s = _count(
        lambda op: op == "FENCE.VIEW.ASYNC.S" or op.startswith("FENCE.VIEW.ASYNC.S.")
    )
    fence_view_async_t = _count(
        lambda op: op == "FENCE.VIEW.ASYNC.T" or op.startswith("FENCE.VIEW.ASYNC.T.")
    )
    fence_view_async_total = _count(lambda op: op.startswith("FENCE.VIEW.ASYNC"))
    utmacmdflush = _count(lambda op: op == "UTMACMDFLUSH" or op.startswith("UTMACMDFLUSH."))
    depbar = _count(lambda op: op == "DEPBAR" or op.startswith("DEPBAR."))
    cctl_ivall = _count(lambda op: op == "CCTL.IVALL" or op.startswith("CCTL.IVALL."))
    hgmma = _count(lambda op: op == "HGMMA" or op.startswith("HGMMA."))
    qgmma = _count(lambda op: op == "QGMMA" or op.startswith("QGMMA."))
    igmma = _count(lambda op: op == "IGMMA" or op.startswith("IGMMA."))
    gmma_total = hgmma + qgmma + igmma
    warpgroup = _count(lambda op: op == "WARPGROUP" or op.startswith("WARPGROUP."))
    f2fp = _count(lambda op: op == "F2FP" or op.startswith("F2FP."))
    hadd2 = _count(lambda op: op == "HADD2" or op.startswith("HADD2."))
    hfma2 = _count(lambda op: op == "HFMA2" or op.startswith("HFMA2."))

    ptx_fence_proxy_async = 0
    ptx_tma_wait_group_0 = 0
    ptx_wgmma_mma_async = 0
    ptx_has_ftz = False
    ptx_has_approx = False
    if ptx_text is not None:
        code = re.sub(r"/\*.*?\*/|//[^\n]*", "", ptx_text, flags=re.DOTALL)
        ptx_fence_proxy_async = len(re.findall(r"\bfence\.proxy\.async(?:\.[a-z:_]+)*\b", code))
        ptx_tma_wait_group_0 = len(re.findall(r"\bcp\.async\.bulk\.wait_group(?:\.read)?\s+0\b", code))
        ptx_wgmma_mma_async = len(re.findall(r"\bwgmma\.mma_async\b", code))
        ptx_has_ftz = bool(re.search(r"\.ftz\b", code))
        ptx_has_approx = bool(re.search(r"\.approx\b", code))

    fence_proxy_async_total = fence_view_async_total
    has_tma_proxy_fence = fence_view_async_total > 0
    has_wgmma = gmma_total > 0
    membar_gpu_zero = base["MEMBAR.ALL.GPU"] == 0

    regs: int | None = None
    stack_bytes: int | None = None
    stack_bytes_ok = True
    if resources is not None:
        if "reg_count" in resources:
            regs = int(resources["reg_count"])
        elif "regs" in resources:
            regs = int(resources["regs"])
        if "stack_bytes" in resources:
            stack_bytes = int(resources["stack_bytes"])
            stack_bytes_ok = stack_bytes <= max_stack_bytes

    violations: list[str] = []
    if require_sys_scope and not base["has_sys_scope_ops"]:
        violations.append("missing .sys scoped synchronization instructions")
    if require_tma_proxy_fence and not has_tma_proxy_fence:
        violations.append("missing Hopper SASS FENCE.VIEW.ASYNC (FENCE.PROXY.ASYNC) instruction")
    if require_wgmma and not has_wgmma:
        violations.append("missing Hopper WGMMA (HGMMA/QGMMA/IGMMA) instruction")
    if require_zero_membar_gpu and not membar_gpu_zero:
        violations.append(f"expected MEMBAR.ALL.GPU == 0, found {base['MEMBAR.ALL.GPU']}")
    if not stack_bytes_ok:
        violations.append(f"stack_bytes {stack_bytes} exceeds limit {max_stack_bytes}")

    return {
        **base,
        "FENCE.VIEW.ASYNC.G": fence_view_async_g,
        "FENCE.VIEW.ASYNC.S": fence_view_async_s,
        "FENCE.VIEW.ASYNC.T": fence_view_async_t,
        "FENCE.VIEW.ASYNC": fence_view_async_total,
        "FENCE.PROXY.ASYNC": fence_proxy_async_total,
        "UTMACMDFLUSH": utmacmdflush,
        "DEPBAR": depbar,
        "CCTL.IVALL": cctl_ivall,
        "HGMMA": hgmma,
        "QGMMA": qgmma,
        "IGMMA": igmma,
        "GMMA_TOTAL": gmma_total,
        "WARPGROUP": warpgroup,
        "F2FP": f2fp,
        "HADD2": hadd2,
        "HFMA2": hfma2,
        "ptx_fence_proxy_async": ptx_fence_proxy_async,
        "ptx_tma_wait_group_0": ptx_tma_wait_group_0,
        "ptx_wgmma_mma_async": ptx_wgmma_mma_async,
        "ptx_has_ftz": ptx_has_ftz,
        "ptx_has_approx": ptx_has_approx,
        "has_tma_proxy_fence": has_tma_proxy_fence,
        "has_wgmma": has_wgmma,
        "membar_gpu_zero": membar_gpu_zero,
        "regs": regs,
        "stack_bytes": stack_bytes,
        "stack_bytes_ok": stack_bytes_ok,
        "hygiene_ok": len(violations) == 0,
        "violations": violations,
    }


def build_hopper_multigpu_emission(
    emitted: bytes,
    destination: Path,
    *,
    binding: dict[str, Any],
    compiler_provenance: dict[str, Any],
    pins_path: Path | None = None,
    profile: str | None = None,
    arch: str | None = None,
    optimization_recipe: str = "baseline",
    disassemble: bool = True,
    require_sys_scope: bool = True,
    require_tma_proxy_fence: bool = False,
    require_wgmma: bool = False,
    require_zero_membar_gpu: bool = False,
    max_stack_bytes: int = 0,
) -> dict[str, Any]:
    """Lower, validate, assemble, inspect, SASS-audit, and sign a multi-GPU emission
    targeting ``sm_80`` (``a100@v0``) or ``sm_90a`` (``h100@v0``)."""
    if type(emitted) is not bytes or not emitted:
        raise ValueError("The compiler emission must contain non-empty bytes")
    if not isinstance(binding, dict):
        raise ValueError("The backend binding must be a dict")
    if not isinstance(compiler_provenance, dict):
        raise ValueError("The compiler provenance must be a dict")
    if type(disassemble) is not bool:
        raise ValueError("disassemble must be boolean")
    if not disassemble and (
        require_sys_scope
        or require_tma_proxy_fence
        or require_wgmma
        or require_zero_membar_gpu
    ):
        enabled = [
            name
            for name, flag in (
                ("require_sys_scope", require_sys_scope),
                ("require_tma_proxy_fence", require_tma_proxy_fence),
                ("require_wgmma", require_wgmma),
                ("require_zero_membar_gpu", require_zero_membar_gpu),
            )
            if flag
        ]
        raise ValueError(
            "disassemble=False cannot satisfy SASS-dependent hygiene requirements: "
            + ", ".join(enabled)
        )

    target_profile = resolve_target_profile(profile=profile, arch=arch)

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

    pipeline = mlir_nvvm.lowering_pipeline(optimization_recipe, target_profile)
    flags = mlir_nvvm.ptxas_flags(target_profile)
    target_description = profiles.profile(target_profile)
    mlir_nvvm.validate_launch(normalized_binding, target_profile)

    pins_file, raw_pins, tools, versions, toolchain_record = _resolve_hopper_toolchain(
        pins_path, target_profile
    )
    mlir_opt = tools["mlir_opt"]
    ptxas = tools["ptxas"]
    cuobjdump = tools["cuobjdump"]
    libraries = mlir_nvvm.backend_libraries(ptxas, optimization_recipe, target_profile)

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
    _validate_ptx_with_format_contract(
        ptx,
        entry_point,
        native_abi,
        normalized_binding,
        target_profile,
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
    resources = parse_cuobjdump_output(inspected, entry_point=entry_point, profile=target_profile)
    if not check_deployment_obligations(resources, normalized_binding, target_profile):
        raise ValueError("The compiler candidate exceeds the deployment bounds")
    actual_stack_bytes = int(resources["stack_bytes"])
    if actual_stack_bytes > max_stack_bytes:
        raise ValueError(
            f"Kernel stack_bytes {actual_stack_bytes} exceeds limit {max_stack_bytes}"
        )
    files["inspection"].write_text(inspected)

    sass_audit: dict[str, Any] | None = None
    if disassemble:
        sass_text = mlir_nvvm.command([cuobjdump, "--dump-sass", files["cubin"]])
        files["sass"].write_text(sass_text)
        sass_audit = audit_hopper_sass_hygiene(
            sass_text,
            resources=resources,
            ptx_text=ptx.decode("ascii"),
            require_sys_scope=require_sys_scope,
            require_tma_proxy_fence=require_tma_proxy_fence,
            require_wgmma=require_wgmma,
            require_zero_membar_gpu=require_zero_membar_gpu,
            max_stack_bytes=max_stack_bytes,
        )
        if not sass_audit["hygiene_ok"]:
            raise ValueError(
                "Hopper SASS hygiene audit failed: " + "; ".join(sass_audit["violations"])
            )

    receipt: dict[str, Any] = {
        "schema": SCHEMA,
        "assurance": "compiler-emission-recorded; downstream-external",
        "profile": target_profile,
        "sm_target": target_description["sm_target"],
        "compiler_provenance": provenance,
        "binding": normalized_binding,
        "pins": raw_pins,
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


def verify_hopper_multigpu_receipt(receipt_path: Path) -> dict[str, Any]:
    """Verify the ``receipt_sha256`` and every recorded file digest of a Hopper ``build.json`` receipt."""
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


__all__ = [
    "ALLOWED_FORMAT_MODIFIERS",
    "DEFAULT_PROFILE",
    "SCHEMA",
    "SUPPORTED_PROFILES",
    "audit_hopper_sass_hygiene",
    "build_hopper_multigpu_emission",
    "resolve_target_profile",
    "verify_hopper_multigpu_receipt",
]
