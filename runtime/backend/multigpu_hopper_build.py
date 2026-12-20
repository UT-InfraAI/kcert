"""Backwards-compatible Hopper (``sm_90a``) SASS hygiene auditor and build facade.

Delegates toolchain resolution, MLIR -> NVVM -> PTX -> ``ptxas`` -> ``cubin`` ->
``cuobjdump`` building, fail-closed sync translation validation, and receipt
verification directly to ``runtime.backend.multigpu_build``.
"""
from __future__ import annotations

from pathlib import Path
import re
from typing import Any

from runtime.backend.multigpu_build import (
    ALLOWED_FORMAT_MODIFIERS,
    SUPPORTED_PROFILES,
    audit_sass_collective_hygiene,
    build_multigpu_emission,
    compile_certified_multigpu_kernel,
    resolve_target_profile as _resolve_target_profile_base,
    verify_multigpu_receipt,
)

SCHEMA = "kcert.multigpu-hopper-build/v1"
DEFAULT_PROFILE = "h100@v0"


def resolve_target_profile(profile: str | None = None, arch: str | None = None) -> str:
    """Resolve a target profile id from explicit ``profile`` or ``arch`` (default ``h100@v0``)."""
    return _resolve_target_profile_base(profile=profile, arch=arch, default_profile=DEFAULT_PROFILE)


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
    """Audit Hopper (``sm_90a``) and A100 (``sm_80``) SASS collective & numerical hygiene."""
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
    ldgmc = int(base.get("LDGMC", 0))
    multimem_total = int(base.get("MULTIMEM_TOTAL", 0))

    ptx_fence_proxy_async = 0
    ptx_tma_wait_group_0 = 0
    ptx_wgmma_mma_async = 0
    ptx_multimem_ops = 0
    ptx_has_ftz = False
    ptx_has_approx = False
    if ptx_text is not None:
        code = re.sub(r"/\*.*?\*/|//[^\n]*", "", ptx_text, flags=re.DOTALL)
        ptx_fence_proxy_async = len(re.findall(r"\bfence\.proxy\.async(?:\.[a-z:_]+)*\b", code))
        ptx_tma_wait_group_0 = len(re.findall(r"\bcp\.async\.bulk\.wait_group(?:\.read)?\s+0\b", code))
        ptx_wgmma_mma_async = len(re.findall(r"\bwgmma\.mma_async\b", code))
        ptx_multimem_ops = len(re.findall(r"\bmultimem\.[a-z0-9_.]+\b", code))
        ptx_has_ftz = bool(re.search(r"\.ftz\b", code))
        ptx_has_approx = bool(re.search(r"\.approx\b", code))

    fence_proxy_async_total = fence_view_async_total
    has_tma_proxy_fence = fence_view_async_total > 0
    has_wgmma = gmma_total > 0
    has_multimem = multimem_total > 0 or ptx_multimem_ops > 0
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
        "LDGMC": ldgmc,
        "MULTIMEM_TOTAL": multimem_total,
        "ptx_fence_proxy_async": ptx_fence_proxy_async,
        "ptx_tma_wait_group_0": ptx_tma_wait_group_0,
        "ptx_wgmma_mma_async": ptx_wgmma_mma_async,
        "ptx_multimem_ops": ptx_multimem_ops,
        "ptx_has_ftz": ptx_has_ftz,
        "ptx_has_approx": ptx_has_approx,
        "has_tma_proxy_fence": has_tma_proxy_fence,
        "has_wgmma": has_wgmma,
        "has_multimem": has_multimem,
        "membar_gpu_zero": membar_gpu_zero,
        "regs": regs,
        "stack_bytes": stack_bytes,
        "stack_bytes_ok": stack_bytes_ok,
        "hygiene_ok": len(violations) == 0,
        "violations": violations,
    }


def _make_hopper_sass_auditor(
    *,
    disassemble: bool,
    require_sys_scope: bool,
    require_tma_proxy_fence: bool,
    require_wgmma: bool,
    require_zero_membar_gpu: bool,
    max_stack_bytes: int,
):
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

    def _audit(sass_text: str, resources: dict[str, Any], ptx_text: str) -> dict[str, Any]:
        audit = audit_hopper_sass_hygiene(
            sass_text,
            resources=resources,
            ptx_text=ptx_text,
            require_sys_scope=require_sys_scope,
            require_tma_proxy_fence=require_tma_proxy_fence,
            require_wgmma=require_wgmma,
            require_zero_membar_gpu=require_zero_membar_gpu,
            max_stack_bytes=max_stack_bytes,
        )
        if not audit["hygiene_ok"]:
            raise ValueError(
                "Hopper SASS hygiene audit failed: " + "; ".join(audit["violations"])
            )
        return audit

    return _audit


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
    sync_manifest: list[dict[str, Any]] | None = None,
    require_sys_scope: bool = True,
    require_tma_proxy_fence: bool = False,
    require_wgmma: bool = False,
    require_zero_membar_gpu: bool = False,
    max_stack_bytes: int = 0,
) -> dict[str, Any]:
    """Delegate Hopper/A100 build to ``build_multigpu_emission`` with Hopper SASS hygiene auditing."""
    auditor = _make_hopper_sass_auditor(
        disassemble=disassemble,
        require_sys_scope=require_sys_scope,
        require_tma_proxy_fence=require_tma_proxy_fence,
        require_wgmma=require_wgmma,
        require_zero_membar_gpu=require_zero_membar_gpu,
        max_stack_bytes=max_stack_bytes,
    )
    target_profile = resolve_target_profile(profile=profile, arch=arch)
    return build_multigpu_emission(
        emitted,
        destination,
        binding=binding,
        compiler_provenance=compiler_provenance,
        pins_path=pins_path,
        profile=target_profile,
        optimization_recipe=optimization_recipe,
        disassemble=disassemble,
        sync_manifest=sync_manifest,
        max_stack_bytes=max_stack_bytes,
        sass_auditor=auditor,
        receipt_schema=SCHEMA,
    )


def compile_hopper_multigpu_kernel(
    core_path: Path,
    kernel_args: list[str],
    destination: Path,
    *,
    profile: str | None = None,
    arch: str | None = None,
    optimization_recipe: str = "baseline",
    pins_path: Path | None = None,
    disassemble: bool = True,
    sync_manifest: list[dict[str, Any]] | None = None,
    require_sync_manifest: bool = False,
    require_sys_scope: bool = True,
    require_tma_proxy_fence: bool = False,
    require_wgmma: bool = False,
    require_zero_membar_gpu: bool = False,
    max_stack_bytes: int = 0,
) -> dict[str, Any]:
    """Delegate Hopper ``multigpu_core`` compilation to ``compile_certified_multigpu_kernel``."""
    auditor = _make_hopper_sass_auditor(
        disassemble=disassemble,
        require_sys_scope=require_sys_scope,
        require_tma_proxy_fence=require_tma_proxy_fence,
        require_wgmma=require_wgmma,
        require_zero_membar_gpu=require_zero_membar_gpu,
        max_stack_bytes=max_stack_bytes,
    )
    target_profile = resolve_target_profile(profile=profile, arch=arch)
    return compile_certified_multigpu_kernel(
        core_path,
        kernel_args,
        destination,
        profile=target_profile,
        optimization_recipe=optimization_recipe,
        pins_path=pins_path,
        disassemble=disassemble,
        sync_manifest=sync_manifest,
        require_sync_manifest=require_sync_manifest,
        max_stack_bytes=max_stack_bytes,
        sass_auditor=auditor,
        receipt_schema=SCHEMA,
    )


def verify_hopper_multigpu_receipt(receipt_path: Path) -> dict[str, Any]:
    """Verify the ``receipt_sha256`` and every recorded file digest of a Hopper ``build.json`` receipt."""
    return verify_multigpu_receipt(receipt_path, expected_schema=SCHEMA)


__all__ = [
    "ALLOWED_FORMAT_MODIFIERS",
    "DEFAULT_PROFILE",
    "SCHEMA",
    "SUPPORTED_PROFILES",
    "audit_hopper_sass_hygiene",
    "build_hopper_multigpu_emission",
    "compile_hopper_multigpu_kernel",
    "resolve_target_profile",
    "verify_hopper_multigpu_receipt",
]
