"""Positive and negative-control test suite for independent PTX/SASS
sync-skeleton translation validation (``runtime/backend/verify_emitted_sync.py``).

Covers:
1. Positive controls against REAL compiled PTX + SASS + cuobjdump resources
   from ``outputs/public/multigpu_core`` across A100 (``sm_80``) and Hopper
   (``sm_90a``), validated against BOTH canonical manifests AND the ACTUAL
   Rocq-exported ``sync_manifest`` returned by ``multigpu_core``:
   - ``twoshot_allreduce`` (CTA-settle & cooperative ``gpu_settle_grid``)
   - ``ring_allgather``
   - ``tp_gemm_rs_tf32_bk32`` (small & 1024x1024x512 big config)
   - ``hopper_tma_twoshot_allreduce_f32`` (``fence.proxy.async.global`` + ``FENCE.VIEW.ASYNC.G``)
   - ``hopper_wgmma_gemm_reducescatter_bf16`` (``async_fence_shared`` + ``async_fence`` + exit bracket)
2. 12+ fail-closed negative controls and CFG regression tests covering:
   - dropped/downgraded ``.sys`` ops, dropped async fences, SASS drops, inverted order,
     missing exit brackets, unexpected ``MEMBAR.ALL.GPU``, smuggled ``.gpu`` atomics
   - C3.1: CFG-inverted order despite linear textual order
   - C3.2: lexically scoped ``{ KMGPU_WAIT: ... }`` label isolation
   - C3.3: ``SETTLE_GRID`` detection across ``KGRID_WAIT`` in real cooperative PTX CFG
   - C3.4: reconvergent diamond CFG ``B0 -> B2 -> B1`` without false-negative pruning
   - C3.5: conditional ``bar.sync 0`` bypass before ``st.release.sys``
   - Per-``.entry`` kernel isolation (no cross-kernel sync merging)
   - Minor #2: unscoped ``fence.proxy.async;`` + ``cp.async.bulk`` wait/fence checks
"""
from __future__ import annotations

from pathlib import Path
import re
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.multigpu_build import (  # noqa: E402
    build_multigpu_emission,
    compile_certified_multigpu_kernel,
    invoke_multigpu_core,
    verify_multigpu_receipt,
)
from runtime.backend.multigpu_hopper_build import (  # noqa: E402
    build_hopper_multigpu_emission,
    verify_hopper_multigpu_receipt,
)
from runtime.backend.verify_emitted_sync import (  # noqa: E402
    SyncTranslationValidationError,
    _build_ptx_sync_cfg,
    _ptx_cfg_matches_sequence,
    assert_emitted_sync_valid,
    build_sass_cfg,
    extract_ptx_entries,
    extract_sass_functions,
    flatten_sync_manifest,
    verify_emitted_sync,
)

MULTIGPU_CORE = ROOT / "outputs" / "public" / "multigpu_core"


def _compile_kernel(
    dest: Path,
    args: list[str],
    *,
    profile: str,
    require_tma_proxy_fence: bool = False,
    require_wgmma: bool = False,
) -> dict[str, Any]:
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core executable not found: {MULTIGPU_CORE}")

    res = invoke_multigpu_core(MULTIGPU_CORE, args)
    raw_mlir = res.get("mlir") or res.get("emission") or res.get("emitted_mlir")
    assert isinstance(raw_mlir, str) and raw_mlir
    emitted = raw_mlir.encode("utf-8")

    binding = dict(res["binding"])
    provenance = {
        "status": res["status"],
        "protocol_verified": res["protocol_verified"],
        "compiler_executable_sha256": res["compiler_executable_sha256"],
        "compiler_executable_path": res["compiler_executable_path"],
    }

    if profile == "h100@v0":
        receipt = build_hopper_multigpu_emission(
            emitted,
            dest,
            binding=binding,
            compiler_provenance=provenance,
            profile="h100@v0",
            require_sys_scope=True,
            require_tma_proxy_fence=require_tma_proxy_fence,
            require_wgmma=require_wgmma,
            require_zero_membar_gpu=not binding.get("cooperative", False),
            max_stack_bytes=0,
        )
    else:
        receipt = build_multigpu_emission(
            emitted,
            dest,
            binding=binding,
            compiler_provenance=provenance,
            profile="a100@v0",
        )

    ptx_text = Path(receipt["files"]["ptx"]["path"]).read_text(encoding="ascii")
    sass_text = Path(receipt["files"]["sass"]["path"]).read_text(encoding="utf-8")
    return {
        "receipt": receipt,
        "ptx": ptx_text,
        "sass": sass_text,
        "resources": receipt["resources"],
        "sync_manifest": res["sync_manifest"],
        "entry_point": res["entry_point"],
    }


@pytest.fixture(scope="module")
def compiled_kernels(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, Any]]:
    """Compile real multi-GPU kernels once per test module."""
    base = tmp_path_factory.mktemp("verify_emitted_sync_kernels")
    return {
        "twoshot_allreduce": _compile_kernel(
            base / "twoshot_allreduce",
            ["compile", "twoshot_allreduce", "2", "1024", "1", "128"],
            profile="a100@v0",
        ),
        "twoshot_allreduce_coop": _compile_kernel(
            base / "twoshot_allreduce_coop",
            ["compile", "twoshot_allreduce", "2", "1024", "2", "128"],
            profile="a100@v0",
        ),
        "ring_allgather": _compile_kernel(
            base / "ring_allgather",
            ["compile", "ring_allgather", "2", "1024", "1", "128"],
            profile="a100@v0",
        ),
        "tp_gemm_rs_tf32_bk32": _compile_kernel(
            base / "tp_gemm_rs_tf32_bk32",
            ["compile", "tp_gemm_rs_tf32_bk32", "2", "128", "128", "128", "64", "64", "2"],
            profile="a100@v0",
        ),
        "tp_gemm_rs_tf32_bk32_1024": _compile_kernel(
            base / "tp_gemm_rs_tf32_bk32_1024",
            ["compile", "tp_gemm_rs_tf32_bk32", "2", "1024", "1024", "512", "64", "64", "16"],
            profile="a100@v0",
        ),
        "hopper_tma_twoshot_allreduce_f32": _compile_kernel(
            base / "hopper_tma_twoshot_allreduce_f32",
            ["compile", "hopper_tma_twoshot_allreduce_f32", "2", "1024", "1", "128"],
            profile="h100@v0",
            require_tma_proxy_fence=True,
            require_wgmma=False,
        ),
        "hopper_wgmma_gemm_reducescatter_bf16": _compile_kernel(
            base / "hopper_wgmma_gemm_reducescatter_bf16",
            ["compile", "hopper_wgmma_gemm_reducescatter_bf16", "2", "128", "128", "64", "2"],
            profile="h100@v0",
            require_tma_proxy_fence=True,
            require_wgmma=True,
        ),
    }


# ---------------------------------------------------------------------------
# Canonical manifests for the real compiled kernels
# ---------------------------------------------------------------------------

TWOSHOT_ALLREDUCE_MANIFEST: list[dict[str, Any]] = [
    {"kind": "gpu_settle_cta"},
    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
    {"kind": "branch", "then": [{"kind": "sys_acquire"}], "else": []},
    {"kind": "gpu_settle_cta"},
    {"kind": "gpu_settle_cta"},
    {"kind": "branch", "then": [{"kind": "exit_release"}], "else": []},
    {"kind": "branch", "then": [{"kind": "exit_acquire"}], "else": []},
    {"kind": "gpu_settle_cta"},
]

TWOSHOT_ALLREDUCE_COOP_MANIFEST: list[dict[str, Any]] = [
    {"kind": "gpu_settle_grid"},
    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
    {"kind": "branch", "then": [{"kind": "sys_acquire"}], "else": []},
    {"kind": "gpu_settle_cta"},
    {"kind": "gpu_settle_grid"},
    {"kind": "branch", "then": [{"kind": "exit_release"}], "else": []},
    {"kind": "branch", "then": [{"kind": "exit_acquire"}], "else": []},
    {"kind": "gpu_settle_cta"},
]

RING_ALLGATHER_MANIFEST: list[dict[str, Any]] = [
    {"kind": "gpu_settle_cta"},
    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
    {"kind": "branch", "then": [{"kind": "sys_acquire"}], "else": []},
    {"kind": "gpu_settle_cta"},
]

TP_GEMM_RS_TF32_BK32_MANIFEST: list[dict[str, Any]] = [
    {
        "kind": "loop",
        "entries": [
            {
                "kind": "branch",
                "then": [
                    {"kind": "branch", "then": [{"kind": "sys_acquire"}], "else": []},
                    {"kind": "gpu_settle_cta"},
                    {"kind": "gpu_settle_cta"},
                    {"kind": "branch", "then": [{"kind": "exit_release"}], "else": []},
                ],
                "else": [
                    {"kind": "gpu_settle_cta"},
                    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
                ],
            }
        ],
    },
    {
        "kind": "loop",
        "entries": [
            {"kind": "branch", "then": [{"kind": "exit_acquire"}], "else": []},
            {"kind": "gpu_settle_cta"},
        ],
    },
]

HOPPER_TMA_TWOSHOT_MANIFEST: list[dict[str, Any]] = [
    {"kind": "async_fence"},
    {"kind": "gpu_settle_cta"},
    {"kind": "sys_release"},
    {"kind": "sys_acquire"},
    {"kind": "gpu_settle_cta"},
    {"kind": "async_fence"},
    {"kind": "gpu_settle_cta"},
    {"kind": "exit_release"},
    {"kind": "exit_acquire"},
    {"kind": "gpu_settle_cta"},
]

HOPPER_WGMMA_GEMM_RS_MANIFEST: list[dict[str, Any]] = [
    {
        "kind": "loop",
        "entries": [
            {
                "kind": "loop",
                "entries": [
                    {"kind": "async_fence_shared"},
                    {"kind": "gpu_settle_cta"},
                ],
            },
            {
                "kind": "branch",
                "then": [
                    {"kind": "async_fence"},
                    {"kind": "gpu_settle_cta"},
                    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
                ],
                "else": [],
            },
            {
                "kind": "branch",
                "then": [
                    {"kind": "async_fence"},
                    {"kind": "gpu_settle_cta"},
                    {"kind": "branch", "then": [{"kind": "sys_release"}], "else": []},
                ],
                "else": [],
            },
            {
                "kind": "branch",
                "then": [
                    {
                        "kind": "branch",
                        "then": [{"kind": "sys_acquire"}, {"kind": "sys_acquire"}],
                        "else": [],
                    },
                    {"kind": "gpu_settle_cta"},
                    {"kind": "gpu_settle_cta"},
                    {"kind": "branch", "then": [{"kind": "exit_release"}], "else": []},
                ],
                "else": [],
            },
        ],
    },
    {
        "kind": "loop",
        "entries": [
            {"kind": "branch", "then": [{"kind": "exit_acquire"}], "else": []},
            {"kind": "gpu_settle_cta"},
        ],
    },
]


# ---------------------------------------------------------------------------
# 1. Positive controls against REAL compiled PTX/SASS (canonical + real manifests)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("kernel_name", "manifest"),
    [
        ("twoshot_allreduce", TWOSHOT_ALLREDUCE_MANIFEST),
        ("twoshot_allreduce_coop", TWOSHOT_ALLREDUCE_COOP_MANIFEST),
        ("ring_allgather", RING_ALLGATHER_MANIFEST),
        ("tp_gemm_rs_tf32_bk32", TP_GEMM_RS_TF32_BK32_MANIFEST),
        ("tp_gemm_rs_tf32_bk32_1024", TP_GEMM_RS_TF32_BK32_MANIFEST),
        ("hopper_tma_twoshot_allreduce_f32", HOPPER_TMA_TWOSHOT_MANIFEST),
        ("hopper_wgmma_gemm_reducescatter_bf16", HOPPER_WGMMA_GEMM_RS_MANIFEST),
    ],
)
def test_positive_real_compiled_kernels(
    compiled_kernels: dict[str, dict[str, Any]],
    kernel_name: str,
    manifest: list[dict[str, Any]],
) -> None:
    artifact = compiled_kernels[kernel_name]

    # 1a. Validate against canonical reference manifest
    report = assert_emitted_sync_valid(
        manifest,
        artifact["ptx"],
        entry_point=artifact["entry_point"],
        sass_text=artifact["sass"],
        resources=artifact["resources"],
        max_stack_bytes=0,
    )
    assert report.ok is True
    assert report.violations == []
    assert report.sass_counts is not None
    assert report.sync_validation_scope == "PTX+SASS"
    assert report.sass_cfg_blocks > 0
    assert report.to_dict()["sync_validation_scope"] == "PTX+SASS"
    assert report.to_dict()["sass_cfg_blocks"] == report.sass_cfg_blocks
    assert report.ptx_counts["sys_release"] >= report.manifest_counts["total_sys_releases"]
    assert report.ptx_counts["sys_acquire"] >= report.manifest_counts["total_sys_acquires"]
    assert report.sass_counts["SYS_SCOPE_TOTAL"] >= report.manifest_counts["total_sys_ops"]
    if report.manifest_counts["gpu_settle_grid"] == 0:
        assert report.sass_counts["MEMBAR.ALL.GPU"] == 0
    if report.manifest_counts["async_fence"] > 0:
        assert report.ptx_counts["async_fence"] >= report.manifest_counts["async_fence"]
        assert report.sass_counts["FENCE.VIEW.ASYNC.G"] >= 1
    if report.manifest_counts["async_fence_shared"] > 0:
        assert report.ptx_counts["async_fence_shared"] >= report.manifest_counts["async_fence_shared"]
        assert report.sass_counts["FENCE.VIEW.ASYNC.S"] >= 1
    assert report.to_dict()["ok"] is True

    # 1b. ALSO validate against the ACTUAL Rocq-exported sync_manifest returned by multigpu_core
    real_manifest = artifact["sync_manifest"]
    assert isinstance(real_manifest, list) and len(real_manifest) > 0
    real_report = assert_emitted_sync_valid(
        real_manifest,
        artifact["ptx"],
        entry_point=artifact["entry_point"],
        sass_text=artifact["sass"],
        resources=artifact["resources"],
        max_stack_bytes=0,
    )
    assert real_report.ok is True
    assert real_report.violations == []
    assert real_report.sass_counts is not None
    assert real_report.ptx_counts["sys_release"] >= real_report.manifest_counts["total_sys_releases"]
    assert real_report.ptx_counts["sys_acquire"] >= real_report.manifest_counts["total_sys_acquires"]
    assert real_report.sass_counts["SYS_SCOPE_TOTAL"] >= real_report.manifest_counts["total_sys_ops"]


def test_positive_fence_relaxed_and_atom_sys_release_patterns() -> None:
    """PTX fence.acq_rel.sys + st.relaxed.sys and atom.sys.release / red.release.sys
    are recognized as valid .sys release operations."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry synth_kernel() {
        // comments with st.release.gpu.global.u32 must be ignored
        bar.sync 0;
        fence.acq_rel.sys;
        st.relaxed.sys.global.u32 [%rd1], %r1;
        atom.add.release.sys.global.u32 %r2, [%rd2], 1;
        red.release.sys.global.add.u32 [%rd3], 1;
        KWAIT: ld.acquire.sys.global.u32 %r3, [%rd4];
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_release"},
        {"kind": "exit_release"},
        {"kind": "sys_acquire"},
    ]
    report = assert_emitted_sync_valid(manifest, ptx)
    assert report.ptx_counts["sys_release"] == 3
    assert report.ptx_counts["sys_acquire"] == 1
    assert report.ptx_counts["gpu_sync_ops"] == 0


# ---------------------------------------------------------------------------
# 2. Eight original fail-closed negative controls
# ---------------------------------------------------------------------------


def test_neg1_dropped_sys_release_in_ptx(compiled_kernels: dict[str, dict[str, Any]]) -> None:
    """Negative control 1: dropping a .sys release in PTX is rejected."""
    art = compiled_kernels["twoshot_allreduce"]
    tampered_ptx, n = re.subn(
        r"st\.release\.sys\.global\.u32\s+[^;]+;",
        "// dropped sys release",
        art["ptx"],
        count=1,
    )
    assert n == 1
    report = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        tampered_ptx,
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert report.ok is False
    assert any("PTX .sys releases" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(TWOSHOT_ALLREDUCE_MANIFEST, tampered_ptx, sass_text=art["sass"])


def test_neg2_downgraded_sys_to_gpu_release_in_ptx(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Negative control 2: downgrading .sys -> .gpu release when no gpu_settle_grid is rejected."""
    art = compiled_kernels["ring_allgather"]
    tampered_ptx, n = re.subn(
        r"st\.release\.sys\.global\.u32",
        "st.release.gpu.global.u32",
        art["ptx"],
        count=1,
    )
    assert n == 1
    report = verify_emitted_sync(
        RING_ALLGATHER_MANIFEST,
        tampered_ptx,
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert report.ok is False
    assert any("PTX .sys releases" in v for v in report.violations)
    assert any("rogue .gpu-scoped sync" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(RING_ALLGATHER_MANIFEST, tampered_ptx, sass_text=art["sass"])


def test_neg3_dropped_fence_proxy_async_global_in_hopper_ptx(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Negative control 3: dropping fence.proxy.async.global in Hopper PTX is rejected."""
    art = compiled_kernels["hopper_tma_twoshot_allreduce_f32"]
    tampered_ptx, n = re.subn(
        r"fence\.proxy\.async\.global;",
        "// dropped async proxy fence",
        art["ptx"],
        count=1,
    )
    assert n == 1
    report = verify_emitted_sync(
        HOPPER_TMA_TWOSHOT_MANIFEST,
        tampered_ptx,
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert report.ok is False
    assert any("fence.proxy.async.global" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(HOPPER_TMA_TWOSHOT_MANIFEST, tampered_ptx, sass_text=art["sass"])


def test_neg4_ptx_has_async_fence_but_sass_dropped_fence_view_async_g(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Negative control 4: PTX preserves fence.proxy.async.global but SASS dropped
    FENCE.VIEW.ASYNC.G -> caught by SASS check."""
    art = compiled_kernels["hopper_tma_twoshot_allreduce_f32"]
    tampered_sass, n = re.subn(r"FENCE\.VIEW\.ASYNC\.G", "NOP", art["sass"])
    assert n >= 1
    # PTX alone still passes, proving it is specifically the SASS check catching this!
    ptx_only = verify_emitted_sync(HOPPER_TMA_TWOSHOT_MANIFEST, art["ptx"])
    assert ptx_only.ok is True

    report = verify_emitted_sync(
        HOPPER_TMA_TWOSHOT_MANIFEST,
        art["ptx"],
        sass_text=tampered_sass,
        resources=art["resources"],
    )
    assert report.ok is False
    assert any("SASS FENCE.VIEW.ASYNC.G" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(
            HOPPER_TMA_TWOSHOT_MANIFEST,
            art["ptx"],
            sass_text=tampered_sass,
        )


def test_neg5_inverted_sync_order_in_ptx(compiled_kernels: dict[str, dict[str, Any]]) -> None:
    """Negative control 5: inverted order (SYS_RELEASE before SETTLE_CTA and
    SYS_RELEASE before ASYNC_FENCE) is rejected even when static counts match."""
    # 5a: Invert bar.sync 0 and st.release.sys in ring_allgather
    art_ag = compiled_kernels["ring_allgather"]
    inverted_ag_ptx, n1 = re.subn(
        r"(bar\.sync\s+0;)(.*?)(st\.release\.sys\.global\.u32\s+[^;]+;)",
        r"\3\2\1",
        art_ag["ptx"],
        count=1,
        flags=re.DOTALL,
    )
    assert n1 == 1
    report_ag = verify_emitted_sync(RING_ALLGATHER_MANIFEST, inverted_ag_ptx)
    assert report_ag.ok is False
    assert report_ag.ptx_counts["sys_release"] == report_ag.manifest_counts["total_sys_releases"]
    assert report_ag.ptx_counts["gpu_settle_cta"] == report_ag.manifest_counts["gpu_settle_cta"]
    assert any("manifest sync order" in v for v in report_ag.violations)

    # 5b: Invert fence.proxy.async.global and st.release.sys in Hopper TMA kernel
    art_h = compiled_kernels["hopper_tma_twoshot_allreduce_f32"]
    inverted_h_ptx, n2 = re.subn(
        r"(fence\.proxy\.async\.global;)(.*?)(st\.release\.sys\.global\.u32\s+[^;]+;)",
        r"\3\2\1",
        art_h["ptx"],
        count=1,
        flags=re.DOTALL,
    )
    assert n2 == 1
    report_h = verify_emitted_sync(HOPPER_TMA_TWOSHOT_MANIFEST, inverted_h_ptx)
    assert report_h.ok is False
    assert report_h.ptx_counts["async_fence"] == report_h.manifest_counts["async_fence"]
    assert report_h.ptx_counts["sys_release"] == report_h.manifest_counts["total_sys_releases"]
    assert any("manifest sync order" in v for v in report_h.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(HOPPER_TMA_TWOSHOT_MANIFEST, inverted_h_ptx)


def test_neg6_missing_exit_bracket(compiled_kernels: dict[str, dict[str, Any]]) -> None:
    """Negative control 6: missing exit bracket (ptx_sys_releases <
    manifest_sys_releases + manifest_exit_releases) is rejected."""
    art = compiled_kernels["hopper_wgmma_gemm_reducescatter_bf16"]
    matches = list(re.finditer(r"st\.release\.sys\.global\.u32\s+[^;]+;", art["ptx"]))
    assert len(matches) >= 3
    last = matches[-1]
    tampered_ptx = art["ptx"][: last.start()] + "// dropped exit release" + art["ptx"][last.end() :]
    report = verify_emitted_sync(
        HOPPER_WGMMA_GEMM_RS_MANIFEST,
        tampered_ptx,
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert report.ok is False
    assert report.ptx_counts["sys_release"] < report.manifest_counts["total_sys_releases"]
    assert any("sys_release + exit_release" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(HOPPER_WGMMA_GEMM_RS_MANIFEST, tampered_ptx)


def test_neg7_unexpected_membar_all_gpu_in_sass_for_settle_cta_manifest(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Negative control 7: unexpected MEMBAR.ALL.GPU > 0 in SASS when manifest is
    SettleCta-only is rejected."""
    art = compiled_kernels["twoshot_allreduce"]
    injected_sass = art["sass"] + "\n        /*0ff0*/                   MEMBAR.ALL.GPU ;\n"
    report = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        sass_text=injected_sass,
        resources=art["resources"],
    )
    assert report.ok is False
    assert report.sass_counts is not None
    assert report.sass_counts["MEMBAR.ALL.GPU"] == 1
    assert any("SASS MEMBAR.ALL.GPU" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(
            TWOSHOT_ALLREDUCE_MANIFEST,
            art["ptx"],
            sass_text=injected_sass,
        )


def test_neg8_rogue_gpu_atomic_smuggled_into_raw_local(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Negative control 8: a rogue .gpu atomic smuggled into MsRawLocal when the
    manifest has no gpu_settle_grid is rejected even though all .sys counts match."""
    art = compiled_kernels["twoshot_allreduce"]
    smuggled_ptx, n = re.subn(
        r"(bar\.sync\s+0;)",
        r"\1\n\tatom.add.release.gpu.global.u32 %r999, [%rd1], 1;",
        art["ptx"],
        count=1,
    )
    assert n == 1
    report = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        smuggled_ptx,
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert report.ok is False
    assert report.ptx_counts["sys_release"] >= report.manifest_counts["total_sys_releases"]
    assert report.ptx_counts["gpu_sync_ops"] == 1
    assert any("rogue .gpu-scoped sync" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(TWOSHOT_ALLREDUCE_MANIFEST, smuggled_ptx)


# ---------------------------------------------------------------------------
# 3. C3 & Minor #2 CFG / Scoping / Isolation regression tests
# ---------------------------------------------------------------------------


def test_neg9_cfg_inverted_despite_textual_order() -> None:
    """C3.1: PTX whose linear textual order is [SETTLE_CTA, SYS_RELEASE, SYS_ACQUIRE]
    but whose actual CFG executes SYS_RELEASE -> SYS_ACQUIRE -> SETTLE_CTA MUST be rejected."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry cfg_inverted() {
        bra L_WRONG;
    L_SETTLE:
        bar.sync 0;
        ret;
    L_WRONG:
        st.release.sys.global.u32 [%rd1], %r1;
        ld.acquire.sys.global.u32 %r2, [%rd2];
        bra L_SETTLE;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    # Linear textual tokens look valid, proving CFG verification caught the attack.
    assert report.ptx_sync_sequence == ["SETTLE_CTA", "SYS_RELEASE", "SYS_ACQUIRE"]
    assert any("PTX CFG" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_neg10_scoped_kmgpu_wait_labels_do_not_collide() -> None:
    """C3.2: Two sequential ``{ KMGPU_WAIT: ... @%kp bra KMGPU_WAIT; }`` inline-asm
    blocks stay lexically scoped to their own ``{}`` blocks with zero label collision."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry two_kmgpu_waits() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        { .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ld.acquire.sys.global.u32 %ksig, [%rd2]; setp.lt.u32 %kp, %ksig, %r1; @%kp bra KMGPU_WAIT; }
        bar.sync 0;
        st.release.sys.global.u32 [%rd3], %r2;
        { .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ld.acquire.sys.global.u32 %ksig, [%rd4]; setp.lt.u32 %kp, %ksig, %r2; @%kp bra KMGPU_WAIT; }
        bar.sync 0;
        ret;
    }
    """
    block_tokens, block_edges = _build_ptx_sync_cfg(ptx)
    acq_blocks = [i for i, toks in enumerate(block_tokens) if "SYS_ACQUIRE" in toks]
    assert len(acq_blocks) == 2
    first_acq, second_acq = acq_blocks

    # First KMGPU_WAIT MUST loop back to itself (NOT jump directly to second_acq,
    # which would bypass the intermediate bar.sync 0 + st.release.sys!).
    assert first_acq in block_edges[first_acq]
    assert second_acq not in block_edges[first_acq]
    # Second KMGPU_WAIT loops back to itself, not to first_acq.
    assert second_acq in block_edges[second_acq]
    assert first_acq not in block_edges[second_acq]

    # Validate end-to-end as well (including post-acquire settle check).
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "gpu_settle_cta"},
        {"kind": "exit_release"},
        {"kind": "exit_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    report = assert_emitted_sync_valid(manifest, ptx)
    assert report.ok is True


def test_pos_cfg_settle_grid_across_kgrid_wait(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """C3.3: Real cooperative ``twoshot_allreduce_coop`` PTX CFG produces
    ``SETTLE_GRID`` across ``KGRID_WAIT:`` (and standalone ``atom.add.release.gpu``
    falling through into ``KGRID_WAIT: ld.acquire.gpu`` also produces ``SETTLE_GRID``)."""
    art = compiled_kernels["twoshot_allreduce_coop"]
    block_tokens, _block_edges = _build_ptx_sync_cfg(
        art["ptx"],
        entry_point=art["entry_point"],
    )
    grid_tokens = [tok for toks in block_tokens for tok in toks if tok == "SETTLE_GRID"]
    assert len(grid_tokens) == 2

    # Real manifest and canonical manifest both validate via CFG.
    rep_real = assert_emitted_sync_valid(
        art["sync_manifest"],
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=art["sass"],
        resources=art["resources"],
    )
    assert rep_real.ok is True
    assert rep_real.ptx_counts["gpu_settle_grid"] == 2

    # Standalone non-macro grid barrier across KGRID_WAIT label also emits SETTLE_GRID.
    standalone_ptx = """
    .version 8.0
    .target sm_80
    .visible .entry standalone_grid_wait() {
        {
            .reg .pred %kgq;
            .reg .u32 %kgo, %kgc;
            atom.add.release.gpu.global.u32 %kgo, [%rd1], 1;
        KGRID_WAIT:
            ld.acquire.gpu.global.u32 %kgc, [%rd1];
            setp.eq.u32 %kgq, %kgc, 0;
            @%kgq bra KGRID_WAIT;
        }
        st.release.sys.global.u32 [%rd2], %r1;
        ret;
    }
    """
    st_blocks, _st_edges = _build_ptx_sync_cfg(standalone_ptx)
    assert any("SETTLE_GRID" in toks for toks in st_blocks)
    rep_st = assert_emitted_sync_valid(
        [{"kind": "gpu_settle_grid"}, {"kind": "sys_release"}],
        standalone_ptx,
    )
    assert rep_st.ok is True


def test_pos_cfg_diamond_no_false_negative_pruning() -> None:
    """C3.4: Reconvergent diamond CFG ``B0 -> [B2, B1]``, ``B2 -> [B1]``, ``B1 -> [B2]``
    must NOT suffer false-negative pruning on ``["SETTLE_CTA", "SYS_RELEASE"]``."""
    # Exact B0 -> B2 -> B1 diamond where B0 visits B2 (SYS_RELEASE) before B1 (SETTLE_CTA)
    # on its first DFS branch, then succeeds via B0 -> B1 -> B2.
    diamond_ptx = """
    .version 8.0
    .target sm_80
    .visible .entry diamond_cfg() {
        @%p0 bra L_B2;
    L_B1:
        bar.sync 0;
        bra L_B2;
    L_B2:
        st.release.sys.global.u32 [%rd1], %r1;
        @%p1 bra L_B1;
        ret;
    }
    """
    assert _ptx_cfg_matches_sequence(diamond_ptx, ["SETTLE_CTA", "SYS_RELEASE"]) is True
    # When manifest explicitly models conditional settle, verify_emitted_sync returns ok=True.
    cond_manifest = [
        {"kind": "branch", "then": [{"kind": "gpu_settle_cta"}], "else": []},
        {"kind": "sys_release"},
    ]
    report_cond = verify_emitted_sync(cond_manifest, diamond_ptx)
    assert report_cond.ok is True

    # Also test a settled diamond with unconditional SETTLE_CTA followed by
    # B0 -> [B2(SYS_ACQUIRE), B1(SYS_RELEASE)], B2 -> [B1], B1 -> [B2].
    settled_diamond_ptx = """
    .version 8.0
    .target sm_80
    .visible .entry diamond_settled_cfg() {
        bar.sync 0;
        @%p0 bra L_B2;
    L_B1:
        st.release.sys.global.u32 [%rd1], %r1;
        bra L_B2;
    L_B2:
        ld.acquire.sys.global.u32 %r2, [%rd2];
        @%p1 bra L_B1;
        ret;
    }
    """
    assert _ptx_cfg_matches_sequence(
        settled_diamond_ptx,
        ["SETTLE_CTA", "SYS_RELEASE", "SYS_ACQUIRE"],
    ) is True
    uncond_manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
    ]
    report_uncond = assert_emitted_sync_valid(uncond_manifest, settled_diamond_ptx)
    assert report_uncond.ok is True


def test_neg11_conditional_settle_bypass_before_sys_release() -> None:
    """C3.5: Conditional branch skipping ``bar.sync 0`` before ``st.release.sys``
    MUST be rejected when the manifest requires an unconditional ``gpu_settle_cta``."""
    bypass_ptx = """
    .version 8.0
    .target sm_80
    .visible .entry conditional_settle_bypass() {
        @%p0 bra L_SKIP_BAR;
        bar.sync 0;
    L_SKIP_BAR:
        st.release.sys.global.u32 [%rd1], %r1;
        ld.acquire.sys.global.u32 %r2, [%rd2];
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    report = verify_emitted_sync(manifest, bypass_ptx)
    assert report.ok is False
    assert any("conditional bar.sync 0 bypass" in v or "SYS_RELEASE before required SETTLE_CTA" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, bypass_ptx)


def test_neg12_multi_entry_ptx_isolation() -> None:
    """Per-``.entry`` isolation: sync ops are never merged across multiple ``.entry``
    kernels or helper ``.func`` definitions in one PTX file."""
    multi_ptx = """
    .version 8.0
    .target sm_80
    .func helper_sync() {
        st.release.sys.global.u32 [%rd9], %r9;
        ret;
    }
    .visible .entry kernel_a() {
        bar.sync 0;
        ret;
    }
    .visible .entry kernel_b() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ld.acquire.sys.global.u32 %r2, [%rd2];
        bar.sync 0;
        ret;
    }
    """
    entries = extract_ptx_entries(multi_ptx)
    assert [name for name, _ in entries] == ["kernel_a", "kernel_b"]

    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    # Ambiguous multi-.entry without entry_point fails closed.
    rep_ambig = verify_emitted_sync(manifest, multi_ptx)
    assert rep_ambig.ok is False
    assert any("multiple .entry" in v for v in rep_ambig.violations)

    # Selecting kernel_a MUST fail (must not borrow sync ops from helper_sync or kernel_b).
    rep_a = verify_emitted_sync(manifest, multi_ptx, entry_point="kernel_a")
    assert rep_a.ok is False
    assert rep_a.ptx_counts["sys_release"] == 0
    assert rep_a.ptx_counts["sys_acquire"] == 0

    # Selecting kernel_b succeeds cleanly.
    rep_b = assert_emitted_sync_valid(manifest, multi_ptx, entry_point="kernel_b")
    assert rep_b.ok is True
    assert rep_b.ptx_counts["sys_release"] == 1


def test_minor2_unscoped_fence_proxy_async_and_cp_async_bulk_checks() -> None:
    """Minor #2: unscoped ``fence.proxy.async;`` is accepted alongside
    ``fence.proxy.async.global;``, and dropped ``cp.async.bulk.wait_group`` or
    unfenced ``cp.async.bulk`` reaching ``st.release.sys`` is rejected."""
    manifest = [
        {"kind": "async_fence"},
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    # Positive: unscoped fence.proxy.async; after cp.async.bulk commit+wait
    ok_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry unscoped_async_fence() {
        cp.async.bulk.commit_group;
        cp.async.bulk.wait_group 0;
        fence.proxy.async;
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    rep_ok = assert_emitted_sync_valid(manifest, ok_ptx)
    assert rep_ok.ptx_counts["async_fence"] == 1
    assert rep_ok.ptx_counts["cp_async_bulk_commit"] == 1
    assert rep_ok.ptx_counts["cp_async_bulk_wait"] == 1

    # Negative: dropped cp.async.bulk.wait_group 0
    dropped_wait_ptx = ok_ptx.replace("cp.async.bulk.wait_group 0;", "// dropped wait")
    rep_dw = verify_emitted_sync(manifest, dropped_wait_ptx)
    assert rep_dw.ok is False
    assert any("cp.async.bulk.wait_group" in v for v in rep_dw.violations)

    # Negative: cp.async.bulk emitted AFTER fence.proxy.async before st.release.sys
    unfenced_bulk_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry unfenced_bulk() {
        fence.proxy.async;
        cp.async.bulk.commit_group;
        cp.async.bulk.wait_group 0;
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    rep_ub = verify_emitted_sync(manifest, unfenced_bulk_ptx)
    assert rep_ub.ok is False
    assert any("cp.async.bulk" in v for v in rep_ub.violations)


# ---------------------------------------------------------------------------
# 4. Additional hygiene & boundary checks
# ---------------------------------------------------------------------------


def test_extra_stack_budget_and_manifest_schema_guards(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    art = compiled_kernels["ring_allgather"]
    # Stack budget exceeded
    report = verify_emitted_sync(
        RING_ALLGATHER_MANIFEST,
        art["ptx"],
        sass_text=art["sass"],
        resources={"reg_count": 32, "stack_bytes": 16},
        max_stack_bytes=0,
    )
    assert report.ok is False
    assert any("stack_bytes" in v for v in report.violations)

    # Unsupported manifest kind fails closed
    with pytest.raises(ValueError, match="unsupported sync manifest kind"):
        flatten_sync_manifest([{"kind": "unknown_sync_op"}])


# ---------------------------------------------------------------------------
# 5. P_M4 (IBGDA ProxyRdma ordering & receiver L1-coherency) tests
# ---------------------------------------------------------------------------

IBGDA_RING_MANIFEST: list[dict[str, Any]] = [
    {"kind": "gpu_settle_cta"},
    {"kind": "ibgda_put_nbi"},
    {"kind": "gpu_settle_cta"},
    {
        "kind": "branch",
        "then": [
            {"kind": "ibgda_quiet"},
            {"kind": "ibgda_signal"},
            {"kind": "ibgda_sys_acquire"},
        ],
        "else": [],
    },
    {"kind": "gpu_settle_cta"},
]

VALID_IBGDA_PTX = """
.version 8.0
.target sm_90a
.address_size 64

.extern .func kcert_ibgda_putmem_nbi_block (
    .param .b64 p0, .param .b64 p1, .param .b64 p2, .param .b32 p3
);
.extern .func kcert_ibgda_quiet ();
.extern .func kcert_ibgda_signal_op (
    .param .b64 p0, .param .b64 p1, .param .b32 p2, .param .b32 p3
);

.visible .entry ibgda_allreduce_kernel() {
    .reg .pred %p<4>;
    .reg .b32 %r<4>;
    .reg .b64 %rd<6>;

    bar.sync 0;
    {
        .param .b64 param0;
        .param .b64 param1;
        .param .b64 param2;
        .param .b32 param3;
        call.uni
        kcert_ibgda_putmem_nbi_block,
        (
        param0,
        param1,
        param2,
        param3
        );
    }
    bar.sync 0;
    @!%p0 bra L_AFTER_SYNC;
    {
        call.uni kcert_ibgda_quiet, ();
    }
    {
        .param .b64 sp0;
        .param .b64 sp1;
        .param .b32 sp2;
        .param .b32 sp3;
        call.uni kcert_ibgda_signal_op, (sp0, sp1, sp2, sp3);
    }
    {
        .reg .pred %kp;
        .reg .u64 %ksig;
    KIBGDA_WAIT:
        ld.acquire.sys.global.u64 %ksig, [%rd1];
        setp.lt.u64 %kp, %ksig, %rd2;
        @%kp bra KIBGDA_WAIT;
    }
L_AFTER_SYNC:
    bar.sync 0;
    ret;
}
"""

VALID_IBGDA_SASS = """
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/                   CALL.ABS.NOINC `kcert_ibgda_putmem_nbi_block` ;
        /*0030*/                   CALL.ABS.NOINC `kcert_ibgda_quiet` ;
        /*0040*/                   CALL.ABS.NOINC `kcert_ibgda_signal_op` ;
        /*0050*/                   LDG.E.64.STRONG.SYS R2, [R4.64] ;
        /*0060*/                   CCTL.IVALL ;
        /*0070*/              @!P0 BRA 0x50 ;
        /*0080*/                   BAR.SYNC 0x0 ;
        /*0090*/                   EXIT ;
"""


def test_p_m4_ibgda_positive_valid_ptx_and_sass() -> None:
    """Positive P_M4 control: putmem_nbi_block -> quiet -> signal_op + ld.acquire.sys.global.u64
    passes both PTX CFG verification and SASS LDG.E.STRONG.SYS validation."""
    report = assert_emitted_sync_valid(
        IBGDA_RING_MANIFEST,
        VALID_IBGDA_PTX,
        entry_point="ibgda_allreduce_kernel",
        sass_text=VALID_IBGDA_SASS,
    )
    assert report.ok is True
    assert report.violations == []
    assert report.ptx_counts["ibgda_put_nbi"] == 1
    assert report.ptx_counts["ibgda_quiet"] == 1
    assert report.ptx_counts["ibgda_signal"] == 1
    assert report.ptx_counts["ibgda_sys_acquire"] == 1
    assert report.sass_counts is not None
    assert report.sass_counts["LDG.E.STRONG.SYS"] == 1
    assert report.sass_counts["SYS_SCOPE_TOTAL"] >= 1

    # Direct NVSHMEM symbol names (nvshmemx_putmem_nbi_block / nvshmem_quiet / nvshmemx_signal_op)
    # are also recognized.
    nvshmem_ptx = (
        VALID_IBGDA_PTX.replace("kcert_ibgda_putmem_nbi_block", "nvshmemx_putmem_nbi_block")
        .replace("kcert_ibgda_quiet", "nvshmem_quiet")
        .replace("kcert_ibgda_signal_op", "nvshmemx_signal_op")
    )
    rep_nv = assert_emitted_sync_valid(IBGDA_RING_MANIFEST, nvshmem_ptx)
    assert rep_nv.ok is True
    assert rep_nv.ptx_counts["ibgda_put_nbi"] == 1
    assert rep_nv.ptx_counts["ibgda_quiet"] == 1
    assert rep_nv.ptx_counts["ibgda_signal"] == 1


def test_p_m4_neg1_missing_ibgda_quiet_rejected() -> None:
    """P_M4 Negative 1: omitting kcert_ibgda_quiet between putmem_nbi_block and signal_op
    is rejected by both count accounting and universal ProxyRdma CFG dataflow."""
    bad_ptx = VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", "// dropped quiet")
    report = verify_emitted_sync(IBGDA_RING_MANIFEST, bad_ptx)
    assert report.ok is False
    assert any("P_M4 violation" in v and "IBGDA_SIGNAL reachable" in v for v in report.violations)
    assert any("IBGDA_QUIET" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(IBGDA_RING_MANIFEST, bad_ptx)

    # Even if a weakened manifest omits ibgda_quiet, universal P_M4 CFG dataflow STILL rejects!
    weak_manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_put_nbi"},
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_signal"},
        {"kind": "ibgda_sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    weak_report = verify_emitted_sync(weak_manifest, bad_ptx)
    assert weak_report.ok is False
    assert any("P_M4 violation" in v for v in weak_report.violations)


@pytest.mark.parametrize(
    "replacement_insn",
    [
        "fence.sc.sys;",
        "membar.sys;",
        "bar.sync 0;",
        "fence.proxy.async.global;",
    ],
)
def test_p_m4_neg2_generic_or_async_fence_does_not_clear_rdma_dirty(
    replacement_insn: str,
) -> None:
    """P_M4 Negative 2: replacing kcert_ibgda_quiet with fence.sc.sys / membar.sys /
    bar.sync 0 / fence.proxy.async.global is rejected (ProxyRdma != ProxyGeneric/ProxyTmaAsync)."""
    bad_ptx = VALID_IBGDA_PTX.replace("call.uni kcert_ibgda_quiet, ();", replacement_insn)
    weak_manifest = [
        {"kind": "ibgda_put_nbi"},
        {"kind": "ibgda_signal"},
        {"kind": "ibgda_sys_acquire"},
    ]
    report = verify_emitted_sync(weak_manifest, bad_ptx)
    assert report.ok is False
    assert any("P_M4 violation: IBGDA_SIGNAL reachable after IBGDA_PUT_NBI" in v for v in report.violations)


def test_p_m4_neg3_conditional_branch_bypassing_ibgda_quiet_rejected() -> None:
    """P_M4 Negative 3: conditional branch bypassing kcert_ibgda_quiet before signal_op
    is rejected by universal CFG dataflow even though static IBGDA_QUIET count == 1."""
    bypass_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry ibgda_bypass_quiet() {
        .reg .pred %p0;
        bar.sync 0;
        call.uni kcert_ibgda_putmem_nbi_block, (p0, p1, p2, p3);
        bar.sync 0;
        @%p0 bra L_SKIP_QUIET;
        call.uni kcert_ibgda_quiet, ();
    L_SKIP_QUIET:
        call.uni kcert_ibgda_signal_op, (sp0, sp1, sp2, sp3);
        ld.acquire.sys.global.u64 %rd1, [%rd2];
        bar.sync 0;
        ret;
    }
    """
    report = verify_emitted_sync(IBGDA_RING_MANIFEST, bypass_ptx)
    assert report.ok is False
    assert report.ptx_counts["ibgda_put_nbi"] == 1
    assert report.ptx_counts["ibgda_quiet"] == 1
    assert report.ptx_counts["ibgda_signal"] == 1
    assert any("P_M4 violation: IBGDA_SIGNAL reachable after IBGDA_PUT_NBI" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(IBGDA_RING_MANIFEST, bypass_ptx)


def test_p_m4_neg4_volatile_load_instead_of_ld_acquire_sys_rejected() -> None:
    """P_M4 Negative 4: replacing ld.acquire.sys.global.u64 with ld.volatile.global.u64
    (NVSHMEM 2.11.0 missing L1-coherency bug) is rejected in PTX AND in SASS."""
    bad_ptx = VALID_IBGDA_PTX.replace(
        "ld.acquire.sys.global.u64 %ksig, [%rd1];",
        "ld.volatile.global.u64 %ksig, [%rd1];",
    )
    report = verify_emitted_sync(IBGDA_RING_MANIFEST, bad_ptx)
    assert report.ok is False
    assert report.ptx_counts["ibgda_sys_acquire"] == 0
    assert any("L1-coherency" in v or "ld.acquire.sys" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(IBGDA_RING_MANIFEST, bad_ptx)

    # Also verify SASS-level check catches LDG.E.64.STRONG.SYS downgraded to LDG.E.64
    bad_sass = VALID_IBGDA_SASS.replace("LDG.E.64.STRONG.SYS", "LDG.E.64")
    sass_report = verify_emitted_sync(
        IBGDA_RING_MANIFEST,
        VALID_IBGDA_PTX,
        sass_text=bad_sass,
    )
    assert sass_report.ok is False
    assert any("LDG.E.STRONG.SYS" in v for v in sass_report.violations)


def test_p_m4_ibgda_sass_enforces_ldg_strong_sys_and_sys_scope_total() -> None:
    """SASS verification for ibgda_sys_acquire accepts valid LDG.E.STRONG.SYS and
    rejects missing LDG.E.STRONG.SYS (even when an unrelated MEMBAR.ALL.SYS is present)
    as well as insufficient SYS_SCOPE_TOTAL for multi-acquire manifests."""
    ok_report = assert_emitted_sync_valid(
        IBGDA_RING_MANIFEST,
        VALID_IBGDA_PTX,
        entry_point="ibgda_allreduce_kernel",
        sass_text=VALID_IBGDA_SASS,
    )
    assert ok_report.ok is True
    assert ok_report.sass_counts is not None
    assert ok_report.sass_counts["LDG.E.STRONG.SYS"] == 1
    assert ok_report.sass_counts["SYS_SCOPE_TOTAL"] >= 1

    # Missing LDG.E.STRONG.SYS must fail closed even if an unrelated MEMBAR.ALL.SYS
    # satisfies SYS_SCOPE_TOTAL >= 1.
    masked_sass = VALID_IBGDA_SASS.replace(
        "LDG.E.64.STRONG.SYS R2, [R4.64] ;",
        "MEMBAR.ALL.SYS ;\n        /*0055*/                   LDG.E.64 R2, [R4.64] ;",
    )
    rep_missing_ldg = verify_emitted_sync(
        IBGDA_RING_MANIFEST,
        VALID_IBGDA_PTX,
        entry_point="ibgda_allreduce_kernel",
        sass_text=masked_sass,
    )
    assert rep_missing_ldg.ok is False
    assert rep_missing_ldg.sass_counts is not None
    assert rep_missing_ldg.sass_counts["LDG.E.STRONG.SYS"] == 0
    assert rep_missing_ldg.sass_counts["SYS_SCOPE_TOTAL"] == 1
    assert any("LDG.E.STRONG.SYS" in v for v in rep_missing_ldg.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(
            IBGDA_RING_MANIFEST,
            VALID_IBGDA_PTX,
            entry_point="ibgda_allreduce_kernel",
            sass_text=masked_sass,
        )

    # Multi-acquire manifest (2 ibgda_sys_acquire) with only 1 LDG.E.STRONG.SYS fails SYS_SCOPE_TOTAL.
    two_acq_manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_put_nbi"},
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_quiet"},
        {"kind": "ibgda_signal"},
        {"kind": "ibgda_sys_acquire"},
        {"kind": "ibgda_sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    two_acq_ptx = VALID_IBGDA_PTX.replace(
        "ld.acquire.sys.global.u64 %ksig, [%rd1];",
        "ld.acquire.sys.global.u64 %ksig, [%rd1];\n        ld.acquire.sys.global.u64 %ksig, [%rd1];",
    )
    rep_low_sys = verify_emitted_sync(
        two_acq_manifest,
        two_acq_ptx,
        entry_point="ibgda_allreduce_kernel",
        sass_text=VALID_IBGDA_SASS,
    )
    assert rep_low_sys.ok is False
    assert any("SYS_SCOPE_TOTAL" in v for v in rep_low_sys.violations)


def test_monotone_cfg_unwaited_cp_async_bulk_before_async_fence_rejected() -> None:
    """Generic monotone CFG dataflow engine catches a conditional bypass of
    cp.async.bulk.wait_group before fence.proxy.async.global even when static
    wait_group count == commit_group count == 1."""
    manifest = [
        {"kind": "async_fence"},
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    bypass_wait_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry bypass_bulk_wait() {
        .reg .pred %p0;
        cp.async.bulk.commit_group;
        @%p0 bra L_SKIP_WAIT;
        cp.async.bulk.wait_group 0;
    L_SKIP_WAIT:
        fence.proxy.async.global;
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    report = verify_emitted_sync(manifest, bypass_wait_ptx)
    assert report.ok is False
    assert report.ptx_counts["cp_async_bulk_commit"] == 1
    assert report.ptx_counts["cp_async_bulk_wait"] == 1
    assert any("cp.async.bulk.wait_group" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, bypass_wait_ptx)


# ---------------------------------------------------------------------------
# 6. TCB Hole #1 closure: fail-closed TV mandatory inside unified build pipeline
# ---------------------------------------------------------------------------


def test_build_multigpu_emission_enforces_fail_closed_tv_and_records_summary(
    tmp_path: Path,
) -> None:
    """build_multigpu_emission / compile_certified_multigpu_kernel / build_hopper_multigpu_emission
    enforce fail-closed assert_emitted_sync_valid before signing build.json."""
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core executable not found: {MULTIGPU_CORE}")

    # 1. compile_certified_multigpu_kernel automatically extracts sync_manifest and verifies PTX+SASS
    auto_receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "ring_allgather", "2", "1024", "1", "128"],
        tmp_path / "auto_tv_ring",
        profile="a100@v0",
        disassemble=True,
        require_sync_manifest=True,
    )
    assert auto_receipt["sync_validation"] is not None
    assert auto_receipt["sync_validation"]["ok"] is True
    assert auto_receipt["sync_validation"]["violations"] == []
    assert auto_receipt["sync_validation"]["sass_counts"] is not None
    verify_multigpu_receipt(Path(auto_receipt["receipt_path"]))

    # 2. Tampered/bad sync_manifest passed to build_multigpu_emission MUST fail closed with
    # SyncTranslationValidationError and MUST NOT write a signed build.json.
    core_out = auto_receipt["core_output"]
    emitted = core_out["mlir"].encode("utf-8")
    binding = dict(core_out["binding"])
    prov = {
        "status": core_out["status"],
        "protocol_verified": core_out["protocol_verified"],
        "compiler_executable_sha256": core_out["compiler_executable_sha256"],
    }
    tampered_manifest = [
        {"kind": "async_fence"},
        {"kind": "gpu_settle_grid"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "exit_release"},
        {"kind": "exit_acquire"},
    ]
    bad_dir = tmp_path / "tampered_manifest_build"
    with pytest.raises(SyncTranslationValidationError):
        build_multigpu_emission(
            emitted,
            bad_dir,
            binding=binding,
            compiler_provenance=prov,
            profile="a100@v0",
            disassemble=True,
            sync_manifest=tampered_manifest,
        )
    assert not (bad_dir / "build.json").exists()

    # 3. Hopper facade also delegates sync_manifest fail-closed to unified build pipeline
    hopper_core = invoke_multigpu_core(
        MULTIGPU_CORE, ["compile", "hopper_tma_twoshot_allreduce_f32", "2", "1024", "1", "128"]
    )
    hopper_emitted = hopper_core["mlir"].encode("utf-8")
    hopper_prov = {
        "status": hopper_core["status"],
        "protocol_verified": hopper_core["protocol_verified"],
        "compiler_executable_sha256": hopper_core["compiler_executable_sha256"],
    }
    hopper_ok = build_hopper_multigpu_emission(
        hopper_emitted,
        tmp_path / "hopper_tv_ok",
        binding=dict(hopper_core["binding"]),
        compiler_provenance=hopper_prov,
        profile="h100@v0",
        require_sys_scope=True,
        require_tma_proxy_fence=True,
        require_zero_membar_gpu=True,
        sync_manifest=hopper_core["sync_manifest"],
    )
    assert hopper_ok["sync_validation"] is not None
    assert hopper_ok["sync_validation"]["ok"] is True
    verify_hopper_multigpu_receipt(Path(hopper_ok["receipt_path"]))

    hopper_bad_dir = tmp_path / "hopper_tv_bad"
    with pytest.raises(SyncTranslationValidationError):
        build_hopper_multigpu_emission(
            hopper_emitted,
            hopper_bad_dir,
            binding=dict(hopper_core["binding"]),
            compiler_provenance=hopper_prov,
            profile="h100@v0",
            require_sys_scope=True,
            require_tma_proxy_fence=True,
            sync_manifest=hopper_core["sync_manifest"] + [{"kind": "ibgda_put_nbi"}],
        )
    assert not (hopper_bad_dir / "build.json").exists()


def test_multigpu_graphs_get_or_build_wires_fail_closed_tv(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """TCB Hole #1 regression: KCertMultiGpuOpCache.get_or_build must invoke
    compile_certified_multigpu_kernel with disassemble=True and require_sync_manifest=True."""
    import runtime.launch.multigpu_graphs as mg_graphs

    captured_kwargs: dict[str, Any] = {}

    class _FakeWs:
        closed = False
        payload_ptrs = [0x1000, 0x2000]

        def close(self) -> None:
            self.closed = True

    class _FakeCtx:
        def load_cubin(self, *args: Any, **kwargs: Any) -> object:
            return type("_Loaded", (), {"unloaded": False})()

        def allocate_workspace(self, **kwargs: Any) -> _FakeWs:
            return _FakeWs()

        def close(self) -> None:
            pass

    class _FakeEvent:
        def record(self, stream: Any) -> None:
            pass

    class _FakeCuda:
        def current_device(self) -> int:
            return 0

        def set_device(self, d: int) -> None:
            pass

        def current_stream(self, d: int) -> str:
            return f"s{d}"

        def Event(self) -> _FakeEvent:
            return _FakeEvent()

    class _FakeTorch:
        float32 = "f32"
        int64 = "i64"
        cuda = _FakeCuda()

    def _fake_compile(*args: Any, **kwargs: Any) -> dict[str, Any]:
        captured_kwargs.update(kwargs)
        return {
            "cubin_path": str(tmp_path / "fake.cubin"),
            "binding": {"entry_point": "fake_op", "cooperative": False, "dynamic_smem_bytes": 0},
            "files": {"cubin": {"sha256": "0" * 64}},
            "sync_validation": {"ok": True, "violations": []},
        }

    cache = mg_graphs.KCertMultiGpuOpCache()
    monkeypatch.setattr(cache, "get_context", lambda device_ids: _FakeCtx())
    monkeypatch.setattr(mg_graphs, "_require_torch", lambda: _FakeTorch())
    monkeypatch.setattr(mg_graphs, "_resolve_multigpu_core_path", lambda: tmp_path / "multigpu_core")
    monkeypatch.setattr(mg_graphs, "compile_certified_multigpu_kernel", _fake_compile)

    try:
        cache.get_or_build(
            ("ring_allgather", (0, 1), 1024, 1, 128),
            (0, 1),
            ["compile", "ring_allgather", "2", "1024", "1", "128"],
            buf_bytes=4096,
            num_signal_channels=1,
            max_ep_per_launch=1,
            num_banks=1,
        )
        assert captured_kwargs.get("disassemble") is True
        assert captured_kwargs.get("require_sync_manifest") is True
    finally:
        cache.clear()


# ---------------------------------------------------------------------------
# 7. P0-5 & P2-5 security hardening regression tests
# ---------------------------------------------------------------------------


def test_p0_5_predicated_bar_sync_before_sys_release_rejected() -> None:
    """P0-5.1: predicated ``@%p0 bar.sync 0;`` MUST NOT clear settle taint or satisfy SETTLE_CTA."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry pred_bar_sync() {
        .reg .pred %p0;
        @%p0 bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert any("PTX CFG safety violation" in v or "bar.sync 0" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_p0_5_predicated_ld_acquire_gpu_does_not_satisfy_settle_grid() -> None:
    """P0-5.1b: predicated ``@%p0 ld.acquire.gpu`` MUST NOT satisfy SETTLE_GRID."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry pred_grid_settle() {
        .reg .pred %p0;
        atom.add.release.gpu.global.u32 %r1, [%rd1], 1;
        @%p0 ld.acquire.gpu.global.u32 %r2, [%rd1];
        st.release.sys.global.u32 [%rd2], %r3;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_grid"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_p0_5_predicated_fence_proxy_async_global_rejected() -> None:
    """P0-5.2: predicated ``@%p0 fence.proxy.async.global;`` MUST NOT clear async-fence taint."""
    ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry pred_async_fence() {
        .reg .pred %p0;
        @%p0 fence.proxy.async.global;
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    manifest = [
        {"kind": "async_fence"},
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert any("ASYNC_FENCE" in v or "fence.proxy.async.global" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


@pytest.mark.parametrize(
    "pred_fence",
    [
        "@%p0 fence.acq_rel.sys;",
        "@%p0 fence.sc.sys;",
        "@%p0 membar.sys;",
    ],
)
def test_p0_5_predicated_sys_fence_with_relaxed_store_rejected(pred_fence: str) -> None:
    """P0-5.3: predicated ``@%p0 fence.acq_rel.sys/fence.sc.sys/membar.sys`` MUST NOT
    elevate a subsequent ``st.relaxed.sys`` to ``SYS_RELEASE``."""
    ptx = f"""
    .version 8.0
    .target sm_80
    .visible .entry pred_sys_fence() {{
        .reg .pred %p0;
        bar.sync 0;
        {pred_fence}
        st.relaxed.sys.global.u32 [%rd1], %r1;
        ret;
    }}
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert report.ptx_counts["sys_release"] == 0
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_p0_5_unquieted_ibgda_put_nbi_reaching_kernel_exit_rejected() -> None:
    """P0-5.4: unquieted ``IBGDA_PUT_NBI`` branching to ``ret`` / ``exit`` or falling off
    the end of the kernel without ``IBGDA_QUIET`` MUST be rejected fail-closed."""
    # 4a. Conditional branch from IBGDA_PUT_NBI straight to ret (bypassing quiet)
    branch_to_ret_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry ibgda_unquieted_branch_ret() {
        .reg .pred %p0;
        bar.sync 0;
        call.uni kcert_ibgda_putmem_nbi_block, (p0, p1, p2, p3);
        bar.sync 0;
        @%p0 bra L_EARLY_RET;
        call.uni kcert_ibgda_quiet, ();
        call.uni kcert_ibgda_signal_op, (sp0, sp1, sp2, sp3);
        ld.acquire.sys.global.u64 %rd1, [%rd2];
        bar.sync 0;
    L_EARLY_RET:
        ret;
    }
    """
    report = verify_emitted_sync(IBGDA_RING_MANIFEST, branch_to_ret_ptx)
    assert report.ok is False
    assert any("KERNEL_EXIT" in v and "IBGDA_PUT_NBI" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(IBGDA_RING_MANIFEST, branch_to_ret_ptx)

    # 4b. Unquieted put with explicit `exit;` and no quiet anywhere (even with minimal manifest)
    exit_only_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry ibgda_unquieted_exit() {
        bar.sync 0;
        call.uni kcert_ibgda_putmem_nbi_block, (p0, p1, p2, p3);
        bar.sync 0;
        exit;
    }
    """
    rep_exit = verify_emitted_sync([{"kind": "gpu_settle_cta"}, {"kind": "ibgda_put_nbi"}], exit_only_ptx)
    assert rep_exit.ok is False
    assert any("KERNEL_EXIT" in v for v in rep_exit.violations)

    # 4c. Unquieted put falling off the end of the last block without explicit ret/exit
    fallthrough_ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry ibgda_unquieted_fallthrough() {
        call.uni kcert_ibgda_putmem_nbi_block, (p0, p1, p2, p3);
    }
    """
    rep_ft = verify_emitted_sync([{"kind": "ibgda_put_nbi"}], fallthrough_ptx)
    assert rep_ft.ok is False
    assert any("KERNEL_EXIT" in v for v in rep_ft.violations)


@pytest.mark.parametrize(
    "bad_wait_insn",
    [
        "cp.async.bulk.wait_group 1;",
        "cp.async.bulk.wait_group 2;",
        "cp.async.bulk.wait_group.read 0;",
    ],
)
def test_p0_5_partial_or_read_only_cp_async_bulk_wait_group_rejected(
    bad_wait_insn: str,
) -> None:
    """P0-5.5: ``cp.async.bulk.wait_group 1;`` and ``cp.async.bulk.wait_group.read 0;``
    MUST NOT clear bulk-transfer taint or count as a full bulk drain."""
    ptx = f"""
    .version 8.0
    .target sm_90a
    .visible .entry partial_bulk_wait() {{
        cp.async.bulk.commit_group;
        {bad_wait_insn}
        fence.proxy.async.global;
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }}
    """
    manifest = [
        {"kind": "async_fence"},
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert report.ptx_counts["cp_async_bulk_wait"] == 0
    assert any("cp.async.bulk.wait_group" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_p0_5_cp_async_bulk_checked_even_when_manifest_has_zero_async_fence() -> None:
    """P0-5.6: ``cp.async.bulk.*`` reaching ``st.release.sys`` without full wait+fence
    MUST be rejected even when ``manifest_counts['async_fence'] == 0``."""
    ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry bulk_without_manifest_async_fence() {
        cp.async.bulk.tensor.2d.global.shared::cta.bulk_group [%rd0, {%r0, %r1}], [%rd1];
        cp.async.bulk.commit_group;
        cp.async.bulk.wait_group 0;
        bar.sync 0;
        st.release.sys.global.u32 [%rd2], %r2;
        ret;
    }
    """
    # Manifest intentionally omits async_fence (manifest_counts["async_fence"] == 0).
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert report.manifest_counts["async_fence"] == 0
    assert any("cp.async.bulk" in v and "fence.proxy.async" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(manifest, ptx)


def test_p2_5_monotone_cfg_invariant_unvisited_blocks_do_not_trigger() -> None:
    """P2-5: ``_check_monotone_cfg_invariant`` seeds only block 0 and tracks unvisited
    blocks with an explicit sentinel so unreachable blocks (or blocks whose initial
    bottom state would violate a future lattice) never trigger spurious violations."""
    from runtime.backend.verify_emitted_sync import _check_monotone_cfg_invariant

    # Block 0 reaches block 1 cleanly (state becomes "SAFE"); block 2 is unreachable.
    # Lattice: bottom="UNSAFE", entry="SAFE", violation when state=="UNSAFE" on "CHECK".
    block_events = [
        [],         # B0 (entry, state="SAFE")
        ["CHECK"],  # B1 (reachable from B0 -> receives "SAFE", NO violation!)
        ["CHECK"],  # B2 (unreachable -> stays _UNVISITED, must NOT trigger on bottom="UNSAFE"!)
    ]
    block_edges = [[1], [], []]
    assert (
        _check_monotone_cfg_invariant(
            block_events,
            block_edges,
            bottom="UNSAFE",
            entry_state="SAFE",
            join=lambda a, b: "UNSAFE" if (a == "UNSAFE" or b == "UNSAFE") else "SAFE",
            transfer=lambda s, _ev: s,
            is_violation=lambda s, ev: s == "UNSAFE" and ev == "CHECK",
        )
        is False
    )


def test_p0_5_cta_leader_quiet_reconverge_rejects_unquieted_put_in_w_and_escaping_sibling() -> None:
    """Sign-off regression (bad_kernel2): sibling arm exits without visiting w AND w has
    an unquieted IBGDA_PUT_NBI before its bar.sync 0 -> MUST BE REJECTED."""
    ptx = """
    .version 8.0
    .target sm_90
    .address_size 64
    .visible .entry bad_kernel2() {
        .reg .pred %p<2>;
        bar.sync 0;
        @%p1 bra L_exit;
        call.uni kcert_ibgda_quiet, ();
        bra L_w;
    L_exit:
        ret;
    L_w:
        call.uni kcert_ibgda_putmem_nbi_block, ();
        bar.sync 0;
    L_ret:
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_put_nbi"},
        {"kind": "branch", "then": [{"kind": "ibgda_quiet"}], "else": []},
        {"kind": "gpu_settle_cta"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert any("P_M4" in v and "IBGDA_QUIET" in v for v in report.violations)


def test_p0_5_cta_leader_quiet_reconverge_rejects_unsettled_put_after_fork_settle() -> None:
    """Sign-off regression (bad_kernel3): fork block u issues IBGDA_PUT_NBI AFTER its
    bar.sync 0 before branching to tid==0 quiet -> MUST BE REJECTED."""
    ptx = """
    .version 8.0
    .target sm_90
    .address_size 64
    .visible .entry bad_kernel3() {
        .reg .pred %p<2>;
        bar.sync 0;
        call.uni kcert_ibgda_putmem_nbi_block, ();
        @%p1 bra L_w;
        call.uni kcert_ibgda_quiet, ();
    L_w:
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "ibgda_put_nbi"},
        {"kind": "branch", "then": [{"kind": "ibgda_quiet"}], "else": []},
        {"kind": "gpu_settle_cta"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert any("P_M4" in v and "IBGDA_QUIET" in v for v in report.violations)


def test_p0_5_cta_leader_quiet_reconverge_rejects_post_reconverge_put_with_second_settle() -> None:
    """Sign-off regression: reconvergence block w has [SETTLE_CTA, IBGDA_PUT_NBI, SETTLE_CTA]
    -> only the FIRST SETTLE_CTA clears pre-fork dirty state, NOT the second SETTLE_CTA."""
    ptx = """
    .version 8.0
    .target sm_90
    .address_size 64
    .visible .entry bad_multi_settle_w() {
        .reg .pred %p<2>;
        call.uni kcert_ibgda_putmem_nbi_block, ();
        bar.sync 0;
        @%p1 bra L_w;
        call.uni kcert_ibgda_quiet, ();
    L_w:
        bar.sync 0;
        call.uni kcert_ibgda_putmem_nbi_block, ();
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "ibgda_put_nbi"},
        {"kind": "gpu_settle_cta"},
        {"kind": "branch", "then": [{"kind": "ibgda_quiet"}], "else": []},
        {"kind": "gpu_settle_cta"},
    ]
    report = verify_emitted_sync(manifest, ptx)
    assert report.ok is False
    assert any("P_M4" in v and "IBGDA_QUIET" in v for v in report.violations)


# ---------------------------------------------------------------------------
# 8. Phase 9: SASS-CFG Binary Sync Translation Verification (Positive + Adversarial)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("label", "cli_args", "profile"),
    [
        ("twoshot_allreduce", ["compile", "twoshot_allreduce", "2", "1024", "1", "128"], "a100@v0"),
        ("tp_gemm_rs_tf32_bk32", ["compile", "tp_gemm_rs_tf32_bk32", "2", "128", "128", "128", "64", "64", "2"], "a100@v0"),
        ("tp_allgather_gemm_tf32", ["compile", "tp_allgather_gemm_tf32", "2", "128", "128", "128", "64", "64", "32", "2"], "a100@v0"),
        ("tp_gemm_allreduce_rmsnorm_tf32", ["compile", "tp_gemm_allreduce_rmsnorm_tf32", "2", "128", "128", "128", "2"], "a100@v0"),
        ("allgather_bytes", ["compile", "allgather_bytes", "2", "1024", "1", "128"], "a100@v0"),
        ("alltoall_varlen_bytes", ["compile", "alltoall_varlen_bytes", "2", "1024", "1", "128"], "a100@v0"),
        ("allreduce_typed", ["compile", "allreduce_typed", "2", "1024", "1", "128", "f32", "sum", "1"], "a100@v0"),
        ("fused_region_allgather_rope", ["compile", "fused_region_allgather", "2", "1024", "1", "128", "f32", "rope"], "a100@v0"),
        ("fused_region_allgather_adam", ["compile", "fused_region_allgather", "2", "1024", "1", "128", "f32", "adam"], "a100@v0"),
        ("fused_region_allgather_fp8_dequant", ["compile", "fused_region_allgather", "2", "1024", "1", "128", "f32", "fp8_dequant"], "a100@v0"),
        ("async_p2p_exchange_bytes", ["compile", "async_p2p_exchange_bytes", "2", "1024", "1", "128"], "a100@v0"),
        ("async_allgather_bytes", ["compile", "async_allgather_bytes", "2", "1024", "1", "128"], "a100@v0"),
        ("async_alltoall_bytes", ["compile", "async_alltoall_bytes", "2", "1024", "1", "128"], "a100@v0"),
        ("hopper_wgmma_gemm_reducescatter_bf16", ["compile", "hopper_wgmma_gemm_reducescatter_bf16", "2", "128", "128", "64", "2"], "h100@v0"),
    ],
)
def test_phase9_positive_all_multigpu_core_subcommands_ptx_and_sass_cfg(
    tmp_path: Path,
    label: str,
    cli_args: list[str],
    profile: str,
) -> None:
    """Compile every real multigpu_core subcommand with disassemble=True and verify
    PTX+SASS CFG validation passes on 100% of real ptxas-generated CUBINs (both
    cuobjdump --dump-sass and nvdisasm --print-code when available)."""
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core executable not found: {MULTIGPU_CORE}")

    import subprocess
    from runtime.backend.multigpu_build import _resolve_multigpu_toolchain

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        cli_args,
        tmp_path / label,
        profile=profile,
        disassemble=True,
        require_sync_manifest=True,
    )
    sv = receipt["sync_validation"]
    assert sv is not None
    assert sv["ok"] is True
    assert sv["violations"] == []
    assert sv["sync_validation_scope"] == "PTX+SASS"
    assert sv["sass_cfg_blocks"] > 0

    # Also verify dual-format nvdisasm --print-code parity on the exact same cubin.
    _, _, tools, _, _ = _resolve_multigpu_toolchain(None, profile)
    nvdisasm = tools["cuobjdump"].parent / "nvdisasm"
    if nvdisasm.is_file():
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        ptx_text = Path(receipt["files"]["ptx"]["path"]).read_text(encoding="ascii")
        nv_sass = subprocess.check_output(
            [str(nvdisasm), "--print-code", str(cubin_path)], text=True
        )
        nv_report = assert_emitted_sync_valid(
            receipt["core_output"]["sync_manifest"],
            ptx_text,
            entry_point=receipt["binding"]["entry_point"],
            sass_text=nv_sass,
            resources=receipt["resources"],
            max_stack_bytes=0,
        )
        assert nv_report.ok is True
        assert nv_report.sync_validation_scope == "PTX+SASS"
        assert nv_report.sass_cfg_blocks == sv["sass_cfg_blocks"]


def test_phase9_positive_ibgda_allreduce_real_ptxas_cuobjdump_and_nvdisasm(
    tmp_path: Path,
) -> None:
    """Compile real emit-ibgda-allreduce via ptxas -c on sm_90a and verify PTX+SASS
    CFG validation passes under both cuobjdump --dump-sass and nvdisasm --print-code."""
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core executable not found: {MULTIGPU_CORE}")

    import subprocess
    from runtime.backend.multigpu_build import _resolve_multigpu_toolchain
    from runtime.launch.multigpu_ibgda import compile_ibgda_kernel_to_ptx

    ptx_text, manifest, entry_point = compile_ibgda_kernel_to_ptx(
        MULTIGPU_CORE,
        ["emit-ibgda-allreduce", "--world-size", "2", "--elems", "1024", "--dtype", "f32", "--op", "sum"],
        chip="sm_90a",
    )
    _, _, h_tools, _, _ = _resolve_multigpu_toolchain(None, "h100@v0")
    ptx_path = tmp_path / "ibgda_ar.ptx"
    obj_path = tmp_path / "ibgda_ar.o"
    ptx_path.write_text(ptx_text, encoding="utf-8")
    subprocess.run(
        [str(h_tools["ptxas"]), "-arch=sm_90a", "-c", str(ptx_path), "-o", str(obj_path)],
        check=True,
    )

    cu_sass = subprocess.check_output(
        [str(h_tools["cuobjdump"]), "--dump-sass", str(obj_path)], text=True
    )
    cu_report = assert_emitted_sync_valid(
        manifest,
        ptx_text,
        entry_point=entry_point,
        sass_text=cu_sass,
    )
    assert cu_report.ok is True
    assert cu_report.sync_validation_scope == "PTX+SASS"
    assert cu_report.sass_cfg_blocks > 0

    nvdisasm = h_tools["cuobjdump"].parent / "nvdisasm"
    if nvdisasm.is_file():
        nv_sass = subprocess.check_output(
            [str(nvdisasm), "--print-code", str(obj_path)], text=True
        )
        nv_report = assert_emitted_sync_valid(
            manifest,
            ptx_text,
            entry_point=entry_point,
            sass_text=nv_sass,
        )
        assert nv_report.ok is True
        assert nv_report.sync_validation_scope == "PTX+SASS"
        assert nv_report.sass_cfg_blocks == cu_report.sass_cfg_blocks


def test_phase9_scope_field_entry_isolation_and_dead_tail_after_exit() -> None:
    """Verify sync_validation_scope ('PTX-only' vs 'PTX+SASS'), dual-format entry
    isolation (fail-closed on missing entry), and unreachable dead tail pruning past EXIT."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry target_kern() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        { .reg .pred %kp; .reg .u32 %kv;
        KWAIT:
            ld.acquire.sys.global.u32 %kv, [%rd2];
            setp.lt.u32 %kp, %kv, %r1;
            @%kp bra KWAIT;
        }
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]

    # PTX-only scope when sass_text=None
    ptx_only = assert_emitted_sync_valid(manifest, ptx, entry_point="target_kern")
    assert ptx_only.sync_validation_scope == "PTX-only"
    assert ptx_only.sass_cfg_blocks == 0
    assert ptx_only.to_dict()["sync_validation_scope"] == "PTX-only"
    assert ptx_only.to_dict()["sass_cfg_blocks"] == 0

    # Dual-format nvdisasm multi-function SASS with dead BRA self-loop & dead rogue STG after EXIT
    nvdisasm_multi = """
//--------------------- .text.other_kern --------------------------
\t.section\t.text.other_kern,"ax",@progbits
other_kern:
.text.other_kern:
        /*0000*/                   MEMBAR.ALL.GPU ;
        /*0010*/                   EXIT ;
//--------------------- .text.target_kern --------------------------
\t.section\t.text.target_kern,"ax",@progbits
target_kern:
.text.target_kern:
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/              @!P1 MEMBAR.ALL.SYS ;
        /*0030*/              @!P1 STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/               @P2 BRA `(.L_x_2) ;
.L_x_1:
        /*0050*/                   LDG.E.STRONG.SYS R6, [R8.64] ;
        /*0060*/                   CCTL.IVALL ;
        /*0070*/              @!P3 BRA `(.L_x_1) ;
.L_x_2:
        /*0080*/                   BAR.SYNC 0x0 ;
        /*0090*/                   EXIT ;
.L_x_17:
        /*00a0*/                   STG.E.STRONG.SYS [R4.64], R5 ;
        /*00b0*/                   BRA `(.L_x_17) ;
.L_x_18:
    """
    fns = extract_sass_functions(nvdisasm_multi)
    assert [name for name, _ in fns] == ["other_kern", "target_kern"]

    cfg = build_sass_cfg(nvdisasm_multi, entry_point="target_kern")
    # The trailing .L_x_17 block after unpredicated EXIT MUST be unreachable!
    assert any(not r for r in cfg.reachable)

    # Selecting target_kern isolates away other_kern's MEMBAR.ALL.GPU and dead .L_x_17 block.
    rep_ok = assert_emitted_sync_valid(
        manifest,
        ptx,
        entry_point="target_kern",
        sass_text=nvdisasm_multi,
    )
    assert rep_ok.sync_validation_scope == "PTX+SASS"
    assert rep_ok.sass_cfg_blocks == sum(1 for r in cfg.reachable if r)
    assert rep_ok.sass_counts is not None
    assert rep_ok.sass_counts["MEMBAR.ALL.GPU"] == 0

    # Requesting a missing entry_point when headers exist MUST fail closed!
    cuobjdump_wrong = """
    \tcode for sm_80
    \t\tFunction : wrong_name
            /*0000*/ BAR.SYNC 0x0 ;
            /*0010*/ EXIT ;
    """
    rep_missing = verify_emitted_sync(
        manifest,
        ptx,
        entry_point="target_kern",
        sass_text=cuobjdump_wrong,
    )
    assert rep_missing.ok is False
    assert any("SASS does not contain requested function" in v for v in rep_missing.violations)


def test_phase9_adv1_strip_membar_all_sys_before_stg_strong_sys_rejected(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Adversarial SASS-CFG 1: PTX remains valid, but buggy ptxas stripped
    MEMBAR.ALL.SYS before STG.E.STRONG.SYS in SASS -> REJECTED!"""
    art = compiled_kernels["twoshot_allreduce"]
    # PTX alone is valid
    assert verify_emitted_sync(TWOSHOT_ALLREDUCE_MANIFEST, art["ptx"]).ok is True

    tampered_sass, n = re.subn(r"MEMBAR\.ALL\.SYS", "NOP", art["sass"], count=1)
    assert n == 1
    report = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=tampered_sass,
        resources=art["resources"],
    )
    assert report.ok is False
    assert report.sync_validation_scope == "PTX+SASS"
    assert any("MEMBAR.*.SYS" in v or "sys_fence_dirty" in v for v in report.violations)
    with pytest.raises(SyncTranslationValidationError):
        assert_emitted_sync_valid(
            TWOSHOT_ALLREDUCE_MANIFEST,
            art["ptx"],
            entry_point=art["entry_point"],
            sass_text=tampered_sass,
        )


def test_phase9_adv2_predicated_membar_mismatch_before_stg_strong_sys_rejected() -> None:
    """Adversarial SASS-CFG 2: Predicated @P0 MEMBAR.ALL.SYS MUST NOT clear
    sys_fence_dirty for unpredicated STG.E.STRONG.SYS, differently predicated
    @P1 STG.E.STRONG.SYS, or after P0 is clobbered by ISETP!"""
    ptx = """
    .version 8.0
    .target sm_90a
    .visible .entry pred_membar_test() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    manifest = [{"kind": "gpu_settle_cta"}, {"kind": "sys_release"}]

    # 2a. @P0 MEMBAR.ALL.SYS before UNPREDICATED STG.E.STRONG.SYS -> REJECTED!
    sass_unpred_stg = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/               @P0 MEMBAR.ALL.SYS ;
        /*0030*/                   STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   EXIT ;
    """
    r_unpred = verify_emitted_sync(manifest, ptx, sass_text=sass_unpred_stg)
    assert r_unpred.ok is False
    assert any("MEMBAR.*.SYS" in v for v in r_unpred.violations)

    # 2b. @P0 MEMBAR.ALL.SYS before DIFFERENTLY predicated @P1 STG.E.STRONG.SYS -> REJECTED!
    sass_diff_pred = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/               @P0 MEMBAR.ALL.SYS ;
        /*0030*/               @P1 STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   EXIT ;
    """
    r_diff = verify_emitted_sync(manifest, ptx, sass_text=sass_diff_pred)
    assert r_diff.ok is False
    assert any("MEMBAR.*.SYS" in v for v in r_diff.violations)

    # 2c. @P0 MEMBAR.ALL.SYS followed by ISETP clobbering P0 before @P0 STG.E.STRONG.SYS -> REJECTED!
    sass_clobber = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/               @P0 MEMBAR.ALL.SYS ;
        /*0028*/                   ISETP.NE.U32.AND P0, PT, R6, RZ, PT ;
        /*0030*/               @P0 STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   EXIT ;
    """
    r_clobber = verify_emitted_sync(manifest, ptx, sass_text=sass_clobber)
    assert r_clobber.ok is False
    assert any("MEMBAR.*.SYS" in v for v in r_clobber.violations)

    # 2d. Control: EXACT same predicate @!P1 MEMBAR.ALL.SYS -> @!P1 STG.E.STRONG.SYS -> ACCEPTED!
    sass_same_pred = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/              @!P1 MEMBAR.ALL.SYS ;
        /*0030*/              @!P1 STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   EXIT ;
    """
    r_ok = assert_emitted_sync_valid(manifest, ptx, sass_text=sass_same_pred)
    assert r_ok.ok is True


def test_phase9_adv3_strip_or_predicate_bar_sync_before_stg_strong_sys_rejected(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Adversarial SASS-CFG 3: Stripping OR predicating @P0 BAR.SYNC 0x0 between
    STG payload store and leader STG.E.STRONG.SYS in SASS -> REJECTED!"""
    art = compiled_kernels["twoshot_allreduce"]

    # 3a. Strip first BAR.SYNC 0x0 (replaced with NOP)
    stripped_sass, n1 = re.subn(r"BAR\.SYNC\s+0x0", "NOP", art["sass"], count=1)
    assert n1 == 1
    r_strip = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=stripped_sass,
    )
    assert r_strip.ok is False
    assert any("BAR.SYNC" in v or "cta_payload_dirty" in v for v in r_strip.violations)

    # 3b. Predicate first BAR.SYNC 0x0 with @P0 (must NOT clear cta_payload_dirty!)
    pred_sass, n2 = re.subn(
        r"(\s+)(BAR\.SYNC\s+0x0)",
        r"\1@P0 \2",
        art["sass"],
        count=1,
    )
    assert n2 == 1
    r_pred = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=pred_sass,
    )
    assert r_pred.ok is False
    assert any("BAR.SYNC" in v or "cta_payload_dirty" in v for v in r_pred.violations)


def test_phase9_adv4_acquire_spin_loop_weak_ldg_or_missing_cctl_ivall_rejected(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Adversarial SASS-CFG 4: Replacing LDG.E.STRONG.SYS with weak LDG.E OR
    removing CCTL.IVALL (even when earlier release MEMBAR.ALL.SYS exists!) in the
    acquire spin-loop in SASS -> REJECTED!"""
    art = compiled_kernels["twoshot_allreduce"]

    # 4a. Replace LDG.E.STRONG.SYS with weak LDG.E across acquire loops
    weak_ldg_sass, n1 = re.subn(r"LDG\.E\.STRONG\.SYS", "LDG.E", art["sass"])
    assert n1 >= 2
    r_weak = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=weak_ldg_sass,
    )
    assert r_weak.ok is False
    assert any("acquire spin-wait" in v for v in r_weak.violations)

    # 4b. Remove CCTL.IVALL in acquire spin-loop (release MEMBAR.ALL.SYS earlier MUST NOT mask it!)
    no_cctl_sass, n2 = re.subn(r"CCTL\.IVALL", "NOP", art["sass"], count=1)
    assert n2 == 1
    r_nocctl = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=no_cctl_sass,
    )
    assert r_nocctl.ok is False
    assert any("CCTL.IVALL" in v for v in r_nocctl.violations)

    # 4c. Synthetic acquire without backward branch (non-looping LDG.E.STRONG.SYS) -> REJECTED!
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry no_spin_acq() {
        ld.acquire.sys.global.u32 %r1, [%rd1];
        ret;
    }
    """
    no_loop_sass = """
        /*0000*/                   LDG.E.STRONG.SYS R2, [R4.64] ;
        /*0010*/                   CCTL.IVALL ;
        /*0020*/                   EXIT ;
    """
    r_noloop = verify_emitted_sync([{"kind": "sys_acquire"}], ptx, sass_text=no_loop_sass)
    assert r_noloop.ok is False
    assert any("backward-branch" in v for v in r_noloop.violations)


def test_phase9_adv5_rogue_membar_all_gpu_in_settle_cta_sass_rejected(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Adversarial SASS-CFG 5: Injecting rogue MEMBAR.ALL.GPU into a SettleCta-only
    kernel's SASS (both cuobjdump and nvdisasm formats) -> REJECTED!"""
    art = compiled_kernels["ring_allgather"]
    injected = re.sub(
        r"(BAR\.SYNC\s+0x0\s*;)",
        r"\1\n        /*0fa8*/                   MEMBAR.ALL.GPU ;",
        art["sass"],
        count=1,
    )
    report = verify_emitted_sync(
        RING_ALLGATHER_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=injected,
    )
    assert report.ok is False
    assert report.sass_counts is not None
    assert report.sass_counts["MEMBAR.ALL.GPU"] == 1
    assert any("MEMBAR.ALL.GPU" in v for v in report.violations)


def test_phase9_adv6_hopper_multimem_relaxed_not_misclassified_and_real_sm90a_hygiene(
    tmp_path: Path,
) -> None:
    """Adversarial 6 + Positive Hopper sm_90a multimem check:
    - PTX multimem.ld_reduce.relaxed.sys.global.add.f32 without actual ld.acquire.sys
      is REJECTED (NOT miscounted as SYS_ACQUIRE!).
    - PTX multimem.st.relaxed.sys.global.f32 sets dirty_global_write=True so unfenced
      st.relaxed.sys signaling is REJECTED.
    - Real ptxas -arch=sm_90a compiled multimem kernel with proper BAR.SYNC +
      st.release.sys + ld.acquire.sys passes PTX+SASS verification cleanly."""
    # 6a. Negative: multimem.ld_reduce.relaxed.sys WITHOUT ld.acquire.sys -> REJECTED!
    bad_mm_acq_ptx = """
    .version 8.1
    .target sm_90a
    .visible .entry mm_fake_acquire() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        multimem.ld_reduce.relaxed.sys.global.add.f32 %f0, [%rd2];
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "gpu_settle_cta"},
        {"kind": "sys_release"},
        {"kind": "sys_acquire"},
        {"kind": "gpu_settle_cta"},
    ]
    rep_acq = verify_emitted_sync(manifest, bad_mm_acq_ptx)
    assert rep_acq.ok is False
    assert rep_acq.ptx_counts["sys_acquire"] == 0
    assert rep_acq.ptx_counts["multimem_ld_reduce"] == 1
    assert any("PTX .sys acquires" in v for v in rep_acq.violations)

    # 6b. Negative: multimem.st.relaxed.sys followed by unfenced st.relaxed.sys -> REJECTED!
    bad_mm_st_ptx = """
    .version 8.1
    .target sm_90a
    .visible .entry mm_unfenced_st() {
        multimem.st.relaxed.sys.global.f32 [%rd0], %f0;
        bar.sync 0;
        st.relaxed.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    rep_st = verify_emitted_sync(
        [{"kind": "gpu_settle_cta"}, {"kind": "sys_release"}],
        bad_mm_st_ptx,
    )
    assert rep_st.ok is False
    assert rep_st.ptx_counts["sys_release"] == 0
    assert rep_st.ptx_counts["multimem_st"] == 1
    assert any("multimem.st/red" in v for v in rep_st.violations)

    # 6c. Positive: Real Hopper sm_90a ptxas compilation of multimem.ld_reduce + multimem.st
    #     with proper bar.sync 0 + st.release.sys + ld.acquire.sys spin-wait!
    import subprocess
    from runtime.backend.multigpu_build import _resolve_multigpu_toolchain

    _, _, h_tools, _, _ = _resolve_multigpu_toolchain(None, "h100@v0")
    good_mm_ptx = """
.version 8.1
.target sm_90a
.address_size 64
.visible .entry kcert_nvls_multimem_test(
    .param .u64 p_in,
    .param .u64 p_out,
    .param .u64 p_sig_out,
    .param .u64 p_sig_in
) {
    .reg .pred %kp;
    .reg .u64 %rd<4>;
    .reg .f32 %f0;
    .reg .u32 %ksig;
    ld.param.u64 %rd0, [p_in];
    ld.param.u64 %rd1, [p_out];
    ld.param.u64 %rd2, [p_sig_out];
    ld.param.u64 %rd3, [p_sig_in];
    multimem.ld_reduce.relaxed.sys.global.add.f32 %f0, [%rd0];
    multimem.st.relaxed.sys.global.f32 [%rd1], %f0;
    bar.sync 0;
    st.release.sys.global.u32 [%rd2], 1;
    {
    KWAIT:
        ld.acquire.sys.global.u32 %ksig, [%rd3];
        setp.lt.u32 %kp, %ksig, 1;
        @%kp bra KWAIT;
    }
    bar.sync 0;
    ret;
}
"""
    ptx_f = tmp_path / "good_mm.ptx"
    cubin_f = tmp_path / "good_mm.cubin"
    ptx_f.write_text(good_mm_ptx, encoding="utf-8")
    subprocess.run(
        [str(h_tools["ptxas"]), "-arch=sm_90a", str(ptx_f), "-o", str(cubin_f)],
        check=True,
    )
    sass_mm = subprocess.check_output(
        [str(h_tools["cuobjdump"]), "--dump-sass", str(cubin_f)], text=True
    )
    rep_good = assert_emitted_sync_valid(
        manifest,
        good_mm_ptx,
        entry_point="kcert_nvls_multimem_test",
        sass_text=sass_mm,
    )
    assert rep_good.ok is True
    assert rep_good.sync_validation_scope == "PTX+SASS"
    assert rep_good.ptx_counts["multimem_ld_reduce"] == 1
    assert rep_good.ptx_counts["multimem_st"] == 1
    assert rep_good.sass_counts is not None
    assert rep_good.sass_counts["LDGMC"] >= 1
    # LDGMC must NOT be miscounted as LDG.E.STRONG.SYS (only the 1 ld.acquire.sys counts!)
    assert rep_good.sass_counts["LDG.E.STRONG.SYS"] == 1


def test_phase9_adv7_post_acquire_leader_reconvergence_bar_sync_bypass_rejected(
    compiled_kernels: dict[str, dict[str, Any]],
) -> None:
    """Adversarial SASS-CFG 7: Stripping/predicating the post-acquire BAR.SYNC 0x0
    after a leader-only .SYS acquire spin-loop before weak peer payload LDG -> REJECTED!"""
    art = compiled_kernels["twoshot_allreduce"]
    # Replace the SECOND BAR.SYNC 0x0 (the reconvergent barrier right after phase-1 acquire)
    # with a predicated @P0 BAR.SYNC 0x0 so non-leader threads can bypass it before peer LDG.
    matches = list(re.finditer(r"BAR\.SYNC\s+0x0", art["sass"]))
    assert len(matches) >= 2
    second = matches[1]
    tampered = (
        art["sass"][: second.start()]
        + "@P0 "
        + art["sass"][second.start() :]
    )
    report = verify_emitted_sync(
        TWOSHOT_ALLREDUCE_MANIFEST,
        art["ptx"],
        entry_point=art["entry_point"],
        sass_text=tampered,
    )
    assert report.ok is False
    assert any(
        "after leader-only .SYS acquire spin-loop without intervening unpredicated BAR.SYNC" in v
        for v in report.violations
    )


# ---------------------------------------------------------------------------
# Phase 9 Review Hardening: P1-1, P2-1a, P2-1b, P2-1c Adversarial SASS-CFG Tests
# ---------------------------------------------------------------------------


def test_phase9_adv8_indirect_branch_brx_jmp_and_unresolved_bra_rejected() -> None:
    """P1-1: Reachable indirect branches (BRX / BRXU / JMP / JMX) and unresolved
    BRA targets (e.g. BRA 0xdead) MUST fail closed in SASS CFG verification."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry indirect_branch_test() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    manifest = [{"kind": "gpu_settle_cta"}, {"kind": "sys_release"}]

    # 8a. BRX R4 bypassing MEMBAR.ALL.SYS -> REJECTED!
    sass_brx = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/              @P0  BRX R4, 0x40 ;
        /*0030*/                   MEMBAR.ALL.SYS ;
        /*0040*/                   STG.E.STRONG.SYS [R6.64], R7 ;
        /*0050*/                   EXIT ;
    """
    r_brx = verify_emitted_sync(manifest, ptx, sass_text=sass_brx)
    assert r_brx.ok is False
    assert any("unverified indirect branch" in v and "BRX" in v for v in r_brx.violations)

    # 8b. JMP bypassing MEMBAR.ALL.SYS -> REJECTED!
    sass_jmp = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/              @P0  JMP 0x40 ;
        /*0030*/                   MEMBAR.ALL.SYS ;
        /*0040*/                   STG.E.STRONG.SYS [R6.64], R7 ;
        /*0050*/                   EXIT ;
    """
    r_jmp = verify_emitted_sync(manifest, ptx, sass_text=sass_jmp)
    assert r_jmp.ok is False
    assert any("unverified indirect branch" in v and "JMP" in v for v in r_jmp.violations)

    # 8c. Unresolved direct BRA 0xdead -> REJECTED!
    sass_unresolved = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/              @P0  BRA 0xdead ;
        /*0030*/                   MEMBAR.ALL.SYS ;
        /*0040*/                   STG.E.STRONG.SYS [R6.64], R7 ;
        /*0050*/                   EXIT ;
    """
    r_unres = verify_emitted_sync(manifest, ptx, sass_text=sass_unresolved)
    assert r_unres.ok is False
    assert any("unresolved branch target" in v and "0xdead" in v for v in r_unres.violations)


def test_phase9_adv9_two_sync_flattened_second_acquire_rejected() -> None:
    """P2-1a: In a 2-sync kernel, keeping Sync 1's spin-loop intact while deleting
    Sync 2's backward branch (leaving a straight-line LDG.E.STRONG.SYS) -> REJECTED!"""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry two_sync_flatten_test() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        {
        KWAIT1:
            ld.acquire.sys.global.u32 %r2, [%rd2];
            setp.lt.u32 %p1, %r2, %r1;
            @%p1 bra KWAIT1;
        }
        bar.sync 0;
        bar.sync 0;
        st.release.sys.global.u32 [%rd3], %r3;
        {
        KWAIT2:
            ld.acquire.sys.global.u32 %r4, [%rd4];
            setp.lt.u32 %p2, %r4, %r3;
            @%p2 bra KWAIT2;
        }
        bar.sync 0;
        ret;
    }
    """
    manifest = TWOSHOT_ALLREDUCE_MANIFEST

    # Sync 1 has a valid spin-loop (@!P0 BRA 0x0040) + CCTL.IVALL,
    # while Sync 2's backward branch is deleted -> straight-line LDG.E.STRONG.SYS!
    sass_flat_sync2 = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0 ;
        /*0020*/                   MEMBAR.ALL.SYS ;
        /*0030*/                   STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   LDG.E.STRONG.SYS R6, [R8.64] ;
        /*0050*/                   CCTL.IVALL ;
        /*0060*/                   ISETP.GE.U32.AND P0, PT, R6, R5, PT ;
        /*0070*/              @!P0 BRA 0x40 ;
        /*0080*/                   BAR.SYNC 0x0 ;
        /*0090*/                   LDG.E R7, [R10.64] ;
        /*00a0*/                   STG.E [R12.64], R7 ;
        /*00b0*/                   BAR.SYNC 0x0 ;
        /*00c0*/                   MEMBAR.ALL.SYS ;
        /*00d0*/                   STG.E.STRONG.SYS [R4.64], R9 ;
        /*00e0*/                   LDG.E.STRONG.SYS R11, [R8.64] ;
        /*00f0*/                   CCTL.IVALL ;
        /*0100*/                   BAR.SYNC 0x0 ;
        /*0110*/                   EXIT ;
    """
    report = verify_emitted_sync(manifest, ptx, sass_text=sass_flat_sync2)
    assert report.ok is False
    assert any(
        "not inside a verified backward-branch acquire spin-wait loop" in v
        for v in report.violations
    )


def test_phase9_adv10_partial_thread_bar_sync_rejected() -> None:
    """P2-1c: Partial-thread BAR.SYNC (e.g. BAR.SYNC 0x0, 0x20) MUST NOT satisfy
    full-CTA settle before STG.E.STRONG.SYS or post-acquire leader reconvergence."""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry partial_bar_test() {
        bar.sync 0;
        st.release.sys.global.u32 [%rd1], %r1;
        ret;
    }
    """
    manifest = [{"kind": "gpu_settle_cta"}, {"kind": "sys_release"}]

    # 10a. Partial barrier BAR.SYNC 0x0, 0x20 -> REJECTED!
    sass_partial = """
        /*0000*/                   STG.E [R2.64], R3 ;
        /*0010*/                   BAR.SYNC 0x0, 0x20 ;
        /*0020*/                   MEMBAR.ALL.SYS ;
        /*0030*/                   STG.E.STRONG.SYS [R4.64], R5 ;
        /*0040*/                   EXIT ;
    """
    r_partial = verify_emitted_sync(manifest, ptx, sass_text=sass_partial)
    assert r_partial.ok is False
    assert any("cta_payload_dirty" in v or "BAR.SYNC" in v for v in r_partial.violations)

    # 10b. Partial BAR.SYNC.DEFER_BLOCKING 0x0, 0x20 -> REJECTED!
    sass_partial_defer = sass_partial.replace("BAR.SYNC 0x0, 0x20", "BAR.SYNC.DEFER_BLOCKING 0x0, 0x20")
    r_pdefer = verify_emitted_sync(manifest, ptx, sass_text=sass_partial_defer)
    assert r_pdefer.ok is False
    assert any("cta_payload_dirty" in v or "BAR.SYNC" in v for v in r_pdefer.violations)

    # 10c. Control: full-CTA BAR.SYNC.DEFER_BLOCKING 0x0 -> ACCEPTED!
    sass_full_defer = sass_partial.replace("BAR.SYNC 0x0, 0x20", "BAR.SYNC.DEFER_BLOCKING 0x0")
    r_ok = assert_emitted_sync_valid(manifest, ptx, sass_text=sass_full_defer)
    assert r_ok.ok is True


def test_phase9_adv11_ibgda_missing_post_acquire_bar_sync_rejected() -> None:
    """P2-1b: IBGDA kernel with leader-only ibgda_sys_acquire spin-loop followed by
    weak payload LDG WITHOUT intervening unpredicated BAR.SYNC 0x0 -> REJECTED!"""
    ptx = """
    .version 8.0
    .target sm_80
    .visible .entry ibgda_post_acq_bar_test() {
        .reg .pred %p1;
        .reg .u64 %rd<4>;
        @%p1 bra L_SKIP_ACQ;
        {
        KIBGDA_WAIT:
            ld.acquire.sys.global.u64 %rd1, [%rd2];
            setp.lt.u64 %p1, %rd1, %rd3;
            @%p1 bra KIBGDA_WAIT;
        }
    L_SKIP_ACQ:
        bar.sync 0;
        ret;
    }
    """
    manifest = [
        {"kind": "branch", "then": [{"kind": "ibgda_sys_acquire"}], "else": []},
        {"kind": "gpu_settle_cta"},
    ]

    # Missing post-acquire BAR.SYNC before weak payload LDG.E!
    sass_missing_bar = """
        /*0000*/               @P1 BRA 0x50 ;
        /*0010*/                   LDG.E.64.STRONG.SYS R2, [R4.64] ;
        /*0020*/                   CCTL.IVALL ;
        /*0030*/                   ISETP.GE.U32.AND P0, PT, R2, R6, PT ;
        /*0040*/              @!P0 BRA 0x10 ;
        /*0050*/                   LDG.E R8, [R10.64] ;
        /*0060*/                   EXIT ;
    """
    r_bad = verify_emitted_sync(manifest, ptx, sass_text=sass_missing_bar)
    assert r_bad.ok is False
    assert any(
        "after leader-only .SYS acquire spin-loop without intervening unpredicated BAR.SYNC" in v
        for v in r_bad.violations
    )

    # Control: with unpredicated BAR.SYNC 0x0 before LDG.E -> ACCEPTED!
    sass_good = """
        /*0000*/               @P1 BRA 0x50 ;
        /*0010*/                   LDG.E.64.STRONG.SYS R2, [R4.64] ;
        /*0020*/                   CCTL.IVALL ;
        /*0030*/                   ISETP.GE.U32.AND P0, PT, R2, R6, PT ;
        /*0040*/              @!P0 BRA 0x10 ;
        /*0050*/                   BAR.SYNC 0x0 ;
        /*0060*/                   LDG.E R8, [R10.64] ;
        /*0070*/                   EXIT ;
    """
    r_good = assert_emitted_sync_valid(manifest, ptx, sass_text=sass_good)
    assert r_good.ok is True


@pytest.mark.parametrize(
    ("label", "cli_args"),
    [
        ("tp_gemm_rs_bf16_tc_k2", ["compile", "tp_gemm_rs_bf16_tc", "2", "128", "128", "64", "2"]),
        ("tp_gemm_rs_f16_tc_k2", ["compile", "tp_gemm_rs_f16_tc", "2", "128", "128", "64", "2"]),
        ("tp_allgather_gemm_bf16_tc_k2", ["compile", "tp_allgather_gemm_bf16_tc", "2", "128", "128", "64", "2"]),
        ("tp_gemm_reducescatter_tf32_64x128_k2", ["compile", "tp_gemm_reducescatter_tf32", "2", "128", "128", "32", "64", "128", "16", "2"]),
        ("tp_gemm_reducescatter_tf32_64x64_k2", ["compile", "tp_gemm_reducescatter_tf32", "2", "128", "128", "32", "64", "64", "16", "2"]),
    ],
)
@pytest.mark.parametrize("recipe", ["baseline", "opt2"])
def test_k_steps_2_straightline_ptx_and_sass_sync_tv(
    tmp_path: Path,
    label: str,
    cli_args: list[str],
    recipe: str,
) -> None:
    """PR #39 regression: all four migrated GEMM kernels at k_steps = 2
    (K = 64 for tc16 BK = 32; K = 32 for tf32 64x128 & 64x64 num_stages = 3)
    must emit straight-line K-step sync atoms matching LLVM 22.1.8 PTX+SASS
    under both O3 ('baseline') and O2 ('opt2'), and pass cuobjdump + nvdisasm."""
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core executable not found: {MULTIGPU_CORE}")

    import subprocess
    from runtime.backend.multigpu_build import _resolve_multigpu_toolchain

    res = invoke_multigpu_core(MULTIGPU_CORE, cli_args)
    raw_mlir = res.get("mlir") or ""
    assert raw_mlir
    sync_manifest = res["sync_manifest"]
    assert isinstance(sync_manifest, list) and len(sync_manifest) > 0

    # Verify straight-line K-step unrolling: no inner K-loop inside the tile loop.
    # For tp_gemm_rs_* / tp_gemm_reducescatter_tf32, top-level loops == 2 (tile loop + exit loop).
    # For tp_allgather_gemm_bf16_tc, top-level loops == 3 (push loop + tile loop + exit loop).
    _, m_counts = flatten_sync_manifest(sync_manifest)
    expected_loops = 3 if "allgather" in label else 2
    assert m_counts["loops"] == expected_loops, (
        f"{label}: expected {expected_loops} loops (straight-line k_steps=2), got {m_counts['loops']}"
    )

    dest = tmp_path / f"{label}_{recipe}"
    receipt = build_multigpu_emission(
        raw_mlir.encode("utf-8"),
        dest,
        binding=dict(res["binding"]),
        compiler_provenance={
            "status": res["status"],
            "protocol_verified": res["protocol_verified"],
            "compiler_executable_sha256": res["compiler_executable_sha256"],
            "compiler_executable_path": res["compiler_executable_path"],
        },
        profile="a100@v0",
        optimization_recipe=recipe,
        disassemble=True,
        sync_manifest=sync_manifest,
    )
    sv = receipt["sync_validation"]
    assert sv is not None
    assert sv["ok"] is True
    assert sv["violations"] == []
    assert sv["sync_validation_scope"] == "PTX+SASS"
    assert sv["sass_cfg_blocks"] > 0

    _, _, tools, _, _ = _resolve_multigpu_toolchain(None, "a100@v0")
    nvdisasm = tools["cuobjdump"].parent / "nvdisasm"
    if nvdisasm.is_file():
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        ptx_text = Path(receipt["files"]["ptx"]["path"]).read_text(encoding="ascii")
        nv_sass = subprocess.check_output(
            [str(nvdisasm), "--print-code", str(cubin_path)], text=True
        )
        nv_report = assert_emitted_sync_valid(
            sync_manifest,
            ptx_text,
            entry_point=receipt["binding"]["entry_point"],
            sass_text=nv_sass,
            resources=receipt["resources"],
            max_stack_bytes=0,
        )
        assert nv_report.ok is True
        assert nv_report.sync_validation_scope == "PTX+SASS"
        assert nv_report.sass_cfg_blocks == sv["sass_cfg_blocks"]







