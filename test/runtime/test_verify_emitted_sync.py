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
    invoke_multigpu_core,
)
from runtime.backend.multigpu_hopper_build import (  # noqa: E402
    build_hopper_multigpu_emission,
)
from runtime.backend.verify_emitted_sync import (  # noqa: E402
    SyncTranslationValidationError,
    _build_ptx_sync_cfg,
    _ptx_cfg_matches_sequence,
    assert_emitted_sync_valid,
    extract_ptx_entries,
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
