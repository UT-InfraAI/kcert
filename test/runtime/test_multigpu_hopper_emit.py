"""Verification suite for Phase 6 Hopper (sm_90a), multi-precision (BF16/FP16),
Hypercube Tree AllReduce, and MoE All-to-All multi-GPU emitters & backend builder.

Covers:
1. Rocq compilation, zero-axiom ``Print Assumptions`` (closed under global context),
   and negative gate rejection for ``src/emit/MultiGpuHopperKernels.v``.
2. MLIR 22 parsing (``mlir-opt``), ``validate_ptx``, ``ptxas -arch=sm_80`` and
   ``ptxas -arch=sm_90a`` assembly, ``cuobjdump`` resource verification, Hopper SASS
   hygiene audit (``FENCE.PROXY.ASYNC`` / ``FENCE.VIEW.ASYNC``, ``HGMMA``,
   ``.SYS`` syncs, ``MEMBAR.ALL.GPU``, ``stack_bytes == 0``), and signed receipt
   verification for all 6 new kernels across W in {2, 4, 8}.
3. Negative backend hygiene tests (prohibited ``.ftz`` / ``.approx``, format-contract
   opt-in, missing TMA proxy fence / WGMMA rejection, tampered receipt rejection).
4. Live 2x A100 NV12 hardware execution of ``tree_allreduce_f32``,
   ``twoshot_allreduce_bf16``, ``twoshot_allreduce_f16``, and ``moe_alltoall_f32``.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.mlir_nvvm import sha256
from runtime.backend.multigpu_hopper_build import (
    SCHEMA as HOPPER_BUILD_SCHEMA,
    audit_hopper_sass_hygiene,
    build_hopper_multigpu_emission,
    resolve_target_profile,
    verify_hopper_multigpu_receipt,
)
from runtime.launch.multigpu import load_cuda_driver, query_device_count
from runtime.launch.multigpu_torch import MultiGpuTorchContext


# ---------------------------------------------------------------------------
# Toolchain & Rocq evaluation helpers (zero hardcoded local paths)
# ---------------------------------------------------------------------------


def _find_rocq_bin() -> Path:
    env_rocq = os.environ.get("KCERT_ROCQ")
    if env_rocq and Path(env_rocq).is_file():
        return Path(env_rocq)
    tc_root = os.environ.get("KCERT_TOOLCHAIN_ROOT") or os.environ.get("KDSL_TOOLCHAIN_ROOT")
    if tc_root:
        candidate = Path(tc_root).expanduser() / "opam" / "kdv" / "bin" / "rocq"
        if candidate.is_file():
            return candidate
    which = shutil.which("rocq")
    if which:
        return Path(which)
    pytest.skip("rocq binary not found (set KCERT_TOOLCHAIN_ROOT / KDSL_TOOLCHAIN_ROOT or PATH)")


def _coq_project_flags() -> list[str]:
    return (ROOT / "_CoqProject").read_text().split()


def _raise_stack_limit() -> None:
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = hard if hard != resource.RLIM_INFINITY else resource.RLIM_INFINITY
        if soft != target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    except (OSError, ValueError):
        pass


def _parse_coq_string(text: str, start: int) -> tuple[str, int]:
    assert text[start] == '"', f"Expected opening quote at {start}, got {text[start:start + 24]!r}"
    idx = start + 1
    out: list[str] = []
    n = len(text)
    while idx < n:
        ch = text[idx]
        if ch == '"':
            if idx + 1 < n and text[idx + 1] == '"':
                out.append('"')
                idx += 2
            else:
                return "".join(out), idx + 1
        else:
            out.append(ch)
            idx += 1
    raise ValueError("Unterminated Coq string literal")


def _eval_rocq_emitters(exprs: list[tuple[str, str]]) -> dict[str, tuple[str, str]]:
    """Evaluate a batch of ``MultiGpuHopperKernels`` emitter expressions in one Rocq session."""
    rocq_bin = _find_rocq_bin()
    lines = [
        "From Stdlib Require Import Strings.String ZArith.ZArith.",
        "From Kcert.Emit Require Import MultiGpuHopperKernels.",
        "Open Scope nat_scope.",
        "Open Scope string_scope.",
        "Set Printing Depth 1000000.",
    ]
    for name, expr in exprs:
        lines.append(f'Compute ("BEGIN_KCERT_{name}", ({expr})).')
    script = "\n".join(lines) + "\n"

    env = dict(os.environ)
    env["OCAMLRUNPARAM"] = "l=128M"
    proc = subprocess.run(
        [str(rocq_bin), "top", *_coq_project_flags()],
        cwd=str(ROOT),
        input=script,
        capture_output=True,
        text=True,
        env=env,
        preexec_fn=_raise_stack_limit,
        check=True,
    )
    out = proc.stdout
    results: dict[str, tuple[str, str]] = {}
    for name, _ in exprs:
        marker = f'"BEGIN_KCERT_{name}"'
        pos = out.find(marker)
        assert pos != -1, f"Missing Rocq output marker for {name}; stderr={proc.stderr[-600:]}"
        match = re.search(
            r"(MgpuProtocolCertified|MgpuRejected)\s*,\s*",
            out[pos + len(marker):],
        )
        assert match is not None, f"Missing compile label for {name}"
        label = match.group(1)
        qpos = pos + len(marker) + match.end()
        emitted_text, _ = _parse_coq_string(out, qpos)
        results[name] = (label, emitted_text)
    return results


@pytest.fixture(scope="module")
def rocq_emissions() -> dict[str, tuple[str, str]]:
    """Evaluate all certified and rejected Phase 6 emitter test cases once per module."""
    exprs = [
        # Certified Hopper sm_90a kernels
        ("hopper_tma_w2", "hopper_tma_twoshot_allreduce_f32_labelled_text 2 1024 1 128"),
        ("hopper_tma_w4_coop", "hopper_tma_twoshot_allreduce_f32_labelled_text 4 1024 2 128"),
        ("hopper_wgmma_bf16_w2", "hopper_wgmma_gemm_reducescatter_bf16_labelled_text 2 128 128 32 4"),
        ("hopper_wgmma_bf16_w2_256x256", "hopper_wgmma_gemm_reducescatter_bf16_labelled_text 2 256 256 32 4"),
        ("hopper_wgmma_bf16_w4", "hopper_wgmma_gemm_reducescatter_bf16_labelled_text 4 256 64 32 4"),
        # Certified BF16 & FP16 Two-Shot AllReduce kernels
        ("twoshot_bf16_w2", "twoshot_allreduce_bf16_labelled_text 2 1024 1 128"),
        ("twoshot_bf16_w4", "twoshot_allreduce_bf16_labelled_text 4 1024 1 128"),
        ("twoshot_f16_w2", "twoshot_allreduce_f16_labelled_text 2 1024 1 128 32768%Z"),
        ("twoshot_f16_w4", "twoshot_allreduce_f16_labelled_text 4 1024 1 128 32768%Z"),
        ("twoshot_f16_w4_safe_65400", "twoshot_allreduce_f16_labelled_text 4 1024 1 128 65400%Z"),
        # Certified Hypercube Tree AllReduce (W = 2, 4, 8)
        ("tree_w2", "tree_allreduce_f32_labelled_text 2 1024 1 128"),
        ("tree_w4", "tree_allreduce_f32_labelled_text 4 1024 1 128"),
        ("tree_w8", "tree_allreduce_f32_labelled_text 8 1024 1 128"),
        # Certified MoE All-to-All (W = 2, 4, 8)
        ("moe_w2", "moe_alltoall_f32_labelled_text 2 64 128 1 128"),
        ("moe_w4", "moe_alltoall_f32_labelled_text 4 64 128 1 128"),
        ("moe_w8", "moe_alltoall_f32_labelled_text 8 64 128 1 128"),
        # Negative gate rejection checks
        ("rej_hopper_tma_w1", "hopper_tma_twoshot_allreduce_f32_labelled_text 1 1024 1 128"),
        ("rej_wgmma_bad_k", "hopper_wgmma_gemm_reducescatter_bf16_labelled_text 2 128 128 24 4"),
        ("rej_bf16_misaligned", "twoshot_allreduce_bf16_labelled_text 2 100 1 128"),
        ("rej_f16_overflow", "twoshot_allreduce_f16_labelled_text 2 1024 1 128 65504%Z"),
        ("rej_f16_rounding_overflow_w4", "twoshot_allreduce_f16_labelled_text 4 1024 1 128 65489%Z"),
        ("rej_f16_neg_bound", "twoshot_allreduce_f16_labelled_text 2 1024 1 128 (-1)%Z"),
        ("rej_tree_non_pow2", "tree_allreduce_f32_labelled_text 3 1024 1 128"),
        ("rej_tree_w6", "tree_allreduce_f32_labelled_text 6 1024 1 128"),
        ("rej_moe_bad_dim", "moe_alltoall_f32_labelled_text 4 64 10 1 128"),
    ]
    return _eval_rocq_emitters(exprs)


def _prov(emitted: bytes) -> dict[str, Any]:
    return {
        "schema": "kcert.multigpu-hopper-emit/v1",
        "compiler_executable_sha256": "b" * 64,
        "emission_sha256": sha256(emitted),
        "protocol_verified": True,
    }


def _require_2_gpus() -> None:
    try:
        cuda = load_cuda_driver()
        count = query_device_count(cuda)
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")
    if count < 2:
        pytest.skip(f"Need >= 2 GPUs for live NVLink test, found {count}")


# ---------------------------------------------------------------------------
# 1. Rocq compilation, zero-axiom Print Assumptions, and gate rejection
# ---------------------------------------------------------------------------


def test_rocq_compile_and_print_assumptions_closed():
    """Verify MultiGpuHopperKernels.v compiles cleanly with zero warnings, zero Admitted,
    and all 12 protocol soundness theorems are closed under the global context."""
    src_path = ROOT / "src" / "emit" / "MultiGpuHopperKernels.v"
    src_text = src_path.read_text()
    assert "Admitted." not in src_text
    assert not re.search(r"^\s*(Axiom|Parameter|Admitted)\b", src_text, re.MULTILINE)

    rocq_bin = _find_rocq_bin()
    flags = _coq_project_flags()

    # Re-compile and assert zero warnings / errors
    comp = subprocess.run(
        [str(rocq_bin), "c", *flags, "src/emit/MultiGpuHopperKernels.v"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert comp.returncode == 0, f"rocq c failed:\n{comp.stderr}\n{comp.stdout}"
    assert "Warning:" not in comp.stderr and "Warning:" not in comp.stdout, (
        f"Unexpected Rocq warning:\n{comp.stderr}\n{comp.stdout}"
    )

    theorems = [
        "hopper_tma_twoshot_allreduce_f32_certified_implies_protocol_ok",
        "hopper_tma_twoshot_allreduce_f32_certified_implies_semantic_ok",
        "hopper_wgmma_gemm_reducescatter_bf16_certified_implies_protocol_ok",
        "hopper_wgmma_gemm_reducescatter_bf16_certified_implies_semantic_ok",
        "twoshot_allreduce_bf16_certified_implies_protocol_ok",
        "twoshot_allreduce_bf16_certified_implies_semantic_ok",
        "twoshot_allreduce_f16_certified_implies_protocol_ok",
        "twoshot_allreduce_f16_certified_implies_semantic_ok",
        "twoshot_allreduce_f16_rejects_rounding_overflow_w4",
        "tree_allreduce_f32_certified_implies_protocol_ok",
        "tree_allreduce_f32_certified_implies_semantic_ok",
        "moe_alltoall_f32_certified_implies_protocol_ok",
        "moe_alltoall_f32_certified_implies_semantic_ok",
    ]
    script = (
        "From Kcert.Emit Require Import MultiGpuHopperKernels.\n"
        + "\n".join(f"Print Assumptions {thm}." for thm in theorems)
        + "\n"
    )
    proc = subprocess.run(
        [str(rocq_bin), "top", *flags],
        cwd=str(ROOT),
        input=script,
        capture_output=True,
        text=True,
        check=True,
    )
    closed_count = proc.stdout.count("Closed under the global context")
    assert closed_count == len(theorems), (
        f"Expected {len(theorems)} closed theorems, got {closed_count}:\n{proc.stdout}"
    )
    assert "Axioms:" not in proc.stdout

    # Also verify real-valued FP16 no-overflow soundness theorem uses only standard Stdlib axioms.
    fp16_script = (
        "From Kcert.Emit Require Import MultiGpuHopperKernels.\n"
        "Print Assumptions twoshot_allreduce_f16_gate_implies_fp16_no_overflow.\n"
    )
    fp16_proc = subprocess.run(
        [str(rocq_bin), "top", *flags],
        cwd=str(ROOT),
        input=fp16_script,
        capture_output=True,
        text=True,
        check=True,
    )
    assert "twoshot_allreduce_f16_gate_implies_fp16_no_overflow" not in fp16_proc.stderr
    in_axioms = False
    for line in fp16_proc.stdout.splitlines():
        if line.strip() == "Axioms:":
            in_axioms = True
            continue
        if in_axioms and line.startswith("Rocq <"):
            break
        if in_axioms:
            m = re.match(r"^([A-Za-z0-9_.]+)\s*:", line)
            if m:
                axiom_name = m.group(1)
                assert any(
                    axiom_name.startswith(prefix)
                    for prefix in (
                        "ClassicalDedekindReals.",
                        "FunctionalExtensionality.",
                        "Classical_Prop.",
                        "Raxioms.",
                    )
                ), f"Unexpected custom axiom in FP16 no-overflow theorem: {axiom_name}"


def test_negative_gate_rejections(rocq_emissions: dict[str, tuple[str, str]]):
    """Invalid shapes, non-power-of-2 tree world sizes, and FP16 overflow bounds are rejected."""
    for key in (
        "rej_hopper_tma_w1",
        "rej_wgmma_bad_k",
        "rej_bf16_misaligned",
        "rej_f16_overflow",
        "rej_f16_rounding_overflow_w4",
        "rej_f16_neg_bound",
        "rej_tree_non_pow2",
        "rej_tree_w6",
        "rej_moe_bad_dim",
    ):
        label, text = rocq_emissions[key]
        assert label == "MgpuRejected", f"{key} should be rejected"
        assert text == "", f"{key} should emit empty string on rejection"

    # Verify W=4, max_abs_sum=65400 is strictly accepted while W=4, max_abs_sum=65489 is rejected.
    safe_label, safe_text = rocq_emissions["twoshot_f16_w4_safe_65400"]
    assert safe_label == "MgpuProtocolCertified"
    assert "kcert.fp16_declared_abs_sum_bound = 65400" in safe_text


# ---------------------------------------------------------------------------
# 2. Hopper sm_90a compilation & SASS hygiene audit (TMA + WGMMA BF16)
# ---------------------------------------------------------------------------


def test_hopper_tma_twoshot_allreduce_f32_sm90a_build_and_sass_audit(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
):
    """Compile Hopper TMA Two-Shot AllReduce for sm_90a (W=2 single-CTA & W=4 cooperative)."""
    for key, blocks, coop, zero_gpu in (
        ("hopper_tma_w2", 1, False, True),
        ("hopper_tma_w4_coop", 2, True, False),
    ):
        label, text = rocq_emissions[key]
        assert label == "MgpuProtocolCertified"
        assert "fence.proxy.async.global" in text
        assert "cp.async.bulk.wait_group 0" in text
        assert "ClauseTmaAsyncSys" in text

        emitted = text.encode("utf-8")
        receipt = build_hopper_multigpu_emission(
            emitted,
            tmp_path / key,
            binding={
                "entry_point": "kcert_hopper_tma_twoshot_allreduce_f32",
                "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
                "grid_dim": [blocks, 1, 1],
                "block_dim": [128, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": coop,
            },
            compiler_provenance=_prov(emitted),
            arch="sm_90a",
            require_sys_scope=True,
            require_tma_proxy_fence=True,
            require_zero_membar_gpu=zero_gpu,
            max_stack_bytes=0,
        )
        assert receipt["schema"] == HOPPER_BUILD_SCHEMA
        assert receipt["sm_target"] == "sm_90a"
        sa = receipt["sass_audit"]
        assert sa["hygiene_ok"] is True
        assert sa["FENCE.VIEW.ASYNC.G"] >= 2
        assert sa["FENCE.PROXY.ASYNC"] >= 2
        assert sa["UTMACMDFLUSH"] >= 2
        assert sa["DEPBAR"] >= 2
        assert sa["SYS_SCOPE_TOTAL"] >= 6
        assert sa["stack_bytes"] == 0
        if zero_gpu:
            assert sa["MEMBAR.ALL.GPU"] == 0
        else:
            assert sa["MEMBAR.ALL.GPU"] >= 1
        verify_hopper_multigpu_receipt(Path(receipt["receipt_path"]))


def test_hopper_wgmma_gemm_reducescatter_bf16_sm90a_build_and_sass_audit(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
):
    """Compile Hopper WGMMA BF16 tile-pipelined GEMM+ReduceScatter for sm_90a (W=2, W=2 256x256, W=4),
    and verify regression invariants for Bugs #3-#5 (descriptors, core-matrix SMEM layout,
    m64n64k16 accumulator unpacking, row-major C_out for N > 64, and %ep2 exit bracket)."""
    # Mathematical bijection sanity checks for Bug #3 (K-major 8x8 BF16 core-matrix SMEM layout)
    # and Bug #4 (PTX ISA m64n64k16 accumulator fragment -> row-major 64x64 BF16 tile).
    smem_offsets = {
        (r // 8) * 256 + (c // 8) * 128 + (r % 8) * 16 + (c % 8) * 2
        for r in range(64)
        for c in range(16)
    }
    assert smem_offsets == set(range(0, 2048, 2))
    assert ((8 << 16) | (16 << 32)) == 68720001024

    acc_coords: set[tuple[int, int]] = set()
    for tid in range(128):
        warp = tid // 32
        lane = tid % 32
        row0 = warp * 16 + lane // 4
        col0_p = lane % 4
        r0_base = row0 * 32 + col0_p
        r1_base = r0_base + 256
        for g in range(8):
            for base in (r0_base, r1_base):
                pair_off = base + 4 * g
                elem0 = 2 * pair_off
                elem1 = elem0 + 1
                acc_coords.add((elem0 // 64, elem0 % 64))
                acc_coords.add((elem1 // 64, elem1 % 64))
    assert len(acc_coords) == 64 * 64

    for key in ("hopper_wgmma_bf16_w2", "hopper_wgmma_bf16_w2_256x256", "hopper_wgmma_bf16_w4"):
        label, text = rocq_emissions[key]
        assert label == "MgpuProtocolCertified"
        assert "nvvm.wgmma.mma_async" in text
        assert "fence.proxy.async.global" in text
        assert "fence.proxy.async.shared::cta" in text
        assert "CollectiveMultiPrecBounds.bf16_fp32_accum_allreduce_envelope" in text
        # Bug #3: canonical LBO=128B / SBO=256B no-swizzle descriptor (never broken LBO=16B)
        assert "68720001024" in text
        assert "68719542272" not in text
        assert "%a_smem_v8" in text
        assert "%Bs_tbase_p" in text
        # Bug #4: exact m64n64k16 accumulator unpack & row-major C_out addressing
        assert "%acc_r0_base" in text
        assert "%acc_r1_base" in text
        assert "%rv_row" in text
        assert "%out_row_v8" in text
        assert "%out_col_v8" in text
        # Bug #5: cross-launch exit bracket (grs_exit_tail / %ep2)
        assert "grs_exit_tail" in text
        assert "%ep2 = arith.addi %epoch_base, %c2_i32" in text
        assert "%self_exit_sig" in text
        assert "scf.for %et = %bid to %cTotalTiles step %gdim" in text
        assert "%e_sig_ptr" in text

        emitted = text.encode("utf-8")
        receipt = build_hopper_multigpu_emission(
            emitted,
            tmp_path / key,
            binding={
                "entry_point": "kcert_hopper_wgmma_gemm_reducescatter_bf16",
                "argument_abi": ["pointer"] * 5 + ["i32", "i32"],
                "grid_dim": [4, 1, 1],
                "block_dim": [128, 1, 1],
                "dynamic_smem_bytes": 8192,
                "cooperative": False,
            },
            compiler_provenance=_prov(emitted),
            profile="h100@v0",
            require_sys_scope=True,
            require_tma_proxy_fence=True,
            require_wgmma=True,
            require_zero_membar_gpu=True,
            max_stack_bytes=0,
        )
        sa = receipt["sass_audit"]
        assert sa["hygiene_ok"] is True
        assert sa["HGMMA"] >= 1
        assert sa["GMMA_TOTAL"] >= 1
        assert sa["FENCE.VIEW.ASYNC.G"] >= 1
        assert sa["FENCE.VIEW.ASYNC.S"] >= 1
        assert sa["UTMACMDFLUSH"] >= 1
        assert sa["DEPBAR"] >= 1
        assert sa["F2FP"] >= 1
        assert sa["MEMBAR.ALL.GPU"] == 0
        assert sa["SYS_SCOPE_TOTAL"] >= 8
        assert sa["stack_bytes"] == 0
        assert isinstance(sa["regs"], int) and sa["regs"] > 0
        verify_hopper_multigpu_receipt(Path(receipt["receipt_path"]))


# ---------------------------------------------------------------------------
# 3. Multi-precision BF16/FP16, Hypercube Tree (W=2,4,8), MoE All-to-All (W=2,4,8)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("arch", ["sm_80", "sm_90a"])
@pytest.mark.parametrize("key,entry", [
    ("twoshot_bf16_w2", "kcert_twoshot_allreduce_bf16"),
    ("twoshot_bf16_w4", "kcert_twoshot_allreduce_bf16"),
    ("twoshot_f16_w2", "kcert_twoshot_allreduce_f16"),
    ("twoshot_f16_w4", "kcert_twoshot_allreduce_f16"),
])
def test_twoshot_bf16_f16_compile_sm80_and_sm90a(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
    arch: str,
    key: str,
    entry: str,
):
    """Compile BF16 & FP16 Two-Shot AllReduce on both sm_80 and sm_90a with zero .ftz."""
    label, text = rocq_emissions[key]
    assert label == "MgpuProtocolCertified"
    if "bf16" in key:
        assert "fma.rn.bf16x2" in text
    else:
        assert "kcert.fp16_max_finite = 65504" in text
        assert "kcert.fp16_declared_abs_sum_bound = 32768" in text
        assert "add.rn.f16x2" in text

    emitted = text.encode("utf-8")
    receipt = build_hopper_multigpu_emission(
        emitted,
        tmp_path / f"{key}_{arch}",
        binding={
            "entry_point": entry,
            "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
            "grid_dim": [1, 1, 1],
            "block_dim": [128, 1, 1],
            "dynamic_smem_bytes": 0,
            "cooperative": False,
        },
        compiler_provenance=_prov(emitted),
        arch=arch,
        require_sys_scope=True,
        require_zero_membar_gpu=True,
        max_stack_bytes=0,
    )
    sa = receipt["sass_audit"]
    assert sa["hygiene_ok"] is True
    assert sa["ptx_has_ftz"] is False
    assert sa["ptx_has_approx"] is False
    assert sa["MEMBAR.ALL.GPU"] == 0
    assert sa["stack_bytes"] == 0


@pytest.mark.parametrize("w,expected_rounds,min_sys", [
    (2, 1, 6),
    (4, 2, 10),
    (8, 3, 14),
])
def test_tree_allreduce_f32_w2_w4_w8_sm80_and_sm90a(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
    w: int,
    expected_rounds: int,
    min_sys: int,
):
    """Verify O(log W) Hypercube Tree AllReduce at W = 2, 4, 8 on sm_80 and sm_90a."""
    label, text = rocq_emissions[f"tree_w{w}"]
    assert label == "MgpuProtocolCertified"
    assert f"k={expected_rounds} rounds" in text
    for s in range(expected_rounds):
        assert f"// Round {s} of {expected_rounds}" in text
        assert f"acquire ep+{s + 1}, release ep+{s + 2}" in text

    emitted = text.encode("utf-8")
    for arch in ("sm_80", "sm_90a"):
        receipt = build_hopper_multigpu_emission(
            emitted,
            tmp_path / f"tree_w{w}_{arch}",
            binding={
                "entry_point": "kcert_tree_allreduce_f32",
                "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
                "grid_dim": [1, 1, 1],
                "block_dim": [128, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": False,
            },
            compiler_provenance=_prov(emitted),
            arch=arch,
            require_sys_scope=True,
            require_zero_membar_gpu=True,
            max_stack_bytes=0,
        )
        sa = receipt["sass_audit"]
        assert sa["hygiene_ok"] is True
        assert sa["SYS_SCOPE_TOTAL"] >= min_sys
        assert sa["MEMBAR.ALL.GPU"] == 0
        assert sa["stack_bytes"] == 0


@pytest.mark.parametrize("w", [2, 4, 8])
def test_moe_alltoall_f32_w2_w4_w8_sm80_and_sm90a(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
    w: int,
):
    """Verify variable-length prefix-sum disjoint CRemoteWrite MoE All-to-All at W = 2, 4, 8."""
    label, text = rocq_emissions[f"moe_w{w}"]
    assert label == "MgpuProtocolCertified"
    for d in range(w):
        assert f"// Disjoint P2P CRemoteWrite dispatch to expert rank {d}" in text

    emitted = text.encode("utf-8")
    for arch in ("sm_80", "sm_90a"):
        receipt = build_hopper_multigpu_emission(
            emitted,
            tmp_path / f"moe_w{w}_{arch}",
            binding={
                "entry_point": "kcert_moe_alltoall_f32",
                "argument_abi": ["pointer"] * 6 + ["i32", "i32"],
                "grid_dim": [1, 1, 1],
                "block_dim": [128, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": False,
            },
            compiler_provenance=_prov(emitted),
            arch=arch,
            require_sys_scope=True,
            require_zero_membar_gpu=True,
            max_stack_bytes=0,
        )
        sa = receipt["sass_audit"]
        assert sa["hygiene_ok"] is True
        assert sa["SYS_SCOPE_TOTAL"] >= 4
        assert sa["MEMBAR.ALL.GPU"] == 0
        assert sa["stack_bytes"] == 0


# ---------------------------------------------------------------------------
# 4. Negative backend & Hopper SASS hygiene audit tests
# ---------------------------------------------------------------------------


def test_hopper_build_rejects_prohibited_ftz_and_approx_unless_format_contract_allows(tmp_path: Path):
    """Reject .ftz / .approx by default; allow .ftz ONLY for explicitly declared format contracts."""
    ftz_f16_mlir = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @k_ftz_f16(%a: memref<2xi32>, %b: memref<2xi32>, %o: memref<2xi32>) kernel {
      %c0 = arith.constant 0 : index
      %va = memref.load %a[%c0] : memref<2xi32>
      %vb = memref.load %b[%c0] : memref<2xi32>
      %vs = llvm.inline_asm "add.rn.ftz.f16x2 $0, $1, $2;", "=r,r,r" %va, %vb : (i32, i32) -> i32
      memref.store %vs, %o[%c0] : memref<2xi32>
      gpu.return
    }
  }
}
"""
    base_binding = {
        "entry_point": "k_ftz_f16",
        "argument_abi": ["pointer", "pointer", "pointer"],
        "grid_dim": [1, 1, 1],
        "block_dim": [32, 1, 1],
        "dynamic_smem_bytes": 0,
        "cooperative": False,
    }
    # Without format contract, .ftz is strictly rejected
    with pytest.raises(ValueError, match="prohibited numerical modifier"):
        build_hopper_multigpu_emission(
            ftz_f16_mlir,
            tmp_path / "ftz_rejected",
            binding=base_binding,
            compiler_provenance=_prov(ftz_f16_mlir),
            arch="sm_90a",
            require_sys_scope=False,
        )

    # With explicit fp16-native-ftz/v1 format contract, add.rn.ftz.f16x2 is admitted
    contract_binding = {
        **base_binding,
        "numerical_contract": {"format_profile": "fp16-native-ftz/v1"},
    }
    rec = build_hopper_multigpu_emission(
        ftz_f16_mlir,
        tmp_path / "ftz_allowed",
        binding=contract_binding,
        compiler_provenance=_prov(ftz_f16_mlir),
        arch="sm_90a",
        require_sys_scope=False,
    )
    assert rec["sass_audit"]["ptx_has_ftz"] is True

    # .approx is still strictly rejected even on sm_90a
    approx_mlir = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @k_bad_approx(%src: memref<1xf32>, %dst: memref<1xf32>) kernel {
      %c0 = arith.constant 0 : index
      %x = memref.load %src[%c0] : memref<1xf32>
      %y = llvm.inline_asm "rcp.approx.f32 $0, $1;", "=f,f" %x : (f32) -> f32
      memref.store %y, %dst[%c0] : memref<1xf32>
      gpu.return
    }
  }
}
"""
    with pytest.raises(ValueError, match="prohibited numerical modifier"):
        build_hopper_multigpu_emission(
            approx_mlir,
            tmp_path / "approx_rejected",
            binding={
                "entry_point": "k_bad_approx",
                "argument_abi": ["pointer", "pointer"],
                "grid_dim": [1, 1, 1],
                "block_dim": [32, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": False,
            },
            compiler_provenance=_prov(approx_mlir),
            arch="sm_90a",
            require_sys_scope=False,
        )


def test_hopper_sass_hygiene_rejects_missing_proxy_fence_wgmma_and_tampered_receipt(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
):
    """Verify Hopper SASS hygiene catches missing TMA fence / WGMMA and receipt tampering."""
    _, tree_text = rocq_emissions["tree_w2"]
    emitted = tree_text.encode("utf-8")
    binding = {
        "entry_point": "kcert_tree_allreduce_f32",
        "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
        "grid_dim": [1, 1, 1],
        "block_dim": [128, 1, 1],
        "dynamic_smem_bytes": 0,
        "cooperative": False,
    }
    with pytest.raises(ValueError, match="FENCE.PROXY.ASYNC"):
        build_hopper_multigpu_emission(
            emitted,
            tmp_path / "missing_tma_fence",
            binding=binding,
            compiler_provenance=_prov(emitted),
            arch="sm_90a",
            require_tma_proxy_fence=True,
        )
    with pytest.raises(ValueError, match="WGMMA"):
        build_hopper_multigpu_emission(
            emitted,
            tmp_path / "missing_wgmma",
            binding=binding,
            compiler_provenance=_prov(emitted),
            arch="sm_90a",
            require_wgmma=True,
        )

    # Tampered receipt check
    rec = build_hopper_multigpu_emission(
        emitted,
        tmp_path / "tamper_check",
        binding=binding,
        compiler_provenance=_prov(emitted),
        arch="sm_90a",
    )
    rpath = Path(rec["receipt_path"])
    verify_hopper_multigpu_receipt(rpath)
    data = json.loads(rpath.read_text())
    data["sm_target"] = "sm_80"
    rpath.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="Receipt digest mismatch"):
        verify_hopper_multigpu_receipt(rpath)

    # Profile/arch resolver sanity
    assert resolve_target_profile(arch="sm_80") == "a100@v0"
    assert resolve_target_profile(arch="sm_90a") == "h100@v0"
    with pytest.raises(ValueError):
        resolve_target_profile(arch="sm_70")
    with pytest.raises(ValueError):
        resolve_target_profile(profile="a100@v0", arch="sm_90a")

    # Direct unit test of stack_bytes violation and regs propagation in audit_hopper_sass_hygiene
    audit = audit_hopper_sass_hygiene(
        "/*0000*/ MEMBAR.ALL.SYS ;",
        resources={"reg_count": 48, "stack_bytes": 64},
        require_sys_scope=True,
        max_stack_bytes=0,
    )
    assert audit["hygiene_ok"] is False
    assert audit["stack_bytes_ok"] is False
    assert audit["regs"] == 48

    # Bug #7 regression: PTX fence.proxy.async.global must NEVER mask a missing SASS FENCE.VIEW.ASYNC
    ptx_only_audit = audit_hopper_sass_hygiene(
        "/*0000*/ MEMBAR.ALL.SYS ;\n/*0010*/ STG.E.STRONG.SYS [R2], R3 ;",
        resources={"reg_count": 32, "stack_bytes": 0},
        ptx_text="fence.proxy.async.global;\n",
        require_sys_scope=True,
        require_tma_proxy_fence=True,
    )
    assert ptx_only_audit["ptx_fence_proxy_async"] == 1
    assert ptx_only_audit["FENCE.VIEW.ASYNC"] == 0
    assert ptx_only_audit["has_tma_proxy_fence"] is False
    assert ptx_only_audit["hygiene_ok"] is False
    assert any("FENCE.VIEW.ASYNC" in v for v in ptx_only_audit["violations"])

    # Bug #8 regression: disassemble=False must refuse SASS-dependent require_* flags
    for flag_name in (
        "require_sys_scope",
        "require_tma_proxy_fence",
        "require_wgmma",
        "require_zero_membar_gpu",
    ):
        kwargs = {
            "require_sys_scope": False,
            "require_tma_proxy_fence": False,
            "require_wgmma": False,
            "require_zero_membar_gpu": False,
        }
        kwargs[flag_name] = True
        with pytest.raises(ValueError, match="disassemble=False"):
            build_hopper_multigpu_emission(
                emitted,
                tmp_path / f"no_disasm_{flag_name}",
                binding=binding,
                compiler_provenance=_prov(emitted),
                arch="sm_90a",
                disassemble=False,
                **kwargs,
            )

    # Bug #8 regression: disassemble=False with all require_*=False still enforces max_stack_bytes
    with pytest.raises(ValueError, match="stack_bytes"):
        build_hopper_multigpu_emission(
            emitted,
            tmp_path / "no_disasm_stack_fail",
            binding=binding,
            compiler_provenance=_prov(emitted),
            arch="sm_90a",
            disassemble=False,
            require_sys_scope=False,
            require_tma_proxy_fence=False,
            require_wgmma=False,
            require_zero_membar_gpu=False,
            max_stack_bytes=-1,
        )

    no_disasm_ok = build_hopper_multigpu_emission(
        emitted,
        tmp_path / "no_disasm_ok",
        binding=binding,
        compiler_provenance=_prov(emitted),
        arch="sm_90a",
        disassemble=False,
        require_sys_scope=False,
        require_tma_proxy_fence=False,
        require_wgmma=False,
        require_zero_membar_gpu=False,
        max_stack_bytes=0,
    )
    assert no_disasm_ok["disassembly"] is False
    assert no_disasm_ok["sass_audit"] is None
    assert no_disasm_ok["resources"]["stack_bytes"] == 0


# ---------------------------------------------------------------------------
# 5. Live 2x A100 NV12 hardware execution tests
# ---------------------------------------------------------------------------


def test_live_2x_a100_tree_allreduce_f32(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
):
    """Execute Rocq-emitted Hypercube Tree AllReduce (W=2) live across 2x A100 GPUs
    for 4 back-to-back launches with zero host sync and verify exact IEEE FP32 results."""
    _require_2_gpus()
    import torch

    _, text = rocq_emissions["tree_w2"]
    emitted = text.encode("utf-8")
    n_elems = 1024
    receipt = build_hopper_multigpu_emission(
        emitted,
        tmp_path / "live_tree_w2",
        binding={
            "entry_point": "kcert_tree_allreduce_f32",
            "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
            "grid_dim": [1, 1, 1],
            "block_dim": [128, 1, 1],
            "dynamic_smem_bytes": 0,
            "cooperative": False,
        },
        compiler_provenance=_prov(emitted),
        arch="sm_80",
        require_sys_scope=True,
        require_zero_membar_gpu=True,
    )
    cubin_path = Path(receipt["files"]["cubin"]["path"])
    cubin_sha = receipt["files"]["cubin"]["sha256"]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(cubin_path, "kcert_tree_allreduce_f32", expected_sha256=cubin_sha)
        ws = ctx.allocate_workspace(
            buf_bytes=2 * n_elems * 4,  # (k+1)*N = 2*N f32 staging slots
            num_signal_channels=1,
            max_ep_per_launch=2,  # k + 1 = 2 monotonic epochs per launch
            cooperative=False,
        )
        torch.manual_seed(42)
        in0_cpu = torch.randn(n_elems, dtype=torch.float32)
        in1_cpu = torch.randn(n_elems, dtype=torch.float32)
        expected = in0_cpu + in1_cpu

        in_bufs = [in0_cpu.to("cuda:0"), in1_cpu.to("cuda:1")]
        out_bufs = [torch.zeros(n_elems, dtype=torch.float32, device=f"cuda:{r}") for r in (0, 1)]

        for _ in range(4):
            _, epoch_base = ws.prepare_epoch()
            args_per_rank = [
                [
                    ("pointer", in_bufs[r].data_ptr()),
                    ("pointer", out_bufs[r].data_ptr()),
                    ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", epoch_base),
                ]
                for r in (0, 1)
            ]
            ctx.launch_kernel(loaded, receipt["binding"], args_per_rank, workspace=ws, synchronize=False)
            ws.commit_epoch()

        ctx.synchronize(watchdog_seconds=15.0)
        for r in (0, 1):
            assert torch.equal(out_bufs[r].cpu(), expected), f"GPU {r} tree_allreduce_f32 mismatch"
        loaded.unload()


@pytest.mark.parametrize("key,entry,torch_dtype", [
    ("twoshot_bf16_w2", "kcert_twoshot_allreduce_bf16", "bfloat16"),
    ("twoshot_f16_w2", "kcert_twoshot_allreduce_f16", "float16"),
])
def test_live_2x_a100_twoshot_bf16_and_f16(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
    key: str,
    entry: str,
    torch_dtype: str,
):
    """Execute Rocq-emitted BF16 & FP16 Two-Shot AllReduce live across 2x A100 GPUs
    and verify exact IEEE RNE bit-for-bit equality against PyTorch reference sums."""
    _require_2_gpus()
    import torch

    dtype = getattr(torch, torch_dtype)
    _, text = rocq_emissions[key]
    emitted = text.encode("utf-8")
    n_elems = 1024
    receipt = build_hopper_multigpu_emission(
        emitted,
        tmp_path / f"live_{key}",
        binding={
            "entry_point": entry,
            "argument_abi": ["pointer"] * 4 + ["i32", "i32"],
            "grid_dim": [1, 1, 1],
            "block_dim": [128, 1, 1],
            "dynamic_smem_bytes": 0,
            "cooperative": False,
        },
        compiler_provenance=_prov(emitted),
        arch="sm_80",
        require_sys_scope=True,
        require_zero_membar_gpu=True,
    )
    cubin_path = Path(receipt["files"]["cubin"]["path"])
    cubin_sha = receipt["files"]["cubin"]["sha256"]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(cubin_path, entry, expected_sha256=cubin_sha)
        ws = ctx.allocate_workspace(
            buf_bytes=n_elems * 2,  # 2 bytes per bf16/f16 element
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=False,
        )
        torch.manual_seed(123)
        in0_cpu = (torch.randn(n_elems, dtype=torch.float32) * 10.0).to(dtype)
        in1_cpu = (torch.randn(n_elems, dtype=torch.float32) * 10.0).to(dtype)
        expected = in0_cpu + in1_cpu

        in_bufs = [in0_cpu.to("cuda:0"), in1_cpu.to("cuda:1")]
        out_bufs = [torch.zeros(n_elems, dtype=dtype, device=f"cuda:{r}") for r in (0, 1)]
        # peer_bufs layout for Two-Shot: [stg_0, stg_1, out_0, out_1]
        peer_table_vals = [
            ws.payload_ptrs[0],
            ws.payload_ptrs[1],
            out_bufs[0].data_ptr(),
            out_bufs[1].data_ptr(),
        ]
        peer_tables = [
            torch.tensor(peer_table_vals, dtype=torch.int64, device=f"cuda:{r}")
            for r in (0, 1)
        ]

        for _ in range(4):
            _, epoch_base = ws.prepare_epoch()
            args_per_rank = [
                [
                    ("pointer", in_bufs[r].data_ptr()),
                    ("pointer", out_bufs[r].data_ptr()),
                    ("pointer", peer_tables[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", epoch_base),
                ]
                for r in (0, 1)
            ]
            ctx.launch_kernel(loaded, receipt["binding"], args_per_rank, workspace=ws, synchronize=False)
            ws.commit_epoch()

        ctx.synchronize(watchdog_seconds=15.0)
        for r in (0, 1):
            assert torch.equal(out_bufs[r].cpu(), expected), f"GPU {r} {key} mismatch"
        loaded.unload()


def test_live_2x_a100_moe_alltoall_f32(
    rocq_emissions: dict[str, tuple[str, str]],
    tmp_path: Path,
):
    """Execute Rocq-emitted variable-length prefix-sum MoE All-to-All live across 2x A100 GPUs."""
    _require_2_gpus()
    import torch

    _, text = rocq_emissions["moe_w2"]
    emitted = text.encode("utf-8")
    max_tokens = 64
    hidden_dim = 128
    receipt = build_hopper_multigpu_emission(
        emitted,
        tmp_path / "live_moe_w2",
        binding={
            "entry_point": "kcert_moe_alltoall_f32",
            "argument_abi": ["pointer"] * 6 + ["i32", "i32"],
            "grid_dim": [1, 1, 1],
            "block_dim": [128, 1, 1],
            "dynamic_smem_bytes": 0,
            "cooperative": False,
        },
        compiler_provenance=_prov(emitted),
        arch="sm_80",
        require_sys_scope=True,
        require_zero_membar_gpu=True,
    )
    cubin_path = Path(receipt["files"]["cubin"]["path"])
    cubin_sha = receipt["files"]["cubin"]["sha256"]

    # Asymmetric variable-length routing table:
    #   Rank 0 sends 3 tokens -> expert 0 (dst_off=0), 5 tokens -> expert 1 (dst_off=0)
    #   Rank 1 sends 2 tokens -> expert 0 (dst_off=3), 4 tokens -> expert 1 (dst_off=5)
    send_offsets_host = [[0, 3], [0, 2]]
    send_counts_host = [[3, 5], [2, 4]]
    dst_offsets_host = [[0, 0], [3, 5]]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(cubin_path, "kcert_moe_alltoall_f32", expected_sha256=cubin_sha)
        ws = ctx.allocate_workspace(
            buf_bytes=max_tokens * hidden_dim * 4,  # recv buffers on each GPU
            num_signal_channels=1,
            max_ep_per_launch=1,
            cooperative=False,
        )
        torch.manual_seed(77)
        send_cpu = [
            torch.randn(max_tokens, hidden_dim, dtype=torch.float32) + (r + 1) * 100.0
            for r in (0, 1)
        ]
        send_dev = [send_cpu[r].reshape(-1).to(f"cuda:{r}") for r in (0, 1)]
        s_off_dev = [torch.tensor(send_offsets_host[r], dtype=torch.int32, device=f"cuda:{r}") for r in (0, 1)]
        s_cnt_dev = [torch.tensor(send_counts_host[r], dtype=torch.int32, device=f"cuda:{r}") for r in (0, 1)]
        d_off_dev = [torch.tensor(dst_offsets_host[r], dtype=torch.int32, device=f"cuda:{r}") for r in (0, 1)]

        _, epoch_base = ws.prepare_epoch()
        args_per_rank = [
            [
                ("pointer", send_dev[r].data_ptr()),
                ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                ("pointer", s_off_dev[r].data_ptr()),
                ("pointer", s_cnt_dev[r].data_ptr()),
                ("pointer", d_off_dev[r].data_ptr()),
                ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                ("i32", r),
                ("i32", epoch_base),
            ]
            for r in (0, 1)
        ]
        ctx.launch_kernel(loaded, receipt["binding"], args_per_rank, workspace=ws, synchronize=False)
        ws.commit_epoch()
        ctx.synchronize(watchdog_seconds=15.0)

        # Verify each expert rank received the exact disjoint prefix-sum token slices!
        for d in (0, 1):
            recv_view = ws.payload_bufs[d].view(torch.float32).reshape(max_tokens, hidden_dim).cpu()
            for s in (0, 1):
                cnt = send_counts_host[s][d]
                s0 = send_offsets_host[s][d]
                d0 = dst_offsets_host[s][d]
                expected_slice = send_cpu[s][s0 : s0 + cnt]
                actual_slice = recv_view[d0 : d0 + cnt]
                assert torch.equal(actual_slice, expected_slice), (
                    f"MoE expert {d} slice from source {s} mismatch"
                )
        loaded.unload()
