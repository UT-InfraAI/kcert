"""Unit and live 2x A100 NV12 tests for multigpu_build.py and multigpu_torch.py."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import stat
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.mlir_nvvm import sha256
from runtime.backend.multigpu_build import (
    SCHEMA as BUILD_SCHEMA,
    audit_sass_collective_hygiene,
    build_multigpu_emission,
    compile_certified_multigpu_kernel,
    invoke_multigpu_core,
    verify_multigpu_receipt,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    MultiGpuPlanRejected,
    load_cuda_driver,
    query_device_count,
)
from runtime.launch.multigpu_torch import (
    ETA_F32,
    FTZ_F32,
    U_F32,
    MultiGpuTorchContext,
    atomic_f32_envelope,
    gamma_f32,
    gemm_collective_error_bound,
    tree_f32_envelope,
)

# ---------------------------------------------------------------------------
# MLIR 22 test kernels (tiny .sys message-passing collective + negative .ftz/.approx)
# ---------------------------------------------------------------------------

# 2-GPU .sys message-passing kernel:
#   - Each of 64 threads writes (rank + 1)*1000 + launch_gen*100 + tid to local_payload[tid]
#   - bar.sync 0; thread 0 executes fence.acq_rel.sys + st.release.sys.global.u32 [local_sig_ch0], ep_ready
#   - thread 0 spins on ld.acquire.sys.global.u32 [peer_sig_ch0] >= ep_ready; bar.sync 0
#   - Each thread reads peer_payload[tid] over NVLink P2P and writes local_val + peer_val to out_buf[launch_gen*64 + tid]
#   - bar.sync 0; thread 0 signals [local_sig_ch1] = ep_done and waits [peer_sig_ch1] >= ep_done
#     so back-to-back launches with zero host sync never overwrite local_payload before peer reads it!
SYS_MESSAGE_PASSING_MLIR = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @mgpu_sys_exchange(
        %local_payload: memref<64xi32>,
        %peer_payload: memref<64xi32>,
        %local_sig: memref<64xi32>,
        %peer_sig: memref<64xi32>,
        %out_buf: memref<1024xi32>,
        %rank: i32,
        %launch_gen: i32,
        %epoch_base: i32) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 64, 1, 1>} {
      %tid = gpu.thread_id x
      %tid_i32 = arith.index_cast %tid : index to i32
      %c0_idx = arith.constant 0 : index
      %c1_i32 = arith.constant 1 : i32
      %c2_i32 = arith.constant 2 : i32
      %c64_i32 = arith.constant 64 : i32
      %c100_i32 = arith.constant 100 : i32
      %c1000_i32 = arith.constant 1000 : i32
      %c128_i64 = arith.constant 128 : i64

      // Compute distinct payload word: (rank + 1) * 1000 + launch_gen * 100 + tid
      %rank_p1 = arith.addi %rank, %c1_i32 : i32
      %t_rank = arith.muli %rank_p1, %c1000_i32 : i32
      %t_gen = arith.muli %launch_gen, %c100_i32 : i32
      %t_sum0 = arith.addi %t_rank, %t_gen : i32
      %my_val = arith.addi %t_sum0, %tid_i32 : i32
      memref.store %my_val, %local_payload[%tid] : memref<64xi32>

      // Intra-CTA settle (convergent gpu.barrier -> bar.sync 0)
      gpu.barrier

      // Phase 1: system-scope release/acquire on signal channel 0 (offset 0)
      %is_t0 = arith.cmpi eq, %tid, %c0_idx : index
      %ep_ready = arith.addi %epoch_base, %c1_i32 : i32
      %lsig_idx = memref.extract_aligned_pointer_as_index %local_sig : memref<64xi32> -> index
      %lsig_i64 = arith.index_cast %lsig_idx : index to i64
      %lsig_ch0 = llvm.inttoptr %lsig_i64 : i64 to !llvm.ptr<1>
      %psig_idx = memref.extract_aligned_pointer_as_index %peer_sig : memref<64xi32> -> index
      %psig_i64 = arith.index_cast %psig_idx : index to i64
      %psig_ch0 = llvm.inttoptr %psig_i64 : i64 to !llvm.ptr<1>

      scf.if %is_t0 {
        llvm.inline_asm has_side_effects "fence.acq_rel.sys;", "~{memory}" : () -> ()
        llvm.inline_asm has_side_effects "st.release.sys.global.u32 [$0], $1;", "l,r,~{memory}" %lsig_ch0, %ep_ready : (!llvm.ptr<1>, i32) -> ()
        llvm.inline_asm has_side_effects "{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_W1: ld.acquire.sys.global.u32 %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_W1; }", "l,r,~{memory}" %psig_ch0, %ep_ready : (!llvm.ptr<1>, i32) -> ()
      }

      gpu.barrier

      // Read peer payload over NVLink P2P and store local + peer into out_buf[launch_gen * 64 + tid]
      %peer_val = memref.load %peer_payload[%tid] : memref<64xi32>
      %combined = arith.addi %my_val, %peer_val : i32
      %out_base = arith.muli %launch_gen, %c64_i32 : i32
      %out_i32 = arith.addi %out_base, %tid_i32 : i32
      %out_idx = arith.index_cast %out_i32 : i32 to index
      memref.store %combined, %out_buf[%out_idx] : memref<1024xi32>

      gpu.barrier

      // Phase 2: signal channel 1 (offset 128B) so peer knows we finished reading before next launch
      %ep_done = arith.addi %epoch_base, %c2_i32 : i32
      %lsig_ch1_i64 = arith.addi %lsig_i64, %c128_i64 : i64
      %lsig_ch1 = llvm.inttoptr %lsig_ch1_i64 : i64 to !llvm.ptr<1>
      %psig_ch1_i64 = arith.addi %psig_i64, %c128_i64 : i64
      %psig_ch1 = llvm.inttoptr %psig_ch1_i64 : i64 to !llvm.ptr<1>

      scf.if %is_t0 {
        llvm.inline_asm has_side_effects "st.release.sys.global.u32 [$0], $1;", "l,r,~{memory}" %lsig_ch1, %ep_done : (!llvm.ptr<1>, i32) -> ()
        llvm.inline_asm has_side_effects "{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_W2: ld.acquire.sys.global.u32 %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_W2; }", "l,r,~{memory}" %psig_ch1, %ep_done : (!llvm.ptr<1>, i32) -> ()
      }

      gpu.return
    }
  }
}
"""

SYS_MESSAGE_PASSING_BINDING: dict[str, Any] = {
    "entry_point": "mgpu_sys_exchange",
    "argument_abi": [
        "pointer",
        "pointer",
        "pointer",
        "pointer",
        "pointer",
        "i32",
        "i32",
        "i32",
    ],
    "grid_dim": [1, 1, 1],
    "block_dim": [64, 1, 1],
    "dynamic_smem_bytes": 0,
    "cooperative": False,
}

# Cooperative variant with trailing %kgrid_counter: memref<1xi32> (GridBarrier.v ABI)
SYS_COOP_MLIR = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @mgpu_sys_coop(
        %local_sig: memref<32xi32>,
        %peer_sig: memref<32xi32>,
        %out_buf: memref<1xi32>,
        %epoch: i32,
        %kgrid_counter: memref<1xi32>) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 32, 1, 1>} {
      %tid = gpu.thread_id x
      %c0 = arith.constant 0 : index
      %is_t0 = arith.cmpi eq, %tid, %c0 : index

      // Touch kgrid_counter with GPU-scope release atomic + verify it was zeroed pre-launch
      %cnt_i = memref.extract_aligned_pointer_as_index %kgrid_counter : memref<1xi32> -> index
      %cnt_q = arith.index_cast %cnt_i : index to i64
      %cnt_p = llvm.inttoptr %cnt_q : i64 to !llvm.ptr<1>
      %lsig_i = memref.extract_aligned_pointer_as_index %local_sig : memref<32xi32> -> index
      %lsig_q = arith.index_cast %lsig_i : index to i64
      %lsig_p = llvm.inttoptr %lsig_q : i64 to !llvm.ptr<1>
      %psig_i = memref.extract_aligned_pointer_as_index %peer_sig : memref<32xi32> -> index
      %psig_q = arith.index_cast %psig_i : index to i64
      %psig_p = llvm.inttoptr %psig_q : i64 to !llvm.ptr<1>

      scf.if %is_t0 {
        %prev = llvm.inline_asm has_side_effects "atom.add.release.gpu.global.u32 $0, [$1], 1;", "=r,l,~{memory}" %cnt_p : (!llvm.ptr<1>) -> i32
        llvm.inline_asm has_side_effects "fence.acq_rel.sys;", "~{memory}" : () -> ()
        llvm.inline_asm has_side_effects "st.release.sys.global.u32 [$0], $1;", "l,r,~{memory}" %lsig_p, %epoch : (!llvm.ptr<1>, i32) -> ()
        llvm.inline_asm has_side_effects "{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WC: ld.acquire.sys.global.u32 %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WC; }", "l,r,~{memory}" %psig_p, %epoch : (!llvm.ptr<1>, i32) -> ()
        // Store (prev + epoch): if kgrid_counter was properly zeroed, prev == 0 so out_buf[0] == epoch
        %res = arith.addi %prev, %epoch : i32
        memref.store %res, %out_buf[%c0] : memref<1xi32>
      }
      gpu.return
    }
  }
}
"""

SYS_COOP_BINDING: dict[str, Any] = {
    "entry_point": "mgpu_sys_coop",
    "argument_abi": ["pointer", "pointer", "pointer", "i32"],
    "grid_dim": [1, 1, 1],
    "block_dim": [32, 1, 1],
    "dynamic_smem_bytes": 0,
    "cooperative": True,
}

PROHIBITED_FTZ_MLIR = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @bad_ftz(%src: memref<1xf32>, %dst: memref<1xf32>) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 32, 1, 1>} {
      %c0 = arith.constant 0 : index
      %x = memref.load %src[%c0] : memref<1xf32>
      %y = llvm.inline_asm has_side_effects "add.rn.ftz.f32 $0, $1, $1;", "=f,f" %x : (f32) -> f32
      memref.store %y, %dst[%c0] : memref<1xf32>
      gpu.return
    }
  }
}
"""

PROHIBITED_APPROX_MLIR = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @bad_approx(%src: memref<1xf32>, %dst: memref<1xf32>) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 32, 1, 1>} {
      %c0 = arith.constant 0 : index
      %x = memref.load %src[%c0] : memref<1xf32>
      %y = llvm.inline_asm has_side_effects "rcp.approx.f32 $0, $1;", "=f,f" %x : (f32) -> f32
      memref.store %y, %dst[%c0] : memref<1xf32>
      gpu.return
    }
  }
}
"""


# ---------------------------------------------------------------------------
# 1. Unit tests for runtime/backend/multigpu_build.py
# ---------------------------------------------------------------------------


def test_build_multigpu_emission_sys_kernel_and_sass_audit(tmp_path: Path):
    prov = {
        "schema": "kcert.multigpu-core-emission/v1",
        "compiler_executable_sha256": "a" * 64,
        "emission_sha256": sha256(SYS_MESSAGE_PASSING_MLIR),
        "protocol_verified": True,
    }
    receipt = build_multigpu_emission(
        SYS_MESSAGE_PASSING_MLIR,
        tmp_path / "sys_exchange",
        binding=SYS_MESSAGE_PASSING_BINDING,
        compiler_provenance=prov,
        profile="a100@v0",
        disassemble=True,
    )

    assert receipt["schema"] == BUILD_SCHEMA
    assert receipt["profile"] == "a100@v0"
    assert len(receipt["receipt_sha256"]) == 64
    receipt_path = Path(receipt["receipt_path"])
    assert receipt_path.is_file()

    # Verify build.json integrity on disk
    verified = verify_multigpu_receipt(receipt_path)
    assert verified["receipt_sha256"] == receipt["receipt_sha256"]

    # Check resources parsed from cuobjdump -res-usage
    res = receipt["resources"]
    assert res["reg_count"] > 0
    assert res["stack_bytes"] == 0
    assert res["local_bytes"] == 0
    assert res["static_smem_bytes"] == 0

    # Check SASS collective hygiene audit detects system-scope memory ordering ops
    sass = receipt["sass_audit"]
    assert sass is not None
    assert sass["has_sys_scope_ops"] is True
    assert sass["MEMBAR.ALL.SYS"] >= 1
    assert sass["STG.E.STRONG.SYS"] >= 2
    assert sass["LDG.E.STRONG.SYS"] >= 2
    assert sass["BAR.SYNC"] >= 3
    assert sass["FFMA"] == 0

    # Check emitted cubin & sass artifacts exist and match recorded hashes
    for key in ("compiler_emission", "parsed", "nvvm", "assembly_container", "ptx", "cubin", "inspection", "sass"):
        info = receipt["files"][key]
        p = Path(info["path"])
        assert p.is_file()
        assert sha256(p.read_bytes()) == info["sha256"]


def test_build_multigpu_emission_rejects_prohibited_ftz_and_approx(tmp_path: Path):
    base_prov = {
        "schema": "kcert.multigpu-core-emission/v1",
        "compiler_executable_sha256": "b" * 64,
    }

    with pytest.raises(ValueError, match="prohibited numerical modifier"):
        build_multigpu_emission(
            PROHIBITED_FTZ_MLIR,
            tmp_path / "bad_ftz",
            binding={
                "entry_point": "bad_ftz",
                "argument_abi": ["pointer", "pointer"],
                "grid_dim": [1, 1, 1],
                "block_dim": [32, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": False,
            },
            compiler_provenance={**base_prov, "emission_sha256": sha256(PROHIBITED_FTZ_MLIR)},
            profile="a100@v0",
        )

    with pytest.raises(ValueError, match="prohibited numerical modifier"):
        build_multigpu_emission(
            PROHIBITED_APPROX_MLIR,
            tmp_path / "bad_approx",
            binding={
                "entry_point": "bad_approx",
                "argument_abi": ["pointer", "pointer"],
                "grid_dim": [1, 1, 1],
                "block_dim": [32, 1, 1],
                "dynamic_smem_bytes": 0,
                "cooperative": False,
            },
            compiler_provenance={**base_prov, "emission_sha256": sha256(PROHIBITED_APPROX_MLIR)},
            profile="a100@v0",
        )


def test_invoke_and_compile_certified_multigpu_core(tmp_path: Path):
    # Create a mock executable mimicking outputs/public/multigpu_core
    mock_core = tmp_path / "mock_multigpu_core.py"
    mock_core.write_text(
        f"#!{sys.executable}\n"
        "import json, sys\n"
        "mode = sys.argv[1]\n"
        f"mlir = {SYS_MESSAGE_PASSING_MLIR.decode('utf-8')!r}\n"
        f"binding = {SYS_MESSAGE_PASSING_BINDING!r}\n"
        "if mode == 'certified':\n"
        "    print(json.dumps({'status': 'certified', 'protocol_verified': True, 'mlir': mlir, 'binding': binding}))\n"
        "elif mode == 'unverified':\n"
        "    print(json.dumps({'status': 'certified', 'protocol_verified': False, 'mlir': mlir, 'binding': binding}))\n"
        "else:\n"
        "    print(json.dumps({'status': 'rejected', 'protocol_verified': False, 'reason': 'bad scope'}))\n"
    )
    mock_core.chmod(mock_core.stat().st_mode | stat.S_IXUSR)

    # Certified path succeeds end-to-end
    res = compile_certified_multigpu_kernel(
        mock_core, ["certified"], tmp_path / "from_core", profile="a100@v0", disassemble=True
    )
    assert res["schema"] == BUILD_SCHEMA
    assert Path(res["cubin_path"]).is_file()
    assert res["compiler_provenance"]["protocol_verified"] is True
    assert res["compiler_provenance"]["compiler_executable_sha256"] == sha256(mock_core.read_bytes())

    # Unverified protocol must be rejected
    with pytest.raises(RuntimeError, match="protocol verification"):
        invoke_multigpu_core(mock_core, ["unverified"])

    # Non-certified status must be rejected
    with pytest.raises(RuntimeError, match="did not certify"):
        invoke_multigpu_core(mock_core, ["rejected"])


def test_audit_sass_collective_hygiene_parser():
    sample_sass = """
        /*0010*/                   MEMBAR.ALL.SYS ;                                      /* 0x0 */
        /*0020*/                   STG.E.STRONG.SYS [R2.64], R4 ;                        /* 0x0 */
        /*0030*/                   LDG.E.STRONG.SYS R5, [R6.64] ;                        /* 0x0 */
        /*0040*/              @P0  BRA 0x30 ;                                            /* 0x0 */
        /*0050*/                   BAR.SYNC 0x0 ;                                        /* 0x0 */
        /*0060*/                   MEMBAR.ALL.GPU ;                                      /* 0x0 */
        /*0070*/                   FFMA R7, R8, R9, R10 ;                                /* 0x0 */
    """
    audit = audit_sass_collective_hygiene(sample_sass)
    assert audit["MEMBAR.ALL.SYS"] == 1
    assert audit["STG.E.STRONG.SYS"] == 1
    assert audit["LDG.E.STRONG.SYS"] == 1
    assert audit["MEMBAR.ALL.GPU"] == 1
    assert audit["BAR.SYNC"] == 1
    assert audit["FFMA"] == 1
    assert audit["has_sys_scope_ops"] is True
    assert audit["total_instructions"] == 7


# ---------------------------------------------------------------------------
# 2. Unit tests for CollectiveFloatBounds numerical envelope helpers
# ---------------------------------------------------------------------------


def test_collective_float_bounds_constants_and_gamma():
    assert U_F32 == 2.0 ** -24
    assert ETA_F32 == 2.0 ** -149
    assert FTZ_F32 == 2.0 ** -126
    assert ETA_F32 < FTZ_F32 < U_F32

    assert gamma_f32(0) == 0.0
    assert math.isclose(gamma_f32(1), U_F32 / (1.0 - U_F32), rel_tol=0.0, abs_tol=1e-30)
    assert math.isclose(gamma_f32(7), (7 * U_F32) / (1.0 - 7 * U_F32), rel_tol=0.0, abs_tol=1e-30)
    assert gamma_f32(1) < gamma_f32(7) < gamma_f32(128)

    with pytest.raises(ValueError):
        gamma_f32(-1)
    with pytest.raises(ValueError):
        gamma_f32(1 << 24)


def test_atomic_and_tree_f32_envelopes():
    S = 123.5
    n = 7
    expected = gamma_f32(n) * S + (n / (1.0 - n * U_F32)) * ETA_F32
    assert atomic_f32_envelope(n, S) == expected
    assert tree_f32_envelope(n, n, S, ftz=False) == expected

    # Balanced binary tree for W=8 has depth 3 < linear depth 7 -> tighter bound!
    tree_bound = tree_f32_envelope(3, 7, S, ftz=False)
    assert tree_bound < atomic_f32_envelope(7, S)

    # FTZ mode strictly relaxes underflow allowance vs gradual underflow (subnormal regime)
    assert tree_f32_envelope(3, 7, 0.0, ftz=True) > tree_f32_envelope(3, 7, 0.0, ftz=False)
    assert tree_f32_envelope(3, 7, S, ftz=True) >= tree_bound

    with pytest.raises(ValueError):
        atomic_f32_envelope(-1, 1.0)
    with pytest.raises(ValueError):
        atomic_f32_envelope(2, -0.1)


def test_gemm_collective_error_bound_exact_composition():
    W = 2
    K = 1024
    max_abs_dot = 256.0
    max_abs_sum = 512.0

    bound = gemm_collective_error_bound(W, K, max_abs_dot, max_abs_sum)
    expected_eps_local = gamma_f32(K) * max_abs_dot + (K / (1.0 - K * U_F32)) * ETA_F32
    expected_eps_coll = gamma_f32(W - 1)
    expected_delta = ((W - 1) / (1.0 - (W - 1) * U_F32)) * ETA_F32
    expected_total = (
        (1.0 + expected_eps_coll) * (W * expected_eps_local)
        + expected_eps_coll * max_abs_sum
        + expected_delta
    )

    assert math.isclose(bound["eps_local"], expected_eps_local, rel_tol=0.0, abs_tol=1e-30)
    assert math.isclose(bound["eps_coll"], expected_eps_coll, rel_tol=0.0, abs_tol=1e-30)
    assert math.isclose(bound["delta"], expected_delta, rel_tol=0.0, abs_tol=1e-30)
    assert math.isclose(bound["total_error_bound"], expected_total, rel_tol=0.0, abs_tol=1e-30)
    assert bound["envelope"] == bound["total_error_bound"]

    # Tree depth override (e.g. W=8 balanced binary tree depth=3 vs ring depth=7)
    ring_w8 = gemm_collective_error_bound(8, 256, 64.0, 512.0)
    tree_w8 = gemm_collective_error_bound(8, 256, 64.0, 512.0, tree_depth=3)
    assert tree_w8["total_error_bound"] < ring_w8["total_error_bound"]

    # FTZ flag strictly raises underflow terms (delta and zero-magnitude total bound)
    ftz_bound = gemm_collective_error_bound(W, K, max_abs_dot, max_abs_sum, ftz=True)
    assert ftz_bound["delta"] > bound["delta"]
    assert ftz_bound["total_error_bound"] >= bound["total_error_bound"]
    ftz_subnormal = gemm_collective_error_bound(W, K, 0.0, 0.0, ftz=True)
    grad_subnormal = gemm_collective_error_bound(W, K, 0.0, 0.0, ftz=False)
    assert ftz_subnormal["total_error_bound"] > grad_subnormal["total_error_bound"]

    with pytest.raises(ValueError):
        gemm_collective_error_bound(0, 16, 1.0, 1.0)


# ---------------------------------------------------------------------------
# 3. Live 2x A100 NV12 hardware execution tests for MultiGpuTorchContext
# ---------------------------------------------------------------------------


def _require_2_gpus():
    try:
        cuda = load_cuda_driver()
        count = query_device_count(cuda)
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")
    if count < 2:
        pytest.skip(f"Need >= 2 GPUs for live NVLink execution test, found {count}")


def test_live_2x_a100_nv12_16_back_to_back_launches_zero_host_sync(tmp_path: Path):
    """Compile .sys message-passing MLIR -> cubin, run 16 back-to-back NVLink launches
    across GPU 0 <-> GPU 1 using SignalEpochManager with ZERO host sync & ZERO signal reset.
    """
    _require_2_gpus()
    import torch

    receipt = build_multigpu_emission(
        SYS_MESSAGE_PASSING_MLIR,
        tmp_path / "live_sys_exchange",
        binding=SYS_MESSAGE_PASSING_BINDING,
        compiler_provenance={
            "schema": "kcert.multigpu-core-emission/v1",
            "compiler_executable_sha256": "c" * 64,
            "emission_sha256": sha256(SYS_MESSAGE_PASSING_MLIR),
            "protocol_verified": True,
        },
        profile="a100@v0",
        disassemble=True,
    )
    assert receipt["sass_audit"]["MEMBAR.ALL.SYS"] >= 1
    assert receipt["sass_audit"]["STG.E.STRONG.SYS"] >= 2
    assert receipt["sass_audit"]["LDG.E.STRONG.SYS"] >= 2

    cubin_path = Path(receipt["files"]["cubin"]["path"])
    cubin_sha = receipt["files"]["cubin"]["sha256"]

    num_launches = 16
    threads = 64
    max_ep_per_launch = 2  # ep_ready (+1) and ep_done (+2)

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        assert ctx.topology["p2p_access"] == {(0, 1): 1, (1, 0): 1}
        assert ctx.topology["native_atomics"] == {(0, 1): 1, (1, 0): 1}

        loaded = ctx.load_cubin(cubin_path, "mgpu_sys_exchange", expected_sha256=cubin_sha)
        ws = ctx.allocate_workspace(
            buf_bytes=threads * 4,
            num_signal_channels=2,
            max_ep_per_launch=max_ep_per_launch,
            cooperative=False,
        )
        # Verify signal buffers and grid counters are 128-byte aligned
        for ptr in ws.signal_ptrs:
            assert ptr % SIGNAL_ALIGNMENT == 0
        for ptr in ws.grid_counter_ptrs:
            assert ptr % SIGNAL_ALIGNMENT == 0
        # Verify device pointer tables contain exact payload/signal addresses
        for d in (0, 1):
            assert ws.peer_buf_ptrs_dev[d].tolist() == list(ws.payload_ptrs)
            assert ws.sig_buf_ptrs_dev[d].tolist() == list(ws.signal_ptrs)

        out_bufs = [
            torch.full((num_launches * threads,), -1, dtype=torch.int32, device=f"cuda:{d}")
            for d in (0, 1)
        ]

        # Enqueue 16 back-to-back launches with ZERO host sync and ZERO signal buffer reset!
        for expected_gen in range(num_launches):
            launch_gen, epoch_base = ws.prepare_epoch()
            assert launch_gen == expected_gen
            assert epoch_base == expected_gen * max_ep_per_launch

            args_per_rank = [
                [
                    ("pointer", ws.payload_ptrs[r]),
                    ("pointer", ws.payload_ptrs[1 - r]),
                    ("pointer", ws.signal_ptrs[r]),
                    ("pointer", ws.signal_ptrs[1 - r]),
                    ("pointer", out_bufs[r].data_ptr()),
                    ("i32", r),
                    ("i32", launch_gen),
                    ("i32", epoch_base),
                ]
                for r in (0, 1)
            ]
            ctx.launch_kernel(
                loaded,
                receipt["binding"],
                args_per_rank,
                workspace=ws,
                synchronize=False,
            )
            ws.commit_epoch()

        assert ws.epoch_manager.launch_gen == num_launches

        # Single host sync after all 16 launches (under LaunchWatchdog)
        ctx.synchronize(watchdog_seconds=15.0)

        # Verify exact output on BOTH GPUs across all 16 launches x 64 threads = 1024 words!
        expected = torch.empty((num_launches * threads,), dtype=torch.int32)
        for k in range(num_launches):
            for t in range(threads):
                v0 = 1000 + k * 100 + t
                v1 = 2000 + k * 100 + t
                expected[k * threads + t] = v0 + v1

        for r in (0, 1):
            actual = out_bufs[r].cpu()
            assert torch.equal(actual, expected), (
                f"GPU {r} output mismatch: first diff at {(actual != expected).nonzero()[:5]}"
            )
            # Signal buffer channel 0 (index 0) == 15*2 + 1 = 31; channel 1 (index 32) == 15*2 + 2 = 32
            sig_cpu = ws.signal_bufs[r].cpu()
            assert int(sig_cpu[0]) == (num_launches - 1) * max_ep_per_launch + 1
            assert int(sig_cpu[SIGNAL_ALIGNMENT // 4]) == num_launches * max_ep_per_launch

        # Also test explicit host-synced epoch reset and re-launch at gen 0
        ws.reset_epochs(ctx)
        assert ws.epoch_manager.launch_gen == 0
        for r in (0, 1):
            assert int(ws.signal_bufs[r].cpu()[0]) == 0
            assert int(ws.signal_bufs[r].cpu()[SIGNAL_ALIGNMENT // 4]) == 0

        loaded.unload()
        assert loaded.unloaded is True


def test_live_2x_a100_nv12_cooperative_launch_with_auto_kgrid_counter_zeroing(tmp_path: Path):
    """Verify cooperative cuLaunchCooperativeKernel + automatic kgrid_counter zeroing on 2x A100."""
    _require_2_gpus()
    import torch

    receipt = build_multigpu_emission(
        SYS_COOP_MLIR,
        tmp_path / "live_sys_coop",
        binding=SYS_COOP_BINDING,
        compiler_provenance={
            "schema": "kcert.multigpu-core-emission/v1",
            "compiler_executable_sha256": "d" * 64,
            "emission_sha256": sha256(SYS_COOP_MLIR),
            "protocol_verified": True,
        },
        profile="a100@v0",
        disassemble=True,
    )
    cubin_path = Path(receipt["files"]["cubin"]["path"])

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(cubin_path, "mgpu_sys_coop")
        ws = ctx.allocate_workspace(
            buf_bytes=256,
            num_signal_channels=1,
            max_ep_per_launch=1,
            cooperative=True,
        )
        out_bufs = [torch.zeros(1, dtype=torch.int32, device=f"cuda:{d}") for d in (0, 1)]

        # Run 4 back-to-back cooperative launches: if kgrid_counter were NOT zeroed before each
        # launch, atom.add.release.gpu would return prev=1,2,3 instead of prev=0!
        for k in range(4):
            _, epoch_base = ws.prepare_epoch()
            ep = epoch_base + 1
            args_per_rank = [
                [
                    ("pointer", ws.signal_ptrs[r]),
                    ("pointer", ws.signal_ptrs[1 - r]),
                    ("pointer", out_bufs[r].data_ptr()),
                    ("i32", ep),
                ]
                for r in (0, 1)
            ]
            ctx.launch_kernel(
                loaded,
                receipt["binding"],
                args_per_rank,
                workspace=ws,
                synchronize=False,
            )
            ws.commit_epoch()

        ctx.synchronize(watchdog_seconds=15.0)
        for r in (0, 1):
            # Final launch had ep=4 and prev=0 (proving kgrid_counter was zeroed!) -> out == 4
            assert int(out_bufs[r].cpu()[0]) == 4
            # Counter was incremented by 1 on launch 3 -> value is now 1
            assert int(ws.grid_counters[r].cpu()[0]) == 1

        # Verify oversized cooperative grid is rejected before launch
        bad_binding = {**receipt["binding"], "grid_dim": [100000, 1, 1]}
        with pytest.raises(MultiGpuPlanRejected, match="exceeds"):
            ctx.launch_kernel(
                loaded,
                bad_binding,
                [
                    [
                        ("pointer", ws.signal_ptrs[r]),
                        ("pointer", ws.signal_ptrs[1 - r]),
                        ("pointer", out_bufs[r].data_ptr()),
                        ("i32", 99),
                    ]
                    for r in (0, 1)
                ],
                workspace=ws,
            )
