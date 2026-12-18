"""End-to-end tests for General MLIR Front-End Intake of ExtendedSourceIR:
1. IEEE 754 binary64 (f64) elementwise (addf/subf/mulf/divf/sqrt/cmpf+select) & dot product.
2. Bounded scf.while with explicit positive kcert.variant_bound.
3. Phase-separated memref.atomic_rmw (addf, addi, maxs, mins).
4. Indirect/varlen cu_seqlens ragged sequence gather + per-sequence reduction.

Verifies for all 4 families:
- Real MLIR parsing -> source_core admission (`admit-extended`) -> proved emission (`emit-extended`)
  with deterministic replay receipt.
- Lowering via mlir-opt -> PTX -> ptxas (-arch=sm_80 -O3 --fmad=false AND -arch=sm_90a -O3 --fmad=false)
  with 0 warnings / 0 C7515.
- Live A100 GPU execution matching exact/tight FP64 CPU reference.
- Negative controls: missing/non-positive variant_bound, non-monotone/OOB/bad-start cu_seqlens,
  unknown target arch, unsupported atomic op, and unseparated atomic phase.
"""
from __future__ import annotations

import ctypes
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import numpy as np

from kcert import ExtendedAdmissionResult, Rejected, admit_extended_mlir
from kcert.session import DEFAULT_CORE
from runtime import profiles
from runtime.backend.mlir_nvvm import extract_ptx, profile_lowering_pipeline


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    return Path(env) if env else DEFAULT_CORE


def _has_a100_gpu() -> bool:
    try:
        import torch

        if not torch.cuda.is_available():
            return False
        major, _ = torch.cuda.get_device_capability(0)
        return major >= 8
    except Exception:
        return False


def _compile_mlir_to_ptx_and_cubin(
    mlir_bytes: bytes,
    *,
    target: str = "a100@v0",
) -> tuple[str, bytes, str]:
    """Lower MLIR -> PTX -> cubin via mlir-opt + ptxas -O3 --fmad=false."""
    mlir_opt = shutil.which("mlir-opt")
    ptxas = shutil.which("ptxas") or "/usr/local/cuda/bin/ptxas"
    assert mlir_opt is not None, "mlir-opt must be on PATH"
    sm_target = profiles.profile(target)["sm_target"]
    pipeline = profile_lowering_pipeline(target)

    with tempfile.TemporaryDirectory() as tmp:
        mlir_path = Path(tmp) / "kernel.mlir"
        mlir_path.write_bytes(mlir_bytes)
        p1 = subprocess.run(
            [mlir_opt, str(mlir_path), f"--pass-pipeline={pipeline}"],
            capture_output=True,
            text=True,
        )
        if p1.returncode != 0:
            raise AssertionError(
                f"mlir-opt lowering failed ({target}):\n{p1.stderr}\n--- MLIR ---\n"
                + mlir_bytes.decode("utf-8", errors="replace")
            )
        p2 = subprocess.run(
            [mlir_opt, "--gpu-module-to-binary=format=isa"],
            input=p1.stdout,
            capture_output=True,
            text=True,
        )
        if p2.returncode != 0:
            raise AssertionError(f"mlir-opt --gpu-module-to-binary failed ({target}):\n{p2.stderr}")
        ptx_bytes = extract_ptx(p2.stdout)
        ptx_path = Path(tmp) / "kernel.ptx"
        cubin_path = Path(tmp) / "kernel.cubin"
        ptx_path.write_bytes(ptx_bytes)
        p3 = subprocess.run(
            [ptxas, f"-arch={sm_target}", "-O3", "--fmad=false", "-o", str(cubin_path), str(ptx_path)],
            capture_output=True,
            text=True,
        )
        if p3.returncode != 0:
            raise AssertionError(
                f"ptxas failed ({sm_target}):\n{p3.stderr}\n--- PTX ---\n"
                + ptx_bytes.decode("utf-8", errors="replace")
            )
        return ptx_bytes.decode("utf-8"), cubin_path.read_bytes(), p3.stderr


def _launch_cubin(
    cubin_bytes: bytes,
    entry_point: str,
    grid: tuple[int, int, int],
    block: tuple[int, int, int],
    tensor_args: list,
) -> None:
    """Launch a raw cubin kernel on the active PyTorch CUDA context via CUDA Driver API."""
    import torch

    torch.cuda.init()
    _ = torch.empty(1, device="cuda")
    cuda = ctypes.CDLL("libcuda.so.1")
    mod = ctypes.c_void_p()
    err = cuda.cuModuleLoadData(ctypes.byref(mod), ctypes.c_char_p(cubin_bytes))
    assert err == 0, f"cuModuleLoadData failed: {err}"
    try:
        func = ctypes.c_void_p()
        err = cuda.cuModuleGetFunction(ctypes.byref(func), mod, entry_point.encode("ascii"))
        assert err == 0, f"cuModuleGetFunction({entry_point}) failed: {err}"
        ptrs = [ctypes.c_void_p(int(t.data_ptr())) for t in tensor_args]
        arg_arr = (ctypes.c_void_p * len(ptrs))(*(ctypes.addressof(p) for p in ptrs))
        err = cuda.cuLaunchKernel(
            func,
            ctypes.c_uint(grid[0]),
            ctypes.c_uint(grid[1]),
            ctypes.c_uint(grid[2]),
            ctypes.c_uint(block[0]),
            ctypes.c_uint(block[1]),
            ctypes.c_uint(block[2]),
            ctypes.c_uint(0),
            ctypes.c_void_p(0),
            arg_arr,
            ctypes.c_void_p(0),
        )
        assert err == 0, f"cuLaunchKernel failed: {err}"
        torch.cuda.synchronize()
    finally:
        cuda.cuModuleUnload(mod)


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class ExtendedSourceIntakeTests(unittest.TestCase):
    def _assert_clean_both_targets(
        self,
        mlir_src: str,
        *,
        cu_seqlens: list[int] | None = None,
        block: int = 64,
    ) -> tuple[ExtendedAdmissionResult, bytes]:
        """Admit & emit on both a100@v0 (sm_80) and h100@v0 (sm_90a), verifying 0 ptxas warnings."""
        exe = _core_exe()
        res_a100 = admit_extended_mlir(
            mlir_src, target="a100@v0", cu_seqlens=cu_seqlens, block=block, executable=exe
        )
        # Replay determinism check
        res_a100_replay = admit_extended_mlir(
            mlir_src, target="a100@v0", cu_seqlens=cu_seqlens, block=block, executable=exe
        )
        self.assertEqual(
            res_a100.replay_receipt["replay_identity"],
            res_a100_replay.replay_receipt["replay_identity"],
        )

        _, cubin_a100, stderr_a100 = _compile_mlir_to_ptx_and_cubin(res_a100.mlir, target="a100@v0")
        self.assertEqual(stderr_a100.strip(), "", f"sm_80 ptxas warnings: {stderr_a100}")
        self.assertNotIn("C7515", stderr_a100)

        res_h100 = admit_extended_mlir(
            mlir_src, target="h100@v0", cu_seqlens=cu_seqlens, block=block, executable=exe
        )
        _, _, stderr_h100 = _compile_mlir_to_ptx_and_cubin(res_h100.mlir, target="h100@v0")
        self.assertEqual(stderr_h100.strip(), "", f"sm_90a ptxas warnings: {stderr_h100}")
        self.assertNotIn("C7515", stderr_h100)

        return res_a100, cubin_a100

    # ------------------------------------------------------------------
    # 1. f64 elementwise & ordered dot product
    # ------------------------------------------------------------------
    def test_f64_elementwise_ops_sm80_sm90a_and_live_a100(self) -> None:
        n = 128
        cases = [
            ("addf", "arith.addf %va, %vb : f64", lambda a, b: a + b),
            ("subf", "arith.subf %va, %vb : f64", lambda a, b: a - b),
            ("mulf", "arith.mulf %va, %vb : f64", lambda a, b: a * b),
            ("divf", "arith.divf %va, %vb : f64", lambda a, b: a / b),
            ("sqrt", "math.sqrt %va : f64", lambda a, b: np.sqrt(a)),
        ]
        rng = np.random.default_rng(101)
        a_np = np.abs(rng.standard_normal(n)).astype(np.float64) + 0.5
        b_np = np.abs(rng.standard_normal(n)).astype(np.float64) + 0.25

        for op_name, expr, ref_fn in cases:
            with self.subTest(f64_op=op_name):
                mlir = f"""\
module {{
  func.func @f64_{op_name}(%a: memref<{n}xf64>, %b: memref<{n}xf64>, %out: memref<{n}xf64>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %va = memref.load %a[%i] : memref<{n}xf64>
      %vb = memref.load %b[%i] : memref<{n}xf64>
      %r = {expr}
      memref.store %r, %out[%i] : memref<{n}xf64>
    }}
    return
  }}
}}
"""
                res, cubin = self._assert_clean_both_targets(mlir)
                self.assertEqual(res.family, "f64")
                self.assertEqual(
                    res.assurance["theorem"],
                    "Kcert.Core.ExtendedSourceEmission.emit_ext_f64_proved_sound",
                )
                if _has_a100_gpu():
                    import torch

                    t_a = torch.from_numpy(a_np).cuda()
                    t_b = torch.from_numpy(b_np).cuda()
                    t_out = torch.empty(n, dtype=torch.float64, device="cuda")
                    _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_a, t_b, t_out])
                    ref = ref_fn(a_np, b_np)
                    np.testing.assert_allclose(t_out.cpu().numpy(), ref, rtol=1e-14, atol=1e-14)

    def test_f64_cmpf_ogt_select_sm80_sm90a_and_live_a100(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @f64_max(%a: memref<{n}xf64>, %b: memref<{n}xf64>, %out: memref<{n}xf64>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %va = memref.load %a[%i] : memref<{n}xf64>
      %vb = memref.load %b[%i] : memref<{n}xf64>
      %cmp = arith.cmpf ogt, %va, %vb : f64
      %r = arith.select %cmp, %va, %vb : f64
      memref.store %r, %out[%i] : memref<{n}xf64>
    }}
    return
  }}
}}
"""
        res, cubin = self._assert_clean_both_targets(mlir)
        self.assertEqual(res.family, "f64")
        self.assertEqual(res.descriptor["params"]["op"], "select")
        if _has_a100_gpu():
            import torch

            rng = np.random.default_rng(155)
            a_np = rng.standard_normal(n).astype(np.float64)
            b_np = rng.standard_normal(n).astype(np.float64)
            ref = np.where(a_np > b_np, a_np, b_np)
            t_a = torch.from_numpy(a_np).cuda()
            t_b = torch.from_numpy(b_np).cuda()
            t_out = torch.empty(n, dtype=torch.float64, device="cuda")
            _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_a, t_b, t_out])
            np.testing.assert_array_equal(t_out.cpu().numpy(), ref)

    def test_f64_dot_sm80_sm90a_and_live_a100(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @f64_dot(%a: memref<{n}xf64>, %b: memref<{n}xf64>, %out: memref<1xf64>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %z = arith.constant 0.0 : f64
    %sum = scf.for %i = %c0 to %cN step %c1 iter_args(%acc = %z) -> (f64) {{
      %va = memref.load %a[%i] : memref<{n}xf64>
      %vb = memref.load %b[%i] : memref<{n}xf64>
      %p = arith.mulf %va, %vb : f64
      %next = arith.addf %acc, %p : f64
      scf.yield %next : f64
    }}
    memref.store %sum, %out[%c0] : memref<1xf64>
    return
  }}
}}
"""
        res, cubin = self._assert_clean_both_targets(mlir, block=32)
        self.assertEqual(res.family, "f64")
        self.assertEqual(res.descriptor["params"]["kind"], "dot")
        if _has_a100_gpu():
            import torch

            rng = np.random.default_rng(202)
            a_np = rng.standard_normal(n).astype(np.float64)
            b_np = rng.standard_normal(n).astype(np.float64)
            ref = 0.0
            for av, bv in zip(a_np, b_np):
                ref = float(ref) + float(av) * float(bv)
            t_a = torch.from_numpy(a_np).cuda()
            t_b = torch.from_numpy(b_np).cuda()
            t_out = torch.zeros(1, dtype=torch.float64, device="cuda")
            _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_a, t_b, t_out])
            self.assertAlmostEqual(float(t_out.cpu().item()), ref, places=12)

    # ------------------------------------------------------------------
    # 2. Bounded scf.while
    # ------------------------------------------------------------------
    def test_bounded_while_sm80_sm90a_and_live_a100(self) -> None:
        n = 128
        max_iters = 25
        step_dec = 2
        mlir = f"""\
module {{
  func.func @bounded_while_sum(%init: memref<{n}xi32>, %out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %c0_i32 = arith.constant 0 : i32
    %cStep = arith.constant {step_dec} : i32
    scf.for %i = %c0 to %cN step %c1 {{
      %k0 = memref.load %init[%i] : memref<{n}xi32>
      %res:2 = scf.while (%k = %k0, %acc = %c0_i32) : (i32, i32) -> (i32, i32) {{
        %cond = arith.cmpi sgt, %k, %c0_i32 : i32
        scf.condition(%cond) %k, %acc : i32, i32
      }} do {{
      ^bb0(%kb: i32, %accb: i32):
        %next_acc = arith.addi %accb, %kb : i32
        %next_k = arith.subi %kb, %cStep : i32
        scf.yield %next_k, %next_acc : i32, i32
      }} attributes {{kcert.variant_bound = {max_iters} : i64}}
      memref.store %res#1, %out[%i] : memref<{n}xi32>
    }}
    return
  }}
}}
"""
        res, cubin = self._assert_clean_both_targets(mlir)
        self.assertEqual(res.family, "bounded_while")
        self.assertEqual(res.descriptor["params"]["max_iters"], max_iters)
        self.assertEqual(res.descriptor["params"]["step_dec"], step_dec)
        self.assertEqual(
            res.assurance["theorem"],
            "Kcert.Core.ExtendedSourceEmission.emit_ext_bounded_while_proved_sound",
        )
        self.assertIn(b"scf.while", res.mlir)

        if _has_a100_gpu():
            import torch

            init_vals = np.array([(i % 35) - 3 for i in range(n)], dtype=np.int32)
            ref = np.empty(n, dtype=np.int32)
            for idx, raw in enumerate(init_vals):
                k = max(0, min(int(raw), max_iters))
                acc = 0
                while k > 0:
                    acc += k
                    k -= step_dec
                ref[idx] = acc

            t_init = torch.from_numpy(init_vals).cuda()
            t_out = torch.zeros(n, dtype=torch.int32, device="cuda")
            _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_init, t_out])
            np.testing.assert_array_equal(t_out.cpu().numpy(), ref)

    # ------------------------------------------------------------------
    # 3. memref.atomic_rmw (addf, addi, maxs, mins)
    # ------------------------------------------------------------------
    def test_atomic_rmw_sm80_sm90a_and_live_a100(self) -> None:
        n_elems = 128
        out_len = 16
        for op_kind, mlir_ty in (("addf", "f32"), ("addi", "i32"), ("maxs", "i32"), ("mins", "i32")):
            with self.subTest(rmw_op=op_kind):
                mlir = f"""\
module {{
  func.func @rmw_{op_kind}(%indices: memref<{n_elems}xi32>, %vals: memref<{n_elems}x{mlir_ty}>, %out: memref<{out_len}x{mlir_ty}>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n_elems} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %raw = memref.load %indices[%i] : memref<{n_elems}xi32>
      %ix = arith.index_cast %raw : i32 to index
      %v = memref.load %vals[%i] : memref<{n_elems}x{mlir_ty}>
      %old = memref.atomic_rmw {op_kind} %v, %out[%ix] : ({mlir_ty}, memref<{out_len}x{mlir_ty}>) -> {mlir_ty}
    }}
    return
  }}
}}
"""
                res, cubin = self._assert_clean_both_targets(mlir)
                self.assertEqual(res.family, "atomic_rmw")
                self.assertIn(f"memref.atomic_rmw {op_kind}".encode("ascii"), res.mlir)
                self.assertEqual(
                    res.assurance["theorem"],
                    "Kcert.Core.ExtendedSourceEmission.emit_ext_atomic_rmw_proved_sound",
                )
                if _has_a100_gpu():
                    import torch

                    indices = np.array([i % out_len for i in range(n_elems)], dtype=np.int32)
                    t_idx = torch.from_numpy(indices).cuda()
                    if op_kind == "addf":
                        vals = np.array([float((i % 7) - 3) for i in range(n_elems)], dtype=np.float32)
                        t_v = torch.from_numpy(vals).cuda()
                        t_o = torch.zeros(out_len, dtype=torch.float32, device="cuda")
                        _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_idx, t_v, t_o])
                        ref = np.zeros(out_len, dtype=np.float64)
                        for idx, v in zip(indices, vals):
                            ref[idx] += float(v)
                        np.testing.assert_allclose(t_o.cpu().numpy(), ref, rtol=1e-6, atol=1e-6)
                    else:
                        vals = np.array([(i * 17 % 31) - 15 for i in range(n_elems)], dtype=np.int32)
                        init = 0 if op_kind == "addi" else (10**9 if op_kind == "mins" else -(10**9))
                        t_v = torch.from_numpy(vals).cuda()
                        t_o = torch.full((out_len,), init, dtype=torch.int32, device="cuda")
                        _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_idx, t_v, t_o])
                        ref = np.full(out_len, init, dtype=np.int32)
                        for idx, v in zip(indices, vals):
                            if op_kind == "addi":
                                ref[idx] += v
                            elif op_kind == "mins":
                                ref[idx] = min(ref[idx], v)
                            else:
                                ref[idx] = max(ref[idx], v)
                        np.testing.assert_array_equal(t_o.cpu().numpy(), ref)

    # ------------------------------------------------------------------
    # 4. Varlen cu_seqlens indirect gather + per-sequence reduction
    # ------------------------------------------------------------------
    def test_varlen_cu_seqlens_gather_reduce_sm80_sm90a_and_live_a100(self) -> None:
        cu_seqlens = [0, 5, 5, 13, 19, 32]  # includes empty sequence [5, 5)
        batches = len(cu_seqlens) - 1
        total_tokens = 32
        mlir = f"""\
module {{
  func.func @varlen_reduce(%cu_seqlens: memref<{batches + 1}xi32>, %data: memref<{total_tokens}xf32>, %out: memref<{batches}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cB = arith.constant {batches} : index
    %zero = arith.constant 0.0 : f32
    scf.for %b = %c0 to %cB step %c1 {{
      %b1 = arith.addi %b, %c1 : index
      %s32 = memref.load %cu_seqlens[%b] : memref<{batches + 1}xi32>
      %e32 = memref.load %cu_seqlens[%b1] : memref<{batches + 1}xi32>
      %start = arith.index_cast %s32 : i32 to index
      %end = arith.index_cast %e32 : i32 to index
      %sum = scf.for %tok = %start to %end step %c1 iter_args(%acc = %zero) -> (f32) {{
        %v = memref.load %data[%tok] : memref<{total_tokens}xf32>
        %next = arith.addf %acc, %v : f32
        scf.yield %next : f32
      }}
      memref.store %sum, %out[%b] : memref<{batches}xf32>
    }}
    return
  }}
}}
"""
        res, cubin = self._assert_clean_both_targets(mlir, cu_seqlens=cu_seqlens, block=32)
        self.assertEqual(res.family, "varlen_indirect")
        self.assertEqual(
            res.assurance["theorem"],
            "Kcert.Core.ExtendedSourceEmission.emit_ext_varlen_indirect_proved_sound",
        )
        if _has_a100_gpu():
            import torch

            rng = np.random.default_rng(303)
            data_np = rng.standard_normal(total_tokens).astype(np.float32)
            cu_np = np.array(cu_seqlens, dtype=np.int32)
            ref = np.array(
                [float(np.sum(data_np[cu_seqlens[b] : cu_seqlens[b + 1]], dtype=np.float64)) for b in range(batches)],
                dtype=np.float64,
            )
            t_cu = torch.from_numpy(cu_np).cuda()
            t_data = torch.from_numpy(data_np).cuda()
            t_out = torch.empty(batches, dtype=torch.float32, device="cuda")
            _launch_cubin(cubin, res.entry_point, res.grid_dim, res.block_dim, [t_cu, t_data, t_out])
            np.testing.assert_allclose(t_out.cpu().numpy(), ref, rtol=1e-5, atol=1e-5)

    # ------------------------------------------------------------------
    # 5. Negative controls (MUST BE REJECTED!)
    # ------------------------------------------------------------------
    def test_negative_controls_rejected(self) -> None:
        exe = _core_exe()

        # 5a. scf.while missing kcert.variant_bound -> REJECTED
        while_no_bound = """\
module {
  func.func @bad_while(%init: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c0_i32 = arith.constant 0 : i32
    %c1_i32 = arith.constant 1 : i32
    scf.for %i = %c0 to %c16 step %c1 {
      %k0 = memref.load %init[%i] : memref<16xi32>
      %res:2 = scf.while (%k = %k0, %acc = %c0_i32) : (i32, i32) -> (i32, i32) {
        %cond = arith.cmpi sgt, %k, %c0_i32 : i32
        scf.condition(%cond) %k, %acc : i32, i32
      } do {
      ^bb0(%kb: i32, %accb: i32):
        %next_acc = arith.addi %accb, %kb : i32
        %next_k = arith.subi %kb, %c1_i32 : i32
        scf.yield %next_k, %next_acc : i32, i32
      }
      memref.store %res#1, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            admit_extended_mlir(while_no_bound, target="a100@v0", executable=exe)

        # 5b. scf.while with bound <= 0 (0 and -5) -> REJECTED by Coq check_ext_bounded_whileb
        for bad_bound in (0, -5):
            while_bad_bound = while_no_bound.replace(
                "scf.yield %next_k, %next_acc : i32, i32\n      }",
                f"scf.yield %next_k, %next_acc : i32, i32\n      }} attributes {{kcert.variant_bound = {bad_bound} : i64}}",
            )
            with self.subTest(bad_bound=bad_bound):
                with self.assertRaises(Rejected):
                    admit_extended_mlir(while_bad_bound, target="a100@v0", executable=exe)

        # 5c. Non-monotone, OOB, bad-start, or missing cu_seqlens -> REJECTED
        varlen_mlir = """\
module {
  func.func @bad_varlen(%cu_seqlens: memref<4xi32>, %data: memref<16xf32>, %out: memref<3xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %zero = arith.constant 0.0 : f32
    scf.for %b = %c0 to %c3 step %c1 {
      %b1 = arith.addi %b, %c1 : index
      %s32 = memref.load %cu_seqlens[%b] : memref<4xi32>
      %e32 = memref.load %cu_seqlens[%b1] : memref<4xi32>
      %start = arith.index_cast %s32 : i32 to index
      %end = arith.index_cast %e32 : i32 to index
      %sum = scf.for %tok = %start to %end step %c1 iter_args(%acc = %zero) -> (f32) {
        %v = memref.load %data[%tok] : memref<16xf32>
        %next = arith.addf %acc, %v : f32
        scf.yield %next : f32
      }
      memref.store %sum, %out[%b] : memref<3xf32>
    }
    return
  }
}
"""
        for label, bad_cu in (
            ("non_monotone", [0, 10, 8, 16]),
            ("oob_end", [0, 4, 12, 20]),
            ("nonzero_start", [1, 4, 10, 16]),
            ("missing", None),
        ):
            with self.subTest(bad_cu_seqlens=label):
                with self.assertRaises(Rejected):
                    admit_extended_mlir(varlen_mlir, target="a100@v0", cu_seqlens=bad_cu, executable=exe)

        # 5d. Unknown target profile & unknown arch override -> REJECTED
        f64_ok = """\
module {
  func.func @f64_add(%a: memref<16xf64>, %b: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %vb = memref.load %b[%i] : memref<16xf64>
      %r = arith.addf %va, %vb : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            admit_extended_mlir(f64_ok, target="unknown_gpu@v0", executable=exe)
        with self.assertRaises(Rejected):
            admit_extended_mlir(f64_ok, target="a100@v0", arch_override="sm_70", executable=exe)

        # 5e. Unsupported atomic op (mulf) & unseparated atomic phase -> REJECTED
        rmw_mulf = """\
module {
  func.func @bad_rmw(%indices: memref<16xi32>, %vals: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %raw = memref.load %indices[%i] : memref<16xi32>
      %ix = arith.index_cast %raw : i32 to index
      %v = memref.load %vals[%i] : memref<16xf32>
      %old = memref.atomic_rmw mulf %v, %out[%ix] : (f32, memref<4xf32>) -> f32
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            admit_extended_mlir(rmw_mulf, target="a100@v0", executable=exe)

        rmw_ok = rmw_mulf.replace("mulf", "addf").replace("@bad_rmw", "@unsep_rmw")
        with self.assertRaises(Rejected):
            admit_extended_mlir(rmw_ok, target="a100@v0", phase_separated=False, executable=exe)

    def test_adversarial_front_end_hardening_rejections(self) -> None:
        from kcert.worker import shared_worker

        exe = _core_exe()

        # 1. f64 strict body, arity & predicate rejections
        f64_unsupported_op = """\
module {
  func.func @bad_exp(%a: memref<16xf64>, %b: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %r = math.exp %va : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        f64_multi_op = """\
module {
  func.func @bad_multi(%a: memref<16xf64>, %b: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %vb = memref.load %b[%i] : memref<16xf64>
      %p = arith.mulf %va, %vb : f64
      %r = arith.addf %p, %va : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        f64_cmp_olt = """\
module {
  func.func @bad_olt(%a: memref<16xf64>, %b: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %vb = memref.load %b[%i] : memref<16xf64>
      %cmp = arith.cmpf olt, %va, %vb : f64
      %r = arith.select %cmp, %va, %vb : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        f64_swapped_select = """\
module {
  func.func @bad_swap(%a: memref<16xf64>, %b: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %vb = memref.load %b[%i] : memref<16xf64>
      %cmp = arith.cmpf ogt, %va, %vb : f64
      %r = arith.select %cmp, %vb, %va : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        f64_wrong_arity = """\
module {
  func.func @bad_arity(%a: memref<16xf64>, %out: memref<16xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xf64>
      %r = arith.addf %va, %va : f64
      memref.store %r, %out[%i] : memref<16xf64>
    }
    return
  }
}
"""
        for label, bad_src in (
            ("f64_unsupported_exp", f64_unsupported_op),
            ("f64_multi_op", f64_multi_op),
            ("f64_cmp_olt", f64_cmp_olt),
            ("f64_swapped_select", f64_swapped_select),
            ("f64_wrong_arity", f64_wrong_arity),
        ):
            with self.subTest(case=label):
                with self.assertRaises(Rejected):
                    admit_extended_mlir(bad_src, target="a100@v0", executable=exe)

        # 2. scf.while strict validation: infinite loop, missing decrement, multi-while
        while_infinite = """\
module {
  func.func @bad_inf(%init: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c0_i32 = arith.constant 0 : i32
    %c1_i32 = arith.constant 1 : i32
    scf.for %i = %c0 to %c16 step %c1 {
      %k0 = memref.load %init[%i] : memref<16xi32>
      %res:2 = scf.while (%k = %k0, %acc = %c0_i32) : (i32, i32) -> (i32, i32) {
        %cond = arith.cmpi sgt, %k, %c0_i32 : i32
        scf.condition(%cond) %k, %acc : i32, i32
      } do {
      ^bb0(%kb: i32, %accb: i32):
        %next_acc = arith.addi %accb, %kb : i32
        %next_k = arith.addi %kb, %c1_i32 : i32
        scf.yield %next_k, %next_acc : i32, i32
      } attributes {kcert.variant_bound = 16 : i64}
      memref.store %res#1, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        while_multi = """\
module {
  func.func @bad_multi_while(%init: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c0_i32 = arith.constant 0 : i32
    %c1_i32 = arith.constant 1 : i32
    scf.for %i = %c0 to %c16 step %c1 {
      %k0 = memref.load %init[%i] : memref<16xi32>
      %r1:2 = scf.while (%k = %k0, %acc = %c0_i32) : (i32, i32) -> (i32, i32) {
        %cond = arith.cmpi sgt, %k, %c0_i32 : i32
        scf.condition(%cond) %k, %acc : i32, i32
      } do {
      ^bb0(%kb: i32, %accb: i32):
        %next_acc = arith.addi %accb, %kb : i32
        %next_k = arith.subi %kb, %c1_i32 : i32
        scf.yield %next_k, %next_acc : i32, i32
      } attributes {kcert.variant_bound = 16 : i64}
      %r2:2 = scf.while (%k2 = %r1#1, %acc2 = %c0_i32) : (i32, i32) -> (i32, i32) {
        %cond2 = arith.cmpi sgt, %k2, %c0_i32 : i32
        scf.condition(%cond2) %k2, %acc2 : i32, i32
      } do {
      ^bb0(%kb2: i32, %accb2: i32):
        %na2 = arith.addi %accb2, %kb2 : i32
        %nk2 = arith.subi %kb2, %c1_i32 : i32
        scf.yield %nk2, %na2 : i32, i32
      }
      memref.store %r2#1, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        for label, bad_src in (("while_infinite", while_infinite), ("while_multi", while_multi)):
            with self.subTest(case=label):
                with self.assertRaises(Rejected):
                    admit_extended_mlir(bad_src, target="a100@v0", executable=exe)

        # 3. varlen_indirect strict validation: cu_seqlens length mismatch & non-addf body
        varlen_ok_mlir = """\
module {
  func.func @varlen_len_chk(%cu_seqlens: memref<4xi32>, %data: memref<16xf32>, %out: memref<3xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %zero = arith.constant 0.0 : f32
    scf.for %b = %c0 to %c3 step %c1 {
      %b1 = arith.addi %b, %c1 : index
      %s32 = memref.load %cu_seqlens[%b] : memref<4xi32>
      %e32 = memref.load %cu_seqlens[%b1] : memref<4xi32>
      %start = arith.index_cast %s32 : i32 to index
      %end = arith.index_cast %e32 : i32 to index
      %sum = scf.for %tok = %start to %end step %c1 iter_args(%acc = %zero) -> (f32) {
        %v = memref.load %data[%tok] : memref<16xf32>
        %next = arith.addf %acc, %v : f32
        scf.yield %next : f32
      }
      memref.store %sum, %out[%b] : memref<3xf32>
    }
    return
  }
}
"""
        # MLIR expects 3 batches (cu_seqlens len 4), passing len 3 ([0, 8, 16]) -> REJECTED
        with self.assertRaises(Rejected):
            admit_extended_mlir(varlen_ok_mlir, target="a100@v0", cu_seqlens=[0, 8, 16], executable=exe)
        # Direct worker check enforcing batch_count in public_source.ml
        worker = shared_worker(exe)
        with self.assertRaises(Rejected):
            worker.request(
                {
                    "operation": "admit-extended",
                    "profile": "a100@v0",
                    "family": "varlen_indirect",
                    "entry": "varlen_len_chk",
                    "params": {"cu_seqlens": [0, 8, 16], "total_tokens": 16, "batch_count": 3, "block": 32},
                }
            )
        # Non-addf (mulf) varlen body -> REJECTED
        varlen_mulf = varlen_ok_mlir.replace("arith.addf", "arith.mulf")
        with self.assertRaises(Rejected):
            admit_extended_mlir(varlen_mulf, target="a100@v0", cu_seqlens=[0, 4, 10, 16], executable=exe)

        # 4. atomic_rmw strict validation: type mismatch (addi on i64, addf on f64) & omitted phase_separated
        rmw_i64 = """\
module {
  func.func @bad_rmw_i64(%indices: memref<16xi32>, %vals: memref<16xi64>, %out: memref<4xi64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %raw = memref.load %indices[%i] : memref<16xi32>
      %ix = arith.index_cast %raw : i32 to index
      %v = memref.load %vals[%i] : memref<16xi64>
      %old = memref.atomic_rmw addi %v, %out[%ix] : (i64, memref<4xi64>) -> i64
    }
    return
  }
}
"""
        rmw_f64 = """\
module {
  func.func @bad_rmw_f64(%indices: memref<16xi32>, %vals: memref<16xf64>, %out: memref<4xf64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %raw = memref.load %indices[%i] : memref<16xi32>
      %ix = arith.index_cast %raw : i32 to index
      %v = memref.load %vals[%i] : memref<16xf64>
      %old = memref.atomic_rmw addf %v, %out[%ix] : (f64, memref<4xf64>) -> f64
    }
    return
  }
}
"""
        for label, bad_src in (("rmw_i64", rmw_i64), ("rmw_f64", rmw_f64)):
            with self.subTest(case=label):
                with self.assertRaises(Rejected):
                    admit_extended_mlir(bad_src, target="a100@v0", executable=exe)

        # Direct worker call omitting phase_separated -> MUST fail closed!
        with self.assertRaises(Rejected):
            worker.request(
                {
                    "operation": "admit-extended",
                    "profile": "a100@v0",
                    "family": "atomic_rmw",
                    "entry": "rmw_omit_phase",
                    "params": {"op": "addf", "n_elems": 16, "out_len": 4, "block": 16},
                }
            )


if __name__ == "__main__":
    unittest.main()
