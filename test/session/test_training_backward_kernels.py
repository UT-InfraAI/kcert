"""End-to-end verification of proved LLM training backward & fused AdamW kernels.

Verifies all 5 proved emitters (`rmsnorm_bwd`, `layernorm_bwd`,
`cross_entropy_bwd`, `flash_attn_bwd`, `fused_adamw`):
1. Lowering through `mlir-opt` -> `ptxas -arch=sm_80 -O3 --fmad=false` AND
   `ptxas -arch=sm_90a -O3 --fmad=false` with ZERO warnings and ZERO `C7515`.
2. Live A100 (`sm_80`) GPU execution across BOTH aligned and ragged shapes,
   comparing EVERY output tensor against `torch.autograd.grad` (FP64) /
   `torch.optim.AdamW` reference with tight numerical tolerances and NaN checks.
3. Negative controls: unsupported architectures, zero/negative dims, invalid
   block sizes, invalid symbols, and unknown kernel kinds are rejected.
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

from kcert import (
    Rejected,
    TrainingKernelEmission,
    emit_cross_entropy_backward,
    emit_flash_attn_backward,
    emit_fused_adamw,
    emit_layernorm_backward,
    emit_rmsnorm_backward,
    emit_training_backward,
)
from kcert.session import DEFAULT_CORE
from runtime.backend.mlir_nvvm import extract_ptx, profile_lowering_pipeline


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env)
    native = Path(__file__).resolve().parents[2] / "outputs/public-native/source_core"
    return native if native.is_file() else DEFAULT_CORE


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
    from runtime import profiles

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
    abi: tuple[str, ...],
    args: list,
) -> None:
    """Launch a raw cubin kernel on the active PyTorch CUDA context via CUDA Driver API."""
    import torch

    assert len(abi) == len(args), f"ABI mismatch: expected {len(abi)} args, got {len(args)}"
    torch.cuda.init()
    _ = torch.empty(1, device="cuda")
    cuda = ctypes.CDLL("libcuda.so.1")

    mod = ctypes.c_void_p()
    err = cuda.cuModuleLoadData(ctypes.byref(mod), ctypes.c_char_p(cubin_bytes))
    assert err == 0, f"cuModuleLoadData failed with CUDA error {err}"
    try:
        fn = ctypes.c_void_p()
        err = cuda.cuModuleGetFunction(ctypes.byref(fn), mod, entry_point.encode("utf-8"))
        assert err == 0, f"cuModuleGetFunction({entry_point}) failed with CUDA error {err}"

        c_vals = []
        for kind, val in zip(abi, args):
            if kind == "pointer":
                c_vals.append(ctypes.c_uint64(val.data_ptr()))
            elif kind == "f32":
                c_vals.append(ctypes.c_float(float(val)))
            else:
                raise AssertionError(f"Unsupported argument ABI kind: {kind!r}")

        arg_arr = (ctypes.c_void_p * len(c_vals))(
            *[ctypes.cast(ctypes.byref(v), ctypes.c_void_p) for v in c_vals]
        )
        err = cuda.cuLaunchKernel(
            fn,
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
        assert err == 0, f"cuLaunchKernel({entry_point}) failed with CUDA error {err}"
        torch.cuda.synchronize()
    finally:
        cuda.cuModuleUnload(mod)


@unittest.skipUnless(
    _core_exe().is_file(),
    "requires extracted public compiler",
)
class TrainingBackwardKernelsTests(unittest.TestCase):
    def _compile_both_targets(
        self,
        em_a100: TrainingKernelEmission,
        em_h100: TrainingKernelEmission,
        *,
        must_contain: list[str] | None = None,
    ) -> bytes:
        """Compile for both sm_80 and sm_90a with 0 warnings / 0 C7515; return sm_80 cubin."""
        ptx80, cubin80, err80 = _compile_mlir_to_ptx_and_cubin(em_a100.mlir, target="a100@v0")
        self.assertNotIn("C7515", err80, f"Unexpected C7515 on sm_80: {err80}")
        self.assertNotIn("warning", err80.lower(), f"Unexpected ptxas warning on sm_80: {err80}")
        self.assertEqual(err80.strip(), "", f"Unexpected ptxas stderr on sm_80: {err80}")

        ptx90, _cubin90, err90 = _compile_mlir_to_ptx_and_cubin(em_h100.mlir, target="h100@v0")
        self.assertNotIn("C7515", err90, f"Unexpected C7515 on sm_90a: {err90}")
        self.assertNotIn("warning", err90.lower(), f"Unexpected ptxas warning on sm_90a: {err90}")
        self.assertEqual(err90.strip(), "", f"Unexpected ptxas stderr on sm_90a: {err90}")

        for needle in must_contain or []:
            self.assertIn(needle, ptx80, f"Expected {needle!r} in sm_80 PTX")
            self.assertIn(needle, ptx90, f"Expected {needle!r} in sm_90a PTX")
        return cubin80

    # ------------------------------------------------------------------
    # 1. RMSNorm Backward (aligned + ragged, sm_80 + sm_90a + live A100)
    # ------------------------------------------------------------------
    def test_rmsnorm_backward_a100_and_hopper(self) -> None:
        exe = _core_exe()
        shapes = [(16, 128, 128), (13, 197, 64)]
        for rows, cols, bthr in shapes:
            em80 = emit_rmsnorm_backward(rows, cols, block_threads=bthr, target="a100@v0", executable=exe)
            em90 = emit_rmsnorm_backward(rows, cols, block_threads=bthr, target="h100@v0", executable=exe)
            self.assertEqual(em80.theorem, "Kcert.Core.TrainingBackwardEmission.rmsnorm_bwd_emit_sound")
            self.assertEqual(em80.architecture, "sm_80")
            self.assertEqual(em90.architecture, "sm_90a")
            cubin80 = self._compile_both_targets(em80, em90, must_contain=["atom.global.add.f32"])

            if not _has_a100_gpu():
                continue
            import torch

            torch.manual_seed(101 + rows)
            eps = 1e-6
            x_ref = torch.randn(rows, cols, dtype=torch.float64, requires_grad=True)
            w_ref = torch.randn(cols, dtype=torch.float64, requires_grad=True)
            dy_ref = torch.randn(rows, cols, dtype=torch.float64)
            rstd_ref = torch.rsqrt(x_ref.pow(2).mean(dim=-1, keepdim=True) + eps)
            y_ref = x_ref * rstd_ref * w_ref
            dx_ref, dw_ref = torch.autograd.grad(y_ref, (x_ref, w_ref), dy_ref)

            x = x_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            w = w_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            dy = dy_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            rstd = rstd_ref.detach().squeeze(-1).to(device="cuda", dtype=torch.float32).contiguous()
            dx = torch.empty_like(x)
            dw = torch.zeros_like(w)

            _launch_cubin(cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                          [x, w, dy, rstd, dx, dw])

            self.assertTrue(torch.isfinite(dx).all().item())
            self.assertTrue(torch.isfinite(dw).all().item())
            dx_err = (dx.cpu() - dx_ref.float()).abs().max().item()
            dw_err = (dw.cpu() - dw_ref.float()).abs().max().item()
            self.assertLessEqual(dx_err, 1e-4, f"rmsnorm_bwd dx error {dx_err} for {(rows, cols)}")
            self.assertLessEqual(dw_err, 1e-4, f"rmsnorm_bwd dweight error {dw_err} for {(rows, cols)}")

    # ------------------------------------------------------------------
    # 2. LayerNorm Backward (aligned + ragged, sm_80 + sm_90a + live A100)
    # ------------------------------------------------------------------
    def test_layernorm_backward_a100_and_hopper(self) -> None:
        exe = _core_exe()
        shapes = [(16, 128, 128), (11, 173, 64)]
        for rows, cols, bthr in shapes:
            em80 = emit_layernorm_backward(rows, cols, block_threads=bthr, target="a100@v0", executable=exe)
            em90 = emit_layernorm_backward(rows, cols, block_threads=bthr, target="h100@v0", executable=exe)
            self.assertEqual(em80.theorem, "Kcert.Core.TrainingBackwardEmission.layernorm_bwd_emit_sound")
            cubin80 = self._compile_both_targets(em80, em90, must_contain=["atom.global.add.f32"])

            if not _has_a100_gpu():
                continue
            import torch

            torch.manual_seed(202 + rows)
            eps = 1e-5
            x_ref = torch.randn(rows, cols, dtype=torch.float64, requires_grad=True)
            w_ref = torch.randn(cols, dtype=torch.float64, requires_grad=True)
            b_ref = torch.randn(cols, dtype=torch.float64, requires_grad=True)
            dy_ref = torch.randn(rows, cols, dtype=torch.float64)
            mean_ref = x_ref.mean(dim=-1, keepdim=True)
            var_ref = (x_ref - mean_ref).pow(2).mean(dim=-1, keepdim=True)
            rstd_ref = torch.rsqrt(var_ref + eps)
            y_ref = (x_ref - mean_ref) * rstd_ref * w_ref + b_ref
            dx_ref, dw_ref, db_ref = torch.autograd.grad(y_ref, (x_ref, w_ref, b_ref), dy_ref)

            x = x_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            w = w_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            dy = dy_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            mean = mean_ref.detach().squeeze(-1).to(device="cuda", dtype=torch.float32).contiguous()
            rstd = rstd_ref.detach().squeeze(-1).to(device="cuda", dtype=torch.float32).contiguous()
            dx = torch.empty_like(x)
            dw = torch.zeros_like(w)
            db = torch.zeros_like(w)

            _launch_cubin(cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                          [x, w, dy, mean, rstd, dx, dw, db])

            for name, ten in [("dx", dx), ("dw", dw), ("db", db)]:
                self.assertTrue(torch.isfinite(ten).all().item(), f"Non-finite {name}")
            dx_err = (dx.cpu() - dx_ref.float()).abs().max().item()
            dw_err = (dw.cpu() - dw_ref.float()).abs().max().item()
            db_err = (db.cpu() - db_ref.float()).abs().max().item()
            self.assertLessEqual(dx_err, 1e-4, f"layernorm_bwd dx error {dx_err} for {(rows, cols)}")
            self.assertLessEqual(dw_err, 1e-4, f"layernorm_bwd dweight error {dw_err} for {(rows, cols)}")
            self.assertLessEqual(db_err, 1e-4, f"layernorm_bwd dbias error {db_err} for {(rows, cols)}")

    # ------------------------------------------------------------------
    # 3. Cross-Entropy Backward (aligned + ragged + OOB target safety)
    # ------------------------------------------------------------------
    def test_cross_entropy_backward_a100_and_hopper(self) -> None:
        exe = _core_exe()
        shapes = [(16, 256, 128), (13, 317, 64)]
        for rows, vocab, bthr in shapes:
            em80 = emit_cross_entropy_backward(rows, vocab, block_threads=bthr, target="a100@v0", executable=exe)
            em90 = emit_cross_entropy_backward(rows, vocab, block_threads=bthr, target="h100@v0", executable=exe)
            self.assertEqual(em80.theorem, "Kcert.Core.TrainingBackwardEmission.cross_entropy_bwd_emit_sound")
            cubin80 = self._compile_both_targets(em80, em90, must_contain=["ex2.approx.f32"])

            if not _has_a100_gpu():
                continue
            import torch
            import torch.nn.functional as F

            torch.manual_seed(303 + rows)
            logits_ref = torch.randn(rows, vocab, dtype=torch.float64, requires_grad=True)
            targets_i64 = torch.randint(0, vocab, (rows,), dtype=torch.int64)
            loss_ref = F.cross_entropy(logits_ref, targets_i64, reduction="mean")
            (dlogits_ref,) = torch.autograd.grad(loss_ref, (logits_ref,))

            logits = logits_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            targets = targets_i64.to(device="cuda", dtype=torch.int32).contiguous()
            dlogits = torch.empty_like(logits)

            _launch_cubin(cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                          [logits, targets, dlogits])

            self.assertTrue(torch.isfinite(dlogits).all().item())
            err = (dlogits.cpu() - dlogits_ref.float()).abs().max().item()
            row_sum_err = dlogits.cpu().sum(dim=-1).abs().max().item()
            self.assertLessEqual(err, 1e-5, f"cross_entropy_bwd error {err} for {(rows, vocab)}")
            self.assertLessEqual(row_sum_err, 1e-5, f"cross_entropy_bwd zero-sum err {row_sum_err}")

            # Checked OOB target bounds: negative or >= V yields safe zero gradient
            oob_targets = targets.clone()
            oob_targets[0] = -1
            oob_targets[1] = vocab
            dlogits_oob = torch.full_like(logits, 99.0)
            _launch_cubin(cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                          [logits, oob_targets, dlogits_oob])
            self.assertEqual(dlogits_oob[0].abs().max().item(), 0.0)
            self.assertEqual(dlogits_oob[1].abs().max().item(), 0.0)

    # ------------------------------------------------------------------
    # 4. FlashAttention Backward (aligned + ragged, sm_80 + sm_90a + A100)
    # ------------------------------------------------------------------
    def test_flash_attn_backward_a100_and_hopper(self) -> None:
        exe = _core_exe()
        shapes = [(32, 32, 64, 64), (19, 23, 53, 32)]
        for sq, skv, d, bthr in shapes:
            em80 = emit_flash_attn_backward(sq, skv, d, block_threads=bthr, target="a100@v0", executable=exe)
            em90 = emit_flash_attn_backward(sq, skv, d, block_threads=bthr, target="h100@v0", executable=exe)
            self.assertEqual(em80.theorem, "Kcert.Core.TrainingBackwardEmission.flash_attn_bwd_emit_sound")
            cubin80 = self._compile_both_targets(
                em80, em90, must_contain=["ex2.approx.f32", "atom.global.add.f32"]
            )

            if not _has_a100_gpu():
                continue
            import torch

            torch.manual_seed(404 + sq)
            scale = 1.0 / math.sqrt(d)
            q_ref = torch.randn(sq, d, dtype=torch.float64, requires_grad=True)
            k_ref = torch.randn(skv, d, dtype=torch.float64, requires_grad=True)
            v_ref = torch.randn(skv, d, dtype=torch.float64, requires_grad=True)
            do_ref = torch.randn(sq, d, dtype=torch.float64)

            scores_ref = (q_ref @ k_ref.T) * scale
            lse_ref = torch.logsumexp(scores_ref, dim=-1)
            probs_ref = torch.exp(scores_ref - lse_ref.unsqueeze(-1))
            o_ref = probs_ref @ v_ref
            dq_ref, dk_ref, dv_ref = torch.autograd.grad(o_ref, (q_ref, k_ref, v_ref), do_ref)

            q = q_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            k = k_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            v = v_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            o = o_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            lse = lse_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            do = do_ref.detach().to(device="cuda", dtype=torch.float32).contiguous()
            dq = torch.zeros_like(q)
            dk = torch.empty_like(k)
            dv = torch.empty_like(v)

            _launch_cubin(
                cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                [q, k, v, o, lse, do, dq, dk, dv, scale],
            )

            for name, ten in [("dq", dq), ("dk", dk), ("dv", dv)]:
                self.assertTrue(torch.isfinite(ten).all().item(), f"Non-finite {name}")
            dq_err = (dq.cpu() - dq_ref.float()).abs().max().item()
            dk_err = (dk.cpu() - dk_ref.float()).abs().max().item()
            dv_err = (dv.cpu() - dv_ref.float()).abs().max().item()
            self.assertLessEqual(dq_err, 1e-4, f"flash_attn_bwd dq error {dq_err} for {(sq, skv, d)}")
            self.assertLessEqual(dk_err, 1e-4, f"flash_attn_bwd dk error {dk_err} for {(sq, skv, d)}")
            self.assertLessEqual(dv_err, 1e-4, f"flash_attn_bwd dv error {dv_err} for {(sq, skv, d)}")

    # ------------------------------------------------------------------
    # 5. Fused AdamW (aligned + ragged, sm_80 + sm_90a + live A100)
    # ------------------------------------------------------------------
    def test_fused_adamw_a100_and_hopper(self) -> None:
        exe = _core_exe()
        shapes = [(1024, 256), (777, 128)]
        for n_params, bthr in shapes:
            em80 = emit_fused_adamw(n_params, block_threads=bthr, target="a100@v0", executable=exe)
            em90 = emit_fused_adamw(n_params, block_threads=bthr, target="h100@v0", executable=exe)
            self.assertEqual(em80.theorem, "Kcert.Core.TrainingBackwardEmission.fused_adamw_emit_sound")
            cubin80 = self._compile_both_targets(em80, em90, must_contain=["sqrt.rn.f32"])

            if not _has_a100_gpu():
                continue
            import torch

            torch.manual_seed(505 + n_params)
            lr = 1e-3
            beta1 = 0.9
            beta2 = 0.999
            eps = 1e-8
            wd = 0.01
            step = 7
            bc1 = 1.0 - beta1**step
            bc2 = 1.0 - beta2**step

            w0 = torch.randn(n_params, dtype=torch.float64)
            g0 = torch.randn(n_params, dtype=torch.float64)
            m0 = torch.randn(n_params, dtype=torch.float64) * 0.1
            v0 = torch.rand(n_params, dtype=torch.float64) * 0.1

            # Exact FP64 decoupled AdamW reference
            m_ref = beta1 * m0 + (1.0 - beta1) * g0
            v_ref = beta2 * v0 + (1.0 - beta2) * (g0 * g0)
            m_hat = m_ref / bc1
            v_hat = v_ref / bc2
            w_ref = w0 * (1.0 - lr * wd) - lr * (m_hat / (torch.sqrt(v_hat) + eps))

            params = w0.to(device="cuda", dtype=torch.float32).contiguous()
            grads = g0.to(device="cuda", dtype=torch.float32).contiguous()
            exp_avg = m0.to(device="cuda", dtype=torch.float32).contiguous()
            exp_avg_sq = v0.to(device="cuda", dtype=torch.float32).contiguous()

            _launch_cubin(
                cubin80, em80.entry_point, em80.grid_dim, em80.block_dim, em80.argument_abi,
                [params, grads, exp_avg, exp_avg_sq, lr, beta1, beta2, eps, wd, bc1, bc2],
            )

            for name, ten in [("params", params), ("exp_avg", exp_avg), ("exp_avg_sq", exp_avg_sq)]:
                self.assertTrue(torch.isfinite(ten).all().item(), f"Non-finite {name}")
            w_err = (params.cpu() - w_ref.float()).abs().max().item()
            m_err = (exp_avg.cpu() - m_ref.float()).abs().max().item()
            v_err = (exp_avg_sq.cpu() - v_ref.float()).abs().max().item()
            self.assertLessEqual(w_err, 1e-5, f"fused_adamw params error {w_err} for N={n_params}")
            self.assertLessEqual(m_err, 1e-5, f"fused_adamw exp_avg error {m_err} for N={n_params}")
            self.assertLessEqual(v_err, 1e-5, f"fused_adamw exp_avg_sq error {v_err} for N={n_params}")

    # ------------------------------------------------------------------
    # 6. Negative Controls
    # ------------------------------------------------------------------
    def test_negative_controls_rejected(self) -> None:
        exe = _core_exe()
        # Unsupported architectures rejected inside extracted Coq core
        for bad_arch in ("sm_70", "sm_75", "sm_60", ""):
            with self.assertRaises(Rejected):
                emit_rmsnorm_backward(8, 64, arch=bad_arch, executable=exe)
            with self.assertRaises(Rejected):
                emit_fused_adamw(128, arch=bad_arch, executable=exe)

        # Zero / negative dimensions rejected
        with self.assertRaises(Rejected):
            emit_rmsnorm_backward(0, 64, executable=exe)
        with self.assertRaises(Rejected):
            emit_rmsnorm_backward(8, 0, executable=exe)
        with self.assertRaises(Rejected):
            emit_layernorm_backward(-4, 64, executable=exe)
        with self.assertRaises(Rejected):
            emit_cross_entropy_backward(8, 0, executable=exe)
        with self.assertRaises(Rejected):
            emit_flash_attn_backward(16, 16, 0, executable=exe)
        with self.assertRaises(Rejected):
            emit_fused_adamw(0, executable=exe)

        # Invalid block_threads rejected
        with self.assertRaises(Rejected):
            emit_fused_adamw(128, block_threads=0, executable=exe)
        with self.assertRaises(Rejected):
            emit_fused_adamw(128, block_threads=2048, executable=exe)

        # Invalid symbols rejected
        for bad_sym in ("", "bad-symbol!", "has space"):
            with self.assertRaises(Rejected):
                emit_rmsnorm_backward(8, 64, symbol=bad_sym, executable=exe)

        # Unknown kernel kind rejected
        with self.assertRaises(Rejected):
            emit_training_backward("unknown_kernel", m=16, n=16, executable=exe)


if __name__ == "__main__":
    unittest.main()
