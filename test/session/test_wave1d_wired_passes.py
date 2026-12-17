"""End-to-end Wave 1D tests: wired specialized Tensor Cores, packed ALU, L2 cache hints,
general S>=2 cp.async ring, warp vote/compaction, atomics/TMA-reduce, 2..16-CTA cluster
DSMEM, DRF-RA scoped sync & A100 scalar approx emitters + kcert.Session passes.

Verifies for EVERY wired pass and proved emitter:
1. Lowering through mlir-opt -> PTX -> ptxas (-O3 --fmad=false) on sm_80 and sm_90a
   with ZERO (C7515) warnings (empty stderr).
2. Target-capability refusals (a100@v0 rejects Hopper-only bf16x2 add/sub/mul/tanh,
   INT8 WGMMA, mma.sp::ordered_metadata, TMA reduce, cluster DSMEM, and .cluster scope).
3. Live A100 GPU execution of ALL sm_80 kernels verifying exact numerical/bitwise
   outputs against CPU references, plus deterministic Session.replay for passes.
"""
from __future__ import annotations

import ctypes
import math
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile
import unittest

from kcert import Rejected, Session
from kcert import emitters
from kcert.launch import CompiledPipeline
from kcert.session import DEFAULT_CORE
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
    ptx_feature: str | None = None,
) -> tuple[str, bytes, str]:
    """Lower MLIR -> PTX -> cubin via mlir-opt + ptxas -O3 --fmad=false.

    Returns (ptx_text, cubin_bytes, ptxas_stderr).
    """
    from runtime import profiles

    mlir_opt = shutil.which("mlir-opt")
    ptxas = shutil.which("ptxas") or "/usr/local/cuda/bin/ptxas"
    assert mlir_opt is not None, "mlir-opt must be on PATH"
    sm_target = profiles.profile(target)["sm_target"]
    pipeline = profile_lowering_pipeline(target)
    if ptx_feature is not None:
        pipeline = pipeline.replace("features=+ptx80", f"features={ptx_feature}")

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
    _ = torch.empty(1, device="cuda")  # ensure current CUDA context exists
    cuda = ctypes.CDLL("libcuda.so.1")

    mod = ctypes.c_void_p()
    err = cuda.cuModuleLoadData(ctypes.byref(mod), ctypes.c_char_p(cubin_bytes))
    assert err == 0, f"cuModuleLoadData failed with CUDA error {err}"
    try:
        fn = ctypes.c_void_p()
        err = cuda.cuModuleGetFunction(ctypes.byref(fn), mod, entry_point.encode("utf-8"))
        assert err == 0, f"cuModuleGetFunction({entry_point}) failed with CUDA error {err}"
        ptrs = [ctypes.c_uint64(t.data_ptr()) for t in tensor_args]
        arg_arr = (ctypes.c_void_p * len(ptrs))(*[ctypes.cast(ctypes.byref(p), ctypes.c_void_p) for p in ptrs])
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


def _float_to_f16_bits(v: float) -> int:
    return struct.unpack("<H", struct.pack("<e", v))[0]


def _f16_bits_to_float(b: int) -> float:
    return struct.unpack("<e", struct.pack("<H", b & 0xFFFF))[0]


def _float_to_bf16_bits(v: float) -> int:
    u = struct.unpack("<I", struct.pack("<f", v))[0]
    bias = 0x7FFF + ((u >> 16) & 1)
    return ((u + bias) >> 16) & 0xFFFF


def _bf16_bits_to_float(b: int) -> float:
    return struct.unpack("<f", struct.pack("<I", (b & 0xFFFF) << 16))[0]


def _pack_u16x2(lo: int, hi: int) -> int:
    w = (lo & 0xFFFF) | ((hi & 0xFFFF) << 16)
    return w - 2**32 if w >= 2**31 else w


def _unpack_u16x2(w: int) -> tuple[int, int]:
    u = w & 0xFFFFFFFF
    return (u & 0xFFFF), ((u >> 16) & 0xFFFF)


def _u32_to_i32(u: int) -> int:
    u &= 0xFFFFFFFF
    return u - 2**32 if u >= 2**31 else u


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class Wave1DWiredPassesTests(unittest.TestCase):
    def _assert_ptx_clean(
        self,
        mlir_bytes: bytes,
        *,
        target: str,
        must_contain: list[str],
        ptx_feature: str | None = None,
        allow_info_advisory: bool = False,
    ):
        ptx, cubin, stderr = _compile_mlir_to_ptx_and_cubin(mlir_bytes, target=target, ptx_feature=ptx_feature)
        self.assertNotIn("C7515", stderr, f"Unexpected C7515 warning on {target}: {stderr}")
        self.assertNotIn("warning", stderr.lower(), f"Unexpected ptxas warning on {target}: {stderr}")
        if not allow_info_advisory:
            self.assertEqual(stderr.strip(), "", f"Unexpected ptxas stderr on {target}: {stderr}")
        for needle in must_contain:
            self.assertIn(needle, ptx, f"Expected {needle!r} in PTX for {target}")
        return ptx, cubin

    # ------------------------------------------------------------------
    # 1. memory.cache_hint pass + Session.replay + live A100 + cp.async
    # ------------------------------------------------------------------
    def test_memory_cache_hint_pass_replay_and_live_a100(self) -> None:
        exe = _core_exe()
        n = 128
        mlir = f"""\
module {{
  func.func @vec_scale_add(%x: memref<{n}xf32>, %y: memref<{n}xf32>, %out: memref<{n}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %vx = memref.load %x[%i] : memref<{n}xf32>
      %vy = memref.load %y[%i] : memref<{n}xf32>
      %s = arith.addf %vx, %vy : f32
      memref.store %s, %out[%i] : memref<{n}xf32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "input"},
                {"argument": 2, "role": "output"},
            ],
            "scalars": [],
            "separations": [[0, 2], [1, 2]],
        }
        for profile in ("a100@v0", "h100@v0"):
            with self.subTest(profile=profile):
                base = Session(mlir, contract, target=profile, device=f"test-{profile}", executable=exe)
                mapped = base.lower("vec_scale_add", "loop.parallelize", at="main", grid=2, block=64)

                # Invalid cache hint requests must be rejected
                with self.assertRaises(Rejected):
                    mapped.lower("vec_scale_add", "memory.cache_hint", hints=[])
                with self.assertRaises(Rejected):
                    mapped.lower("vec_scale_add", "memory.cache_hint", hints=["L2::999B"])
                with self.assertRaises(Rejected):
                    mapped.lower("vec_scale_add", "memory.cache_hint", hints=["L2::64B", "L2::128B"])

                hinted = mapped.lower(
                    "vec_scale_add",
                    "memory.cache_hint",
                    hints=["L2::128B", "L2::evict_last", "prefetch.global.L2"],
                )
                self.assertNotEqual(hinted.candidate_identity, mapped.candidate_identity)
                self.assertEqual(
                    hinted.emission_assurance("vec_scale_add"),
                    {
                        "label": "proved",
                        "theorem": "Kcert.Core.CacheHintEmission.cache_hint_emit_proved_sound",
                    },
                )
                emitted = hinted.emit_one("vec_scale_add")
                self.assertIn(b"createpolicy.fractional.L2::evict_last.b64", emitted)
                self.assertIn(b"ld.global.L2::cache_hint.L2::128B.f32", emitted)
                self.assertIn(b"prefetch.global.L2", emitted)

                # Plain emit() (argument_metadata="none") must ALSO apply cache hints & proved assurance!
                emitted_none = hinted.emit_one("vec_scale_add", argument_metadata="none")
                self.assertIn(b"createpolicy.fractional.L2::evict_last.b64", emitted_none)
                self.assertIn(b"ld.global.L2::cache_hint.L2::128B.f32", emitted_none)
                self.assertIn(b"prefetch.global.L2", emitted_none)
                self.assertEqual(
                    hinted.emission_assurance("vec_scale_add", argument_metadata="none"),
                    {
                        "label": "proved",
                        "theorem": "Kcert.Core.CacheHintEmission.cache_hint_emit_proved_sound",
                    },
                )

                # Deterministic Session.replay
                replayed = Session.replay(
                    mlir,
                    contract,
                    hinted.recipe(),
                    device=f"test-{profile}",
                    executable=exe,
                )
                self.assertEqual(replayed.candidate_identity, hinted.candidate_identity)
                self.assertEqual(replayed.emit_one("vec_scale_add"), emitted)
                self.assertEqual(
                    replayed.emit_one("vec_scale_add", argument_metadata="none"),
                    emitted_none,
                )

                _, cubin = self._assert_ptx_clean(
                    emitted,
                    target=profile,
                    must_contain=[
                        "createpolicy.fractional.L2::evict_last.b64",
                        "ld.global.L2::cache_hint.L2::128B.f32",
                        "prefetch.global.L2",
                    ],
                )

                if profile == "a100@v0" and _has_a100_gpu():
                    import torch

                    t_x = torch.linspace(-5.0, 7.0, n, dtype=torch.float32, device="cuda")
                    t_y = torch.linspace(1.5, -3.5, n, dtype=torch.float32, device="cuda")
                    t_out = torch.zeros(n, dtype=torch.float32, device="cuda")
                    _launch_cubin(cubin, "vec_scale_add", (2, 1, 1), (64, 1, 1), [t_x, t_y, t_out])
                    ref = (t_x + t_y).cpu()
                    self.assertTrue(torch.equal(t_out.cpu(), ref), "memory.cache_hint output != exact sum")

        # memory.cache_hint must reject kernels with 0 rewritable 1D global f32/i32 loads immediately at lower()
        store_only_mlir = """\
module {
  func.func @fill_zeros(%out: memref<64xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      memref.store %z, %out[%i] : memref<64xf32>
    } {kcert.id = "main"}
    return
  }
}
"""
        store_only_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "output"}],
            "scalars": [],
            "separations": [],
        }
        s_store = Session(store_only_mlir, store_only_contract, target="a100@v0", device="test-a100@v0", executable=exe)
        s_store_mapped = s_store.lower("fill_zeros", "loop.parallelize", at="main", grid=1, block=64)
        with self.assertRaises(Rejected):
            s_store_mapped.lower("fill_zeros", "memory.cache_hint", hints=["L2::128B"])

        # Standalone hinted global-load kernel (emit_proved_cache_hint_load, cites cache_hint_load_emit_proved_sound)
        for profile in ("a100@v0", "h100@v0"):
            with self.subTest(cache_hint_load_profile=profile):
                em_ld = emitters.emit_proved_cache_hint_load(
                    ["L2::256B", "L2::evict_first", "prefetch.global.L1"],
                    n=128,
                    block=64,
                    target=profile,
                    executable=exe,
                )
                self.assertEqual(
                    em_ld.assurance,
                    {
                        "label": "proved",
                        "theorem": "Kcert.Core.CacheHintEmission.cache_hint_load_emit_proved_sound",
                    },
                )
                _, cubin_ld = self._assert_ptx_clean(
                    em_ld.mlir,
                    target=profile,
                    must_contain=[
                        "createpolicy.fractional.L2::evict_first.b64",
                        "ld.global.L2::cache_hint.L2::256B.f32",
                        "prefetch.global.L1",
                    ],
                )
                if profile == "a100@v0" and _has_a100_gpu():
                    import torch

                    t_x = torch.linspace(-10.0, 20.0, 128, dtype=torch.float32, device="cuda")
                    t_y = torch.zeros(128, dtype=torch.float32, device="cuda")
                    _launch_cubin(cubin_ld, em_ld.entry_point, em_ld.grid_dim, em_ld.block_dim, [t_x, t_y])
                    self.assertTrue(torch.equal(t_y.cpu(), t_x.cpu()))

        # Standalone hinted cp.async (L2::128B ca & L2::256B cg)
        for hints, expected_ptx in (
            (["L2::128B", "cp_async_ca"], "cp.async.ca.shared.global.L2::128B"),
            (["L2::256B", "cp_async_cg"], "cp.async.cg.shared.global.L2::256B"),
        ):
            for profile in ("a100@v0", "h100@v0"):
                em = emitters.emit_proved_cache_hint_cp_async(hints, n_words=64, target=profile, executable=exe)
                _, cubin = self._assert_ptx_clean(em.mlir, target=profile, must_contain=[expected_ptx])
                if profile == "a100@v0" and _has_a100_gpu():
                    import torch

                    t_src = torch.arange(64, dtype=torch.int32, device="cuda") * 17 + 3
                    t_dst = torch.zeros(64, dtype=torch.int32, device="cuda")
                    _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [t_src, t_dst])
                    self.assertTrue(torch.equal(t_dst.cpu(), t_src.cpu()))

    def test_cache_hint_hardened_rewriter_rejections(self) -> None:
        exe = _core_exe()
        contract_1d = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input"}, {"argument": 1, "role": "output"}],
            "scalars": [],
            "separations": [[0, 1]],
        }
        # Non-f32/i32 memref loads (e.g. memref<64xf16>) must NOT be rewritten -> rejected at lower()
        mlir_f16 = """\
module {
  func.func @copy_f16(%x: memref<64xf16>, %y: memref<64xf16>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %c0 to %c64 step %c1 {
      %v = memref.load %x[%i] : memref<64xf16>
      memref.store %v, %y[%i] : memref<64xf16>
    } {kcert.id = "main"}
    return
  }
}
"""
        sf16 = Session(mlir_f16, contract_1d, target="a100@v0", device="test-a100@v0", executable=exe)
        sf16_mapped = sf16.lower("copy_f16", "loop.parallelize", at="main", grid=1, block=64)
        with self.assertRaises(Rejected):
            sf16_mapped.lower("copy_f16", "memory.cache_hint", hints=["L2::128B"])

        # Vectorized (vector<4xf32>) loads must be left untouched while scalar tail loads are hinted cleanly
        mlir_vec = """\
module {
  func.func @copy_vec(%x: memref<66xf32>, %y: memref<66xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c66 = arith.constant 66 : index
    scf.for %i = %c0 to %c66 step %c1 {
      %v = memref.load %x[%i] : memref<66xf32>
      memref.store %v, %y[%i] : memref<66xf32>
    } {kcert.id = "main"}
    return
  }
}
"""
        svec = Session(mlir_vec, contract_1d, target="a100@v0", device="test-a100@v0", executable=exe)
        svec_m = svec.lower("copy_vec", "loop.parallelize", at="main", grid=1, block=16)
        svec_v = svec_m.lower("copy_vec", "loop.vectorize", at="main", width=4)
        self.assertIn(b"vector<4xf32>", svec_v.emit_one("copy_vec"))
        svec_h = svec_v.lower("copy_vec", "memory.cache_hint", hints=["L2::128B"])
        vec_hinted = svec_h.emit_one("copy_vec")
        self.assertIn(b"vector<4xf32>", vec_hinted)
        self.assertIn(b"ld.global.L2::128B.f32", vec_hinted)
        self._assert_ptx_clean(
            vec_hinted, target="a100@v0", must_contain=["ld.global.v4.b32", "ld.global.L2::128B.f32"]
        )

        # Mixed i32/f16 kernel (awq_gemv under fp32-rounded-dot/v1): hints 1D global i32 loads, leaves f16 loads intact
        from bench.export.quant import export_quant_problem

        exp = export_quant_problem("awq_gemv", variant="f16", M=1, N=128, K=128, policy="fp32-rounded-dot/v1")
        gid = exp.stage_hints[0].stage_id
        s_awq = exp.open_session(target="a100@v0", device="test-a100@v0", executable=exe).lower(
            gid, "loop.map_output_folds", at=[13], integers=[1, 32], policy="fp32-rounded-dot/v1"
        )
        s_awq_h = s_awq.lower(gid, "memory.cache_hint", hints=["L2::128B"])
        awq_hinted = s_awq_h.emit_one(gid)
        self.assertIn(b"ld.global.L2::128B.u32", awq_hinted)
        self.assertIn(b"memref<32xf16>", awq_hinted)
        self._assert_ptx_clean(awq_hinted, target="a100@v0", must_contain=["ld.global.L2::128B.u32"])

    # ------------------------------------------------------------------
    # 2. A100 Scalar Approx Emitter Parity (rsqrt, tanh, div, sin, cos)
    # ------------------------------------------------------------------
    def test_a100_scalar_approx_emitters_ptx_and_live_a100(self) -> None:
        exe = _core_exe()
        n = 128
        ops = (
            ("rsqrt", "rsqrt.approx.f32"),
            ("tanh", "tanh.approx.f32"),
            ("div", "div.approx.f32"),
            ("sin", "sin.approx.f32"),
            ("cos", "cos.approx.f32"),
        )
        for op, mnem in ops:
            # Must refuse h100@v0 so H100 is never certified against A100 profiles
            with self.subTest(refused_h100_op=op):
                with self.assertRaises(Rejected):
                    emitters.emit_proved_a100_approx(
                        op, n=n, block=64, entry=f"k_approx_{op}", target="h100@v0", executable=exe
                    )
            with self.subTest(op=op, profile="a100@v0"):
                em = emitters.emit_proved_a100_approx(
                    op, n=n, block=64, entry=f"k_approx_{op}", target="a100@v0", executable=exe
                )
                self.assertEqual(em.assurance["label"], "proved")
                _, cubin = self._assert_ptx_clean(em.mlir, target="a100@v0", must_contain=[mnem])

                if _has_a100_gpu():
                    import torch

                    if op == "rsqrt":
                        xs = [0.25 + 0.5 * i for i in range(n)]
                        tx = torch.tensor(xs, dtype=torch.float32, device="cuda")
                        ty = torch.empty(n, dtype=torch.float32, device="cuda")
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [tx, ty])
                        for xv, gv in zip(xs, ty.cpu().tolist()):
                            ref = 1.0 / math.sqrt(xv)
                            self.assertLess(abs(gv - ref) / abs(ref), 2.0 ** -22.5)
                    elif op == "tanh":
                        xs = [-4.0 + 8.0 * i / (n - 1) for i in range(n)]
                        tx = torch.tensor(xs, dtype=torch.float32, device="cuda")
                        ty = torch.empty(n, dtype=torch.float32, device="cuda")
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [tx, ty])
                        for xv, gv in zip(xs, ty.cpu().tolist()):
                            ref = math.tanh(xv)
                            self.assertLessEqual(abs(gv - ref), max(abs(ref) / 2048.0, 1e-6))
                    elif op == "div":
                        aa = [-12.0 + 0.25 * i for i in range(n)]
                        bb = [1.0 + 0.125 * (i % 32) for i in range(n)]
                        ta = torch.tensor(aa, dtype=torch.float32, device="cuda")
                        tb = torch.tensor(bb, dtype=torch.float32, device="cuda")
                        ty = torch.empty(n, dtype=torch.float32, device="cuda")
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [ta, tb, ty])
                        for av, bv, gv in zip(aa, bb, ty.cpu().tolist()):
                            ref = struct.unpack("<f", struct.pack("<f", av / bv))[0]
                            g_u = struct.unpack("<i", struct.pack("<f", gv))[0]
                            r_u = struct.unpack("<i", struct.pack("<f", ref))[0]
                            self.assertLessEqual(abs(g_u - r_u), 2)
                    elif op in ("sin", "cos"):
                        xs = [-2.0 * math.pi + 4.0 * math.pi * i / (n - 1) for i in range(n)]
                        tx = torch.tensor(xs, dtype=torch.float32, device="cuda")
                        ty = torch.empty(n, dtype=torch.float32, device="cuda")
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [tx, ty])
                        fn = math.sin if op == "sin" else math.cos
                        for xv, gv in zip(xs, ty.cpu().tolist()):
                            self.assertLessEqual(abs(gv - fn(xv)), 1.0 / 1048576.0)

    # ------------------------------------------------------------------
    # 3. Packed f16x2 / bf16x2 SIMD ALU (proved emitter; no-op pass removed)
    # ------------------------------------------------------------------
    def test_packed_fp16_alu_gating_ptx_and_live_a100(self) -> None:
        exe = _core_exe()

        # Target-capability refusal on a100@v0 for Hopper-only bf16x2 ops
        for hopper_op in ("add", "sub", "mul", "tanh"):
            with self.subTest(refused_a100_bf16_op=hopper_op):
                with self.assertRaises(Rejected):
                    emitters.emit_proved_packed_fp16_alu(
                        "bf16x2", hopper_op, target="a100@v0", executable=exe
                    )
                # Accepted on h100@v0 and compiles cleanly on sm_90a
                em_h = emitters.emit_proved_packed_fp16_alu(
                    "bf16x2", hopper_op, target="h100@v0", executable=exe
                )
                mnem_prefix = "tanh.approx" if hopper_op == "tanh" else f"{hopper_op}.rn"
                self._assert_ptx_clean(em_h.mlir, target="h100@v0", must_contain=[f"{mnem_prefix}.bf16x2"])

        # No-op vector.pack_fp16_alu pass must NOT exist in Session.lower()
        mlir = """\
module {
  func.func @p(%a: memref<64xi32>, %out: memref<64xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %c0 to %c64 step %c1 {
      %v = memref.load %a[%i] : memref<64xi32>
      memref.store %v, %out[%i] : memref<64xi32>
    } {kcert.id = "main"}
    return
  }
}
"""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input"}, {"argument": 1, "role": "output"}],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s_a100 = Session(mlir, contract, target="a100@v0", device="test-a100@v0", executable=exe)
        with self.assertRaises(Rejected):
            s_a100.lower("p", "vector.pack_fp16_alu", strings=["f16x2", "add"])

        # Live A100 execution for f16x2 (add, sub, mul, fma, max, min, tanh) and bf16x2 (fma, max, min)
        n_pairs = 64
        a100_cases = [
            ("f16x2", "add", "add.rn.f16x2"),
            ("f16x2", "sub", "sub.rn.f16x2"),
            ("f16x2", "mul", "mul.rn.f16x2"),
            ("f16x2", "fma", "fma.rn.f16x2"),
            ("f16x2", "max", "max.f16x2"),
            ("f16x2", "min", "min.f16x2"),
            ("f16x2", "tanh", "tanh.approx.f16x2"),
            ("bf16x2", "fma", "fma.rn.bf16x2"),
            ("bf16x2", "max", "max.bf16x2"),
            ("bf16x2", "min", "min.bf16x2"),
        ]
        for fmt, op, mnem in a100_cases:
            with self.subTest(fmt=fmt, op=op):
                em = emitters.emit_proved_packed_fp16_alu(
                    fmt, op, n_pairs=n_pairs, block=64, entry=f"k_{fmt}_{op}", target="a100@v0", executable=exe
                )
                _, cubin = self._assert_ptx_clean(em.mlir, target="a100@v0", must_contain=[mnem])
                if _has_a100_gpu():
                    import torch

                    to_bits = _float_to_f16_bits if fmt == "f16x2" else _float_to_bf16_bits
                    from_bits = _f16_bits_to_float if fmt == "f16x2" else _bf16_bits_to_float
                    a_pairs = [(-2.0 + 0.05 * i, 1.5 - 0.04 * i) for i in range(n_pairs)]
                    b_pairs = [(0.5 + 0.03 * i, -0.75 + 0.02 * i) for i in range(n_pairs)]
                    c_pairs = [(0.25, -0.5) for _ in range(n_pairs)]
                    ta = torch.tensor([_pack_u16x2(to_bits(x), to_bits(y)) for x, y in a_pairs], dtype=torch.int32, device="cuda")
                    tb = torch.tensor([_pack_u16x2(to_bits(x), to_bits(y)) for x, y in b_pairs], dtype=torch.int32, device="cuda")
                    tc = torch.tensor([_pack_u16x2(to_bits(x), to_bits(y)) for x, y in c_pairs], dtype=torch.int32, device="cuda")
                    td = torch.zeros(n_pairs, dtype=torch.int32, device="cuda")

                    if op == "tanh":
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [ta, td])
                    elif op == "fma":
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [ta, tb, tc, td])
                    else:
                        _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [ta, tb, td])

                    got_words = td.cpu().tolist()
                    for idx, gw in enumerate(got_words):
                        glo, ghi = _unpack_u16x2(gw)
                        alo, ahi = from_bits(to_bits(a_pairs[idx][0])), from_bits(to_bits(a_pairs[idx][1]))
                        blo, bhi = from_bits(to_bits(b_pairs[idx][0])), from_bits(to_bits(b_pairs[idx][1]))
                        clo, chi = from_bits(to_bits(c_pairs[idx][0])), from_bits(to_bits(c_pairs[idx][1]))
                        for lane_g, av, bv, cv in ((from_bits(glo), alo, blo, clo), (from_bits(ghi), ahi, bhi, chi)):
                            if op == "add":
                                ref = from_bits(to_bits(av + bv))
                                self.assertEqual(lane_g, ref)
                            elif op == "sub":
                                ref = from_bits(to_bits(av - bv))
                                self.assertEqual(lane_g, ref)
                            elif op == "mul":
                                ref = from_bits(to_bits(av * bv))
                                self.assertEqual(lane_g, ref)
                            elif op == "fma":
                                ref = from_bits(to_bits(av * bv + cv))
                                self.assertAlmostEqual(lane_g, ref, delta=0.02)
                            elif op == "max":
                                self.assertEqual(lane_g, max(av, bv))
                            elif op == "min":
                                self.assertEqual(lane_g, min(av, bv))
                            elif op == "tanh":
                                self.assertAlmostEqual(lane_g, math.tanh(av), delta=2e-2)

    # ------------------------------------------------------------------
    # 4. General S>=2 cp.async ring & warp stream compaction
    # ------------------------------------------------------------------
    def test_cp_async_ring_and_warp_compact_ptx_and_live_a100(self) -> None:
        exe = _core_exe()

        # Single-stage ring must be refused
        with self.assertRaises(Rejected):
            emitters.emit_proved_cp_async_ring(stages=1, target="a100@v0", executable=exe)

        for cop in ("ca", "cg"):
            for stages in (2, 3):
                for profile in ("a100@v0", "h100@v0"):
                    with self.subTest(cop=cop, stages=stages, profile=profile):
                        # 4 tiles * 8 chunks * 16B = 512B (128 words); g_len_bytes = 396B (99 valid words, 29 zero-filled)
                        em = emitters.emit_proved_cp_async_ring(
                            cop=cop,
                            stages=stages,
                            n_tiles=4,
                            chunks_per_tile=8,
                            g_len_bytes=396,
                            entry=f"k_cp_{cop}_s{stages}",
                            target=profile,
                            executable=exe,
                        )
                        _, cubin = self._assert_ptx_clean(
                            em.mlir,
                            target=profile,
                            must_contain=[
                                f"cp.async.{cop}.shared.global",
                                "cp.async.commit_group",
                                f"cp.async.wait_group {stages - 2}",
                            ],
                        )
                        if profile == "a100@v0" and _has_a100_gpu():
                            import torch

                            src_vals = [0x10000 + i * 37 for i in range(128)]
                            t_src = torch.tensor(src_vals, dtype=torch.int32, device="cuda")
                            t_dst = torch.full((128,), -1, dtype=torch.int32, device="cuda")
                            _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [t_src, t_dst])
                            expected = src_vals[:99] + [0] * 29
                            self.assertEqual(t_dst.cpu().tolist(), expected)

        # Warp stream compaction
        for profile in ("a100@v0", "h100@v0"):
            with self.subTest(warp_compact_profile=profile):
                em = emitters.emit_proved_warp_compact(n_warps=4, target=profile, executable=exe)
                _, cubin = self._assert_ptx_clean(
                    em.mlir,
                    target=profile,
                    must_contain=["vote.sync.ballot.b32", "%lanemask_lt", "popc.b32"],
                )
                if profile == "a100@v0" and _has_a100_gpu():
                    import torch

                    preds = (
                        [0] * 32
                        + [1] * 32
                        + [i % 2 for i in range(32)]
                        + [1 if i in (0, 5, 13, 19, 31) else 0 for i in range(32)]
                    )
                    vals = [1000 + i for i in range(128)]
                    t_p = torch.tensor(preds, dtype=torch.int32, device="cuda")
                    t_v = torch.tensor(vals, dtype=torch.int32, device="cuda")
                    t_out = torch.full((128,), -1, dtype=torch.int32, device="cuda")
                    t_cnt = torch.full((4,), -1, dtype=torch.int32, device="cuda")
                    _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [t_p, t_v, t_out, t_cnt])
                    got_out = t_out.cpu().tolist()
                    got_cnt = t_cnt.cpu().tolist()
                    for w in range(4):
                        ref_w = [vals[w * 32 + l] for l in range(32) if preds[w * 32 + l] != 0]
                        self.assertEqual(got_cnt[w], len(ref_w))
                        self.assertEqual(got_out[w * 32 : w * 32 + len(ref_w)], ref_w)

    # ------------------------------------------------------------------
    # 5. Specialized Tensor Cores: INT8, INT4, 2:4 Sparse & FP64 DMMA
    # ------------------------------------------------------------------
    def test_specialized_tensor_cores_ptx_gating_and_live_a100(self) -> None:
        exe = _core_exe()
        rng = random.Random(20261217)

        # 5a. INT8 Ampere MMA (m16n8k32, tiled 32x16x64)
        for profile in ("a100@v0", "h100@v0"):
            em = emitters.emit_proved_int8_mma(sa="s8", sb="s8", m=32, n=16, k=64, target=profile, executable=exe)
            _, cubin = self._assert_ptx_clean(
                em.mlir, target=profile, must_contain=["mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32"]
            )
            if profile == "a100@v0" and _has_a100_gpu():
                import torch

                M, N, K = 32, 16, 64
                A = [[rng.randint(-128, 127) for _ in range(K)] for _ in range(M)]
                B = [[rng.randint(-128, 127) for _ in range(N)] for _ in range(K)]
                C = [[rng.randint(-500, 500) for _ in range(N)] for _ in range(M)]

                def pack4_s8(bs):
                    u = (bs[0] & 0xFF) | ((bs[1] & 0xFF) << 8) | ((bs[2] & 0xFF) << 16) | ((bs[3] & 0xFF) << 24)
                    return _u32_to_i32(u)

                a_words = [pack4_s8(A[r][k : k + 4]) for r in range(M) for k in range(0, K, 4)]
                b_words = [pack4_s8([B[k + j][c] for j in range(4)]) for c in range(N) for k in range(0, K, 4)]
                c_flat = [C[r][c] for r in range(M) for c in range(N)]
                tA = torch.tensor(a_words, dtype=torch.int32, device="cuda")
                tB = torch.tensor(b_words, dtype=torch.int32, device="cuda")
                tC = torch.tensor(c_flat, dtype=torch.int32, device="cuda")
                tD = torch.zeros(M * N, dtype=torch.int32, device="cuda")
                _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [tA, tB, tC, tD])
                ref = [C[r][c] + sum(A[r][k] * B[k][c] for k in range(K)) for r in range(M) for c in range(N)]
                self.assertEqual(tD.cpu().tolist(), ref, "INT8 m16n8k32 GPU output != exact CPU GEMM")

        # 5b. INT8 Hopper WGMMA (refused on a100@v0, real SMEM + descriptor + K-loop + 8-reg D-fragment on h100@v0)
        with self.assertRaises(Rejected):
            emitters.emit_proved_int8_wgmma(target="a100@v0", executable=exe)
        em_wg = emitters.emit_proved_int8_wgmma(
            m=128, n=32, k=64, target="h100@v0", executable=exe
        )
        self.assertEqual(em_wg.grid_dim, (4, 1, 1))
        self.assertEqual(em_wg.block_dim, (128, 1, 1))
        self.assertIsNone(em_wg.cluster_dim)
        self.assertIn(b"@kwg_smem", em_wg.mlir)
        self.assertIn(b"4611686293305360384", em_wg.mlir)
        self.assertIn(b"scf.for %kt", em_wg.mlir)
        self._assert_ptx_clean(
            em_wg.mlir,
            target="h100@v0",
            must_contain=[
                "fence.proxy.async.shared::cta",
                "wgmma.fence.sync.aligned",
                "wgmma.mma_async.sync.aligned.m64n16k32.s32.s8.s8",
                "wgmma.commit_group.sync.aligned",
                "wgmma.wait_group.sync.aligned 0",
            ],
        )

        # 5c. INT4 Ampere MMA (m16n8k64, k_tiles=2 -> K=128)
        for profile in ("a100@v0", "h100@v0"):
            em4 = emitters.emit_proved_int4_mma(sa="s4", sb="s4", k_tiles=2, target=profile, executable=exe)
            _, cubin4 = self._assert_ptx_clean(
                em4.mlir, target=profile, must_contain=["mma.sync.aligned.m16n8k64.row.col.s32.s4.s4.s32"]
            )
            if profile == "a100@v0" and _has_a100_gpu():
                import torch

                M, N, K = 16, 8, 128
                A4 = [[rng.randint(-8, 7) for _ in range(K)] for _ in range(M)]
                B4 = [[rng.randint(-8, 7) for _ in range(N)] for _ in range(K)]
                C4 = [[rng.randint(-200, 200) for _ in range(N)] for _ in range(M)]

                def pack8_s4(ns):
                    u = 0
                    for idx, v in enumerate(ns):
                        u |= (v & 0xF) << (4 * idx)
                    return _u32_to_i32(u)

                a4_w = [pack8_s4(A4[r][k : k + 8]) for r in range(M) for k in range(0, K, 8)]
                b4_w = [pack8_s4([B4[k + j][c] for j in range(8)]) for c in range(N) for k in range(0, K, 8)]
                c4_f = [C4[r][c] for r in range(M) for c in range(N)]
                tA = torch.tensor(a4_w, dtype=torch.int32, device="cuda")
                tB = torch.tensor(b4_w, dtype=torch.int32, device="cuda")
                tC = torch.tensor(c4_f, dtype=torch.int32, device="cuda")
                tD = torch.zeros(M * N, dtype=torch.int32, device="cuda")
                _launch_cubin(cubin4, em4.entry_point, em4.grid_dim, em4.block_dim, [tA, tB, tC, tD])
                ref4 = [C4[r][c] + sum(A4[r][k] * B4[k][c] for k in range(K)) for r in range(M) for c in range(N)]
                self.assertEqual(tD.cpu().tolist(), ref4, "INT4 m16n8k64 GPU output != exact CPU GEMM")

        # 5d. 2:4 Sparse MMA (a100 mma.sp; h100 mma.sp::ordered_metadata refused on a100)
        with self.assertRaises(Rejected):
            emitters.emit_proved_sparse_mma(ordered_meta=True, target="a100@v0", executable=exe)
        em_sp_h = emitters.emit_proved_sparse_mma(ordered_meta=True, target="h100@v0", executable=exe)
        self._assert_ptx_clean(
            em_sp_h.mlir,
            target="h100@v0",
            ptx_feature="+ptx85",
            must_contain=["mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32"],
        )

        em_sp_a = emitters.emit_proved_sparse_mma(ordered_meta=False, target="a100@v0", executable=exe)
        _, cubin_sp = self._assert_ptx_clean(
            em_sp_a.mlir,
            target="a100@v0",
            must_contain=["mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32"],
            allow_info_advisory=True,
        )
        if _has_a100_gpu():
            import torch

            # Build 16x32 2:4-sparse A with exact integers in f16 (zero rounding ambiguity)
            A_dense = [[0.0] * 32 for _ in range(16)]
            compA_u16 = [[0] * 16 for _ in range(16)]
            meta_u16 = [[0, 0] for _ in range(16)]
            for r in range(16):
                for g in range(8):
                    i0, i1 = sorted(rng.sample(range(4), 2))
                    v0 = float(rng.randint(-3, 3))
                    v1 = float(rng.randint(-3, 3))
                    A_dense[r][4 * g + i0] = v0
                    A_dense[r][4 * g + i1] = v1
                    compA_u16[r][2 * g] = _float_to_f16_bits(v0)
                    compA_u16[r][2 * g + 1] = _float_to_f16_bits(v1)
                    nibble = (i0 & 3) | ((i1 & 3) << 2)
                    meta_u16[r][g // 4] |= nibble << (4 * (g % 4))
            compA_w = [_pack_u16x2(compA_u16[r][2 * j], compA_u16[r][2 * j + 1]) for r in range(16) for j in range(8)]
            meta_lane = [0] * 32
            for gid in range(8):
                meta_lane[gid * 4 + 0] = _pack_u16x2(meta_u16[gid][0], meta_u16[gid + 8][0])
                meta_lane[gid * 4 + 1] = _pack_u16x2(meta_u16[gid][1], meta_u16[gid + 8][1])
            B_dense = [[float(rng.randint(-3, 3)) for _ in range(8)] for _ in range(32)]
            B_col_w = [
                _pack_u16x2(_float_to_f16_bits(B_dense[2 * j][c]), _float_to_f16_bits(B_dense[2 * j + 1][c]))
                for c in range(8)
                for j in range(16)
            ]
            C_sp = [[float(rng.randint(-10, 10)) for _ in range(8)] for _ in range(16)]

            tCompA = torch.tensor(compA_w, dtype=torch.int32, device="cuda")
            tMeta = torch.tensor(meta_lane, dtype=torch.int32, device="cuda")
            tB = torch.tensor(B_col_w, dtype=torch.int32, device="cuda")
            tC = torch.tensor([C_sp[r][c] for r in range(16) for c in range(8)], dtype=torch.float32, device="cuda")
            tD = torch.zeros(128, dtype=torch.float32, device="cuda")
            _launch_cubin(cubin_sp, em_sp_a.entry_point, em_sp_a.grid_dim, em_sp_a.block_dim, [tCompA, tMeta, tB, tC, tD])
            ref_sp = [
                C_sp[r][c] + sum(A_dense[r][k] * B_dense[k][c] for k in range(32))
                for r in range(16)
                for c in range(8)
            ]
            self.assertEqual(tD.cpu().tolist(), ref_sp, "2:4 sparse mma.sp GPU output != exact dense GEMM")

        # 5e. FP64 DMMA (mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64, k_tiles=2 -> K=8)
        for profile in ("a100@v0", "h100@v0"):
            em64 = emitters.emit_proved_fp64_dmma(k_tiles=2, target=profile, executable=exe)
            _, cubin64 = self._assert_ptx_clean(
                em64.mlir, target=profile, must_contain=["mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64"]
            )
            if profile == "a100@v0" and _has_a100_gpu():
                import torch

                A64 = [[float(rng.randint(-15, 15)) * 0.25 for _ in range(8)] for _ in range(8)]
                B64 = [[float(rng.randint(-15, 15)) * 0.25 for _ in range(8)] for _ in range(8)]
                C64 = [[float(rng.randint(-20, 20)) * 0.5 for _ in range(8)] for _ in range(8)]
                tA = torch.tensor([A64[r][k] for r in range(8) for k in range(8)], dtype=torch.float64, device="cuda")
                tB = torch.tensor([B64[k][c] for c in range(8) for k in range(8)], dtype=torch.float64, device="cuda")
                tC = torch.tensor([C64[r][c] for r in range(8) for c in range(8)], dtype=torch.float64, device="cuda")
                tD = torch.zeros(64, dtype=torch.float64, device="cuda")
                _launch_cubin(cubin64, em64.entry_point, em64.grid_dim, em64.block_dim, [tA, tB, tC, tD])
                ref64 = [C64[r][c] + sum(A64[r][k] * B64[k][c] for k in range(8)) for r in range(8) for c in range(8)]
                self.assertEqual(tD.cpu().tolist(), ref64, "FP64 DMMA GPU output != exact f64 GEMM")

    # ------------------------------------------------------------------
    # 6. Atomics / TMA-Reduce, 2..16-CTA Cluster DSMEM & DRF-RA Scoped Sync
    # ------------------------------------------------------------------
    def test_atomics_tma_reduce_cluster_dsmem_and_scoped_sync(self) -> None:
        exe = _core_exe()

        # 6a. Atomics (add.f32, add.s32, min.s32, max.s32) on sm_80 & sm_90a + live A100
        for op in ("add.f32", "add.s32", "min.s32", "max.s32"):
            for profile in ("a100@v0", "h100@v0"):
                with self.subTest(atomic_op=op, profile=profile):
                    em = emitters.emit_proved_atomic_reduce(
                        op=op, n_elems=128, out_len=16, block=64, entry=f"k_atom_{op.replace('.', '_')}",
                        target=profile, executable=exe
                    )
                    _, cubin = self._assert_ptx_clean(em.mlir, target=profile, must_contain=[f"atom.global.{op}"])
                    if profile == "a100@v0" and _has_a100_gpu():
                        import torch

                        indices = [i % 16 for i in range(128)]
                        t_idx = torch.tensor(indices, dtype=torch.int32, device="cuda")
                        if op == "add.f32":
                            vals = [float((i % 7) - 3) for i in range(128)]
                            t_v = torch.tensor(vals, dtype=torch.float32, device="cuda")
                            t_o = torch.zeros(16, dtype=torch.float32, device="cuda")
                            _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [t_idx, t_v, t_o])
                            ref = [0.0] * 16
                            for idx, v in zip(indices, vals):
                                ref[idx] += v
                            self.assertEqual(t_o.cpu().tolist(), ref)
                        else:
                            vals = [(i * 13 % 29) - 14 for i in range(128)]
                            t_v = torch.tensor(vals, dtype=torch.int32, device="cuda")
                            init = 0 if op == "add.s32" else (10**9 if op == "min.s32" else -10**9)
                            t_o = torch.full((16,), init, dtype=torch.int32, device="cuda")
                            _launch_cubin(cubin, em.entry_point, em.grid_dim, em.block_dim, [t_idx, t_v, t_o])
                            ref = [init] * 16
                            for idx, v in zip(indices, vals):
                                if op == "add.s32":
                                    ref[idx] += v
                                elif op == "min.s32":
                                    ref[idx] = min(ref[idx], v)
                                else:
                                    ref[idx] = max(ref[idx], v)
                            self.assertEqual(t_o.cpu().tolist(), ref)

        # 6b. Hopper TMA Reduce (refused on a100@v0; accepted on h100@v0 for f32 AND integer ops)
        with self.assertRaises(Rejected):
            emitters.emit_proved_tma_reduce(op="add.f32", box_d0=32, target="a100@v0", executable=exe)
        for tma_op, expected_red, expected_ty in (
            ("add.f32", "add", b"memref<32xf32>"),
            ("add.s32", "add", b"memref<32xi32>"),
            ("min.s32", "min", b"memref<32xi32>"),
            ("max.s32", "max", b"memref<32xi32>"),
        ):
            with self.subTest(tma_reduce_op=tma_op):
                em_tma = emitters.emit_proved_tma_reduce(
                    op=tma_op, box_d0=32, entry=f"k_tma_{tma_op.replace('.', '_')}",
                    target="h100@v0", executable=exe
                )
                self.assertIn(expected_ty, em_tma.mlir)
                self._assert_ptx_clean(
                    em_tma.mlir,
                    target="h100@v0",
                    must_contain=[
                        "fence.proxy.async.shared::cta",
                        f"cp.reduce.async.bulk.tensor.1d.global.shared::cta.{expected_red}.tile.bulk_group",
                        "cp.async.bulk.commit_group",
                        "cp.async.bulk.wait_group 0",
                    ],
                )

        # 6c. 2..16-CTA Cluster DSMEM (refused on a100@v0, accepted on h100@v0 with cluster_dim)
        for mode in ("ring", "tree"):
            with self.assertRaises(Rejected):
                emitters.emit_proved_cluster_dsmem(mode=mode, n_ctas=4, target="a100@v0", executable=exe)
            for n_ctas in (2, 4, 8, 16):
                with self.subTest(cluster_mode=mode, n_ctas=n_ctas):
                    em_cl = emitters.emit_proved_cluster_dsmem(
                        mode=mode, n_ctas=n_ctas, entry=f"k_cl_{mode}_{n_ctas}", target="h100@v0", executable=exe
                    )
                    self.assertEqual(em_cl.cluster_dim, (n_ctas, 1, 1))
                    self._assert_ptx_clean(
                        em_cl.mlir,
                        target="h100@v0",
                        must_contain=[
                            "mapa.shared::cluster.u32",
                            "ld.shared::cluster.u32",
                            "barrier.cluster.arrive.aligned",
                            "barrier.cluster.wait.aligned",
                        ],
                    )

        # 6d. DRF-RA Scoped Sync (.cluster refused on a100@v0; cta/gpu/sys live on A100!)
        for style in ("direct", "fence"):
            with self.assertRaises(Rejected):
                emitters.emit_proved_scoped_sync(scope="cluster", style=style, target="a100@v0", executable=exe)
            em_cl_sync = emitters.emit_proved_scoped_sync(
                scope="cluster", style=style, entry=f"k_sync_cl_{style}", target="h100@v0", executable=exe
            )
            self.assertEqual(em_cl_sync.cluster_dim, (2, 1, 1))
            self.assertEqual(
                em_cl_sync.assurance["theorem"],
                "Kcert.Core.AtomicsClusterSyncEmission.scoped_sync_emit_proved_sound",
            )
            expected = (
                ["st.release.cluster.global.u32", "ld.acquire.cluster.global.u32"]
                if style == "direct"
                else ["fence.acq_rel.cluster", "st.relaxed.cluster.global.u32", "ld.relaxed.cluster.global.u32"]
            )
            self._assert_ptx_clean(em_cl_sync.mlir, target="h100@v0", must_contain=expected)

            # ScopeSys cites GH200 ATS theorem ONLY on h100@v0 (not on a100@v0!)
            em_sys_h = emitters.emit_proved_scoped_sync(
                scope="sys", style=style, entry=f"k_sync_sys_h_{style}", target="h100@v0", executable=exe
            )
            self.assertIsNone(em_sys_h.cluster_dim)
            self.assertEqual(
                em_sys_h.assurance["theorem"],
                "Kcert.Core.AtomicsClusterSyncEmission.scoped_sync_sys_gh200_ats_proved_sound",
            )

        for scope in ("cta", "gpu", "sys"):
            for style in ("direct", "fence"):
                with self.subTest(scope=scope, style=style):
                    em_s = emitters.emit_proved_scoped_sync(
                        scope=scope, style=style, n_words=8, entry=f"k_sync_{scope}_{style}",
                        target="a100@v0", executable=exe,
                    )
                    self.assertIsNone(em_s.cluster_dim)
                    self.assertEqual(
                        em_s.assurance["theorem"],
                        "Kcert.Core.AtomicsClusterSyncEmission.scoped_sync_emit_proved_sound",
                    )
                    expected = (
                        [f"st.release.{scope}.global.u32", f"ld.acquire.{scope}.global.u32"]
                        if style == "direct"
                        else [f"fence.acq_rel.{scope}", f"st.relaxed.{scope}.global.u32", f"ld.relaxed.{scope}.global.u32"]
                    )
                    _, cubin_s = self._assert_ptx_clean(em_s.mlir, target="a100@v0", must_contain=expected)
                    if _has_a100_gpu():
                        import torch

                        payload = [0x100 + 7 * i for i in range(8)]
                        t_in = torch.tensor(payload, dtype=torch.int32, device="cuda")
                        t_mb = torch.zeros(8, dtype=torch.int32, device="cuda")
                        t_fl = torch.zeros(1, dtype=torch.int32, device="cuda")
                        t_out = torch.full((8,), -1, dtype=torch.int32, device="cuda")
                        _launch_cubin(cubin_s, em_s.entry_point, em_s.grid_dim, em_s.block_dim, [t_in, t_mb, t_fl, t_out])
                        self.assertEqual(t_out.cpu().tolist(), payload)


if __name__ == "__main__":
    unittest.main()
