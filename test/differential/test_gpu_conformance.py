#!/usr/bin/env python3
"""Optional live-GPU differential conformance suite comparing A100 execution against KCert's Coq oracle."""
from __future__ import annotations

import copy
import ctypes
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.common import runner as bench_runner
from bench.common import target as bench_target
from kcert import Session
from kcert.launch import CompiledPipeline
from runtime import profiles
from runtime.launch.launch_wrapper import check_cuda, cuda
from runtime import toolchain
from runtime.toolchain import PINS

_CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR = 75
_CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR = 76


def _resolve_toolchain_pins() -> Path:
    env_pins = os.environ.get("KCERT_TOOLCHAIN_PINS")
    if env_pins:
        return Path(env_pins).resolve()
    return PINS


def _find_matching_device() -> tuple[int | None, str]:
    """Return `(cuda_device_ordinal, '')` if a matching GPU & toolchain are ready, else `(None, reason)`."""
    if os.environ.get("KCERT_SKIP_GPU") == "1":
        return None, "KCERT_SKIP_GPU=1"
    if os.environ.get("CUDA_VISIBLE_DEVICES", None) == "":
        return None, "CUDA_VISIBLE_DEVICES is empty"
    if cuda is None:
        return None, "CUDA driver library (libcuda) unavailable"

    pins_file = _resolve_toolchain_pins()
    if not pins_file.is_file():
        return None, f"Toolchain pins file not found: {pins_file}"
    try:
        pins_data = json.loads(pins_file.read_text(encoding="utf-8"))
        resolved = profiles.resolve_pins(pins_data, bench_target.PROFILE)
    except Exception as exc:
        return None, f"Cannot resolve pins for {bench_target.PROFILE}: {exc}"
    for tool_key in ("mlir_opt", "ptxas"):
        try:
            toolchain.tool_path(tool_key, resolved)
        except toolchain.ToolchainError as exc:
            return None, f"Missing {tool_key}: {exc}"

    if cuda.cuInit(0) != 0:
        return None, "cuInit failed"

    cuda.cuDeviceGetCount.argtypes = [ctypes.POINTER(ctypes.c_int)]
    cuda.cuDeviceGetCount.restype = ctypes.c_int
    cuda.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
    cuda.cuDeviceGetName.restype = ctypes.c_int
    if hasattr(cuda, "cuDeviceGetUuid_v2"):
        cuda.cuDeviceGetUuid_v2.argtypes = [ctypes.c_void_p, ctypes.c_int]
        cuda.cuDeviceGetUuid_v2.restype = ctypes.c_int

    count = ctypes.c_int()
    if cuda.cuDeviceGetCount(ctypes.byref(count)) != 0 or count.value <= 0:
        return None, "No visible CUDA devices"

    preferred_uuid: str | None = None
    try:
        preferred_uuid = bench_target.DEVICE
    except Exception:
        preferred_uuid = None

    fallback_dev: int | None = None
    for idx in range(count.value):
        dev = ctypes.c_int()
        if cuda.cuDeviceGet(ctypes.byref(dev), idx) != 0:
            continue
        major = ctypes.c_int()
        minor = ctypes.c_int()
        if (
            cuda.cuDeviceGetAttribute(
                ctypes.byref(major), _CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, dev.value
            )
            != 0
            or cuda.cuDeviceGetAttribute(
                ctypes.byref(minor), _CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, dev.value
            )
            != 0
        ):
            continue
        name_buf = ctypes.create_string_buffer(256)
        if cuda.cuDeviceGetName(name_buf, 256, dev.value) != 0:
            continue
        name = name_buf.value.decode("utf-8", errors="replace")
        if not bench_target.device_matches((major.value, minor.value), name):
            continue
        if preferred_uuid and hasattr(cuda, "cuDeviceGetUuid_v2"):
            uuid_buf = (ctypes.c_ubyte * 16)()
            if cuda.cuDeviceGetUuid_v2(ctypes.byref(uuid_buf), dev.value) == 0:
                uuid_str = "cuda-uuid:" + bytes(uuid_buf).hex()
                if uuid_str == preferred_uuid:
                    return dev.value, ""
        if fallback_dev is None:
            fallback_dev = dev.value

    if fallback_dev is not None:
        return fallback_dev, ""
    return None, f"No visible CUDA device matching profile {bench_target.PROFILE}"


def _allocate_caller_buffers(caller: dict) -> tuple[dict[int, int], dict[int, int]]:
    """Allocate GPU buffers for every caller allocation and upload initial bytes."""
    dev_ptrs: dict[int, int] = {}
    alloc_sizes: dict[int, int] = {}
    for alloc in caller["allocations"]:
        aid = int(alloc["identity"])
        size = int(alloc["size"])
        payload = bytes(alloc["bytes"])
        ptr = ctypes.c_uint64()
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(ptr), size), f"cuMemAlloc alloc {aid}")
        dev_ptrs[aid] = int(ptr.value)
        alloc_sizes[aid] = size
        host_buf = ctypes.create_string_buffer(payload, len(payload))
        check_cuda(cuda.cuMemcpyHtoD_v2(ptr.value, host_buf, len(payload)), f"cuMemcpyHtoD alloc {aid}")
    return dev_ptrs, alloc_sizes


def _free_device_buffers(dev_ptrs: dict[int, int]) -> None:
    for ptr in dev_ptrs.values():
        if ptr:
            cuda.cuMemFree_v2(ptr)


def _bind_caller_inputs(plan, caller: dict, dev_ptrs: dict[int, int]) -> tuple[dict[str, int], dict[str, int]]:
    buffers: dict[str, int] = {}
    scalars: dict[str, int] = {}
    args = caller["arguments"]
    for spec in plan.public_params:
        entry = args[spec.param]
        if spec.kind == "memref":
            buffers[spec.name] = dev_ptrs[int(entry["allocation"])]
        else:
            scalars[spec.name] = int(entry["integer"])
    return buffers, scalars


def _read_back_allocations(caller: dict, dev_ptrs: dict[int, int], alloc_sizes: dict[int, int]) -> list[dict]:
    out_allocs = copy.deepcopy(caller["allocations"])
    for alloc in out_allocs:
        aid = int(alloc["identity"])
        size = alloc_sizes[aid]
        host_buf = ctypes.create_string_buffer(size)
        check_cuda(cuda.cuMemcpyDtoH_v2(host_buf, dev_ptrs[aid], size), f"cuMemcpyDtoH alloc {aid}")
        alloc["bytes"] = list(host_buf.raw)
    return out_allocs


class GpuConformanceTests(unittest.TestCase):
    _device_ordinal: int | None = None
    _pins_path: Path = PINS

    @classmethod
    def setUpClass(cls) -> None:
        dev, reason = _find_matching_device()
        if dev is None:
            raise unittest.SkipTest(reason)
        cls._device_ordinal = dev
        cls._pins_path = _resolve_toolchain_pins()

    def _run_session_on_gpu(self, session: Session, caller: dict) -> list[dict]:
        assert self._device_ordinal is not None
        with bench_target.gpu_lock():
            ctx = ctypes.c_void_p()
            check_cuda(cuda.cuCtxCreate_v2(ctypes.byref(ctx), 0, self._device_ordinal), "cuCtxCreate")
            dev_ptrs: dict[int, int] = {}
            pipeline: CompiledPipeline | None = None
            try:
                with tempfile.TemporaryDirectory() as tmp:
                    receipt = session.build(Path(tmp) / "gpu_build")
                    pipeline = CompiledPipeline.from_build(
                        receipt.manifest_path,
                        pins_path=self._pins_path,
                        compile_cubins=True,
                    )
                    dev_ptrs, alloc_sizes = _allocate_caller_buffers(caller)
                    buffers, scalars = _bind_caller_inputs(pipeline.plan, caller, dev_ptrs)
                    pipeline.launch(buffers, scalars)
                    check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
                    return _read_back_allocations(caller, dev_ptrs, alloc_sizes)
            finally:
                if pipeline is not None:
                    pipeline.close()
                _free_device_buffers(dev_ptrs)
                if ctx.value:
                    cuda.cuCtxDestroy_v2(ctx)

    def test_increment_gpu_matches_oracle(self):
        pkg = ROOT / "bench/micro/compiler_m2/increment"
        source = (pkg / "source.mlir").read_bytes()
        contract = json.loads((pkg / "contract.json").read_text(encoding="utf-8"))
        witness = json.loads((pkg / "witness.json").read_text(encoding="utf-8"))

        s0 = Session(source, contract, witness=witness, target=bench_target.PROFILE)
        s_lowered = (
            s0.lower("increment", "integer.add.swap", at=[3, 1])
            .lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
            .lower("increment", "loop.vectorize", at=[10], width=4)
        )

        caller = copy.deepcopy(witness)
        caller["arguments"][2]["integer"] = 3
        ref = s0.execute(caller, original=True)["allocations"]
        gpu_allocs = self._run_session_on_gpu(s_lowered, caller)
        self.assertEqual(gpu_allocs, ref)

    def test_pointwise_fp32_add_gpu_matches_oracle(self):
        pkg = ROOT / "bench/micro/pointwise_fp32_add"
        source = (pkg / "source.mlir").read_bytes()
        contract = json.loads((pkg / "contract.json").read_text(encoding="utf-8"))
        witness = json.loads((pkg / "witness.json").read_text(encoding="utf-8"))

        s0 = Session(source, contract, witness=witness, target=bench_target.PROFILE)
        s_lowered = s0.lower("pointwise_add", "loop.parallelize", grid=2, block=128)

        ref = s0.execute(witness, original=True)["allocations"]
        gpu_allocs = self._run_session_on_gpu(s_lowered, witness)
        self.assertEqual(gpu_allocs, ref)

    def test_guarded_bfloat_gemv_matches_oracle(self):
        from test_bfloat_gemv import CONTRACT, CORE, SOURCE, caller

        witness = caller()
        session = Session(SOURCE, CONTRACT, witness=witness, target=bench_target.PROFILE,
                          device=bench_target.TARGET_DEVICE, executable=CORE, pins=self._pins_path)
        lowered = session.lower("bfloat_gemv", "floating.bf16-dot.fma", at=[4, 1, 3])
        reference = session.execute(witness, original=True)["allocations"]
        self.assertEqual(self._run_session_on_gpu(lowered, witness), reference)

    def test_guarded_bfloat_gemm_matches_oracle(self):
        import bfloat_gemm

        witness = bfloat_gemm.caller()
        session, lowered = bfloat_gemm.make_sessions(
            witness, bench_target.PROFILE, device=bench_target.TARGET_DEVICE, pins=self._pins_path)
        reference = session.execute(witness, original=True)["allocations"]
        self.assertEqual(bfloat_gemm.check_output(reference), bfloat_gemm.EXPECTED)
        self.assertEqual(self._run_session_on_gpu(lowered, witness), reference)

    def test_bfloat_mma_and_parallel_dots_match_oracle(self):
        from runtime.launch.numerical_observation import matches, prepare_stage
        from test_bfloat_dot_tiles import LINEAR, MMA, POLICY, SITE, STAGE, TREE, open_tile, tile_caller

        target = bench_target.PROFILE
        for pass_name, columns, active_rows in ((MMA, 8, None), (LINEAR, 1, 3), (TREE, 1, 3)):
            with self.subTest(pass_name=pass_name):
                caller = tile_caller(target, columns, active_rows)
                reference = open_tile(target, caller, columns, device=bench_target.TARGET_DEVICE, pins=self._pins_path)
                lowered = reference.lower(STAGE, pass_name, at=SITE, policy=POLICY)
                cells = prepare_stage(lowered, STAGE, caller)
                expected = reference.execute(caller, original=True)["allocations"]
                observed = self._run_session_on_gpu(lowered, caller)
                for original, actual in zip(expected, observed, strict=True):
                    self.assertTrue(matches(lowered, caller, original, actual["bytes"], cells))
                if pass_name != MMA:
                    # Publishing the split reference fails this cancellation test.
                    self.assertEqual(bytes(observed[2]["bytes"][:4]), bytes(4))
                    self.assertNotEqual(expected[2]["bytes"][:4], observed[2]["bytes"][:4])
                    self.assertEqual(bytes(observed[2]["bytes"][4:8]),
                                     struct.pack("<f", 1 if pass_name == LINEAR else 0))

    def test_multistage_internal_buffer_gpu_matches_oracle(self):
        pipe_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<8xi32>, %out: memref<8xi32>) {
            %c8 = arith.constant 8 : index
            %t = memref.alloc() : memref<8xi32>
            func.call @add1(%x, %t, %c8) {kcert.stage = "add1"} : (memref<8xi32>, memref<8xi32>, index) -> ()
            func.call @mul2(%t, %out, %c8) {kcert.stage = "mul2"} : (memref<8xi32>, memref<8xi32>, index) -> ()
            return
          }
          func.func @add1(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<8xi32>
            }
            return
          }
          func.func @mul2(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              %r = arith.muli %v, %k2 : i32
              memref.store %r, %b[%i] : memref<8xi32>
            }
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        in_payload = struct.pack("<8i", 1, 2, 3, 4, 5, 6, 7, 8)
        out_payload = bytes([0xA5]) * 32
        guard = [0xD0] * 16
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
            ],
            "allocations": [
                {
                    "identity": 0,
                    "base": 1 << 36,
                    "virtual_base": 1 << 36,
                    "size": len(in_payload) + len(guard),
                    "live": True,
                    "readable": True,
                    "writable": False,
                    "bytes": list(in_payload) + guard,
                },
                {
                    "identity": 1,
                    "base": 2 << 36,
                    "virtual_base": 2 << 36,
                    "size": len(out_payload) + len(guard),
                    "live": True,
                    "readable": False,
                    "writable": True,
                    "bytes": list(out_payload) + guard,
                },
            ],
        }
        s0 = Session(pipe_mlir, contract, witness=caller, target=bench_target.PROFILE)
        s_lowered = (
            s0.lower("add1", "loop.parallelize", grid=1, block=8)
            .lower("mul2", "loop.parallelize", grid=1, block=8)
        )
        ref = s0.execute(caller, original=True)["allocations"]
        gpu_allocs = self._run_session_on_gpu(s_lowered, caller)
        self.assertEqual(gpu_allocs, ref)
        out_vals = list(struct.unpack("<8i", bytes(gpu_allocs[1]["bytes"][:32])))
        self.assertEqual(out_vals, [(i + 1) * 2 for i in range(1, 9)])

    def test_bench_runner_gpu_latency_measurement(self):
        assert self._device_ordinal is not None
        pkg = ROOT / "bench/micro/compiler_m2/increment"
        source = (pkg / "source.mlir").read_bytes()
        contract = json.loads((pkg / "contract.json").read_text(encoding="utf-8"))
        witness = json.loads((pkg / "witness.json").read_text(encoding="utf-8"))

        ctx = ctypes.c_void_p()
        check_cuda(cuda.cuCtxCreate_v2(ctypes.byref(ctx), 0, self._device_ordinal), "cuCtxCreate")
        dev_ptrs: dict[int, int] = {}
        try:
            caller = copy.deepcopy(witness)
            caller["arguments"][2]["integer"] = 3
            dev_ptrs, alloc_sizes = _allocate_caller_buffers(caller)
            # runner.run_program acquires bench_target.gpu_lock() internally
            result = bench_runner.run_program(
                source,
                contract,
                name="increment_gpu_bench",
                target=bench_target.PROFILE,
                witness=witness,
                schedule=lambda s: (
                    s.lower("increment", "integer.add.swap", at=[3, 1])
                    .lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
                    .lower("increment", "loop.vectorize", at=[10], width=4)
                ),
                mode="bench",
                pins=self._pins_path,
                inputs={
                    "buffers": {0: dev_ptrs[0], 1: dev_ptrs[1]},
                    "scalars": {2: 3},
                },
                warmup=1,
                reps=3,
            )
            self.assertTrue(result.replay_verified)
            self.assertEqual(result.cubin_paths, ())
            self.assertEqual(result.extra["cubin_count"], 1)
            self.assertGreater(result.extra["cubin_bytes"], 0)
            self.assertIsNotNone(result.latency_ms)
            assert result.latency_ms is not None
            self.assertGreater(result.latency_ms, 0.0)
            gpu_allocs = _read_back_allocations(caller, dev_ptrs, alloc_sizes)
            ref = Session(source, contract, witness=witness, target=bench_target.PROFILE).execute(
                caller, original=True
            )["allocations"]
            self.assertEqual(gpu_allocs, ref)
        finally:
            _free_device_buffers(dev_ptrs)
            if ctx.value:
                cuda.cuCtxDestroy_v2(ctx)


if __name__ == "__main__":
    unittest.main()
