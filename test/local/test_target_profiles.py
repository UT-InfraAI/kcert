#!/usr/bin/env python3
"""Target profile selection (#562): the a100@v0 profile reproduces the earlier A100 recipe.

The h100@v0 profile (#577) selects sm_90a with the same toolkit."""
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime import profiles  # noqa: E402
from runtime.backend import mlir_nvvm  # noqa: E402
from runtime.deploy import cubin_inspector  # noqa: E402

EXECUTABLE = ROOT / "outputs/public/source_core"
EXAMPLE_HOST = ROOT / "docs/hosts/example"
TARGET = {"fragment": "gpu-core-int/v1", "profile": "a100-core-int/v1", "architecture": "sm_80",
          "device": "d", "backend": "nvptx", "abi": "nvptx64-canonical-index64/v1",
          "recipe": "nvptx64-static-int-llvm22.1.8/v1"}


PTX = b""".version 8.0
.target sm_80
.address_size 64
.visible .entry relu(
.param .u64 .ptr .align 1 input,
.param .u64 .ptr .align 1 output
) {
ld.global.b32 %r0, [%rd0];
setp.le.f32 %p0, %r0, 0f00000000;
selp.f32 %r1, 0f00000000, %r0, %p0;
st.global.b32 [%rd1], %r1;
ret;
}
"""


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class DefaultProfileTests(unittest.TestCase):
    def test_backend_recipe_equals_the_earlier_a100_recipe(self):
        self.assertEqual(profiles.DEFAULT_PROFILE, "a100@v0")
        self.assertEqual(profiles.PROFILE_IDS, ("a100@v0", "h100@v0"))
        self.assertEqual(mlir_nvvm.LOWERING_PIPELINE,
            "builtin.module(nvvm-attach-target{chip=sm_80 features=+ptx80 O=3 fast=false ftz=false},"
            "gpu.module(convert-scf-to-cf,convert-gpu-to-nvvm{use-bare-ptr-memref-call-conv=true},"
            "reconcile-unrealized-casts))")
        self.assertEqual(mlir_nvvm.lowering_pipeline("range", "a100@v0"), mlir_nvvm.lowering_pipeline("range"))
        self.assertEqual(mlir_nvvm.PTXAS_FLAGS, ["-arch=sm_80", "-O3", "--fmad=false"])
        self.assertEqual(mlir_nvvm.ptxas_flags("a100@v0"), mlir_nvvm.PTXAS_FLAGS)
        self.assertEqual(mlir_nvvm.PINNED_LIBDEVICE_SHA256,
                         "8c593e48547f85458b6bfbed93a2e6b05484644ccc6b429bb0d8424e06a68b6c")

    def test_inspector_limits_equal_the_earlier_constants(self):
        self.assertEqual(
            (cubin_inspector.MAX_REGISTERS_PER_THREAD, cubin_inspector.MAX_REGISTERS_PER_SM,
             cubin_inspector.STATIC_SMEM_LIMIT, cubin_inspector.MAX_SMEM_PER_BLOCK, cubin_inspector.MAX_SMEM_PER_SM,
             cubin_inspector.MAX_THREADS_PER_BLOCK, cubin_inspector.MAX_BLOCK_DIM_X, cubin_inspector.MAX_BLOCK_DIM_Y,
             cubin_inspector.MAX_BLOCK_DIM_Z, cubin_inspector.MAX_GRID_DIM_X, cubin_inspector.MAX_GRID_DIM_Y,
             cubin_inspector.MAX_GRID_DIM_Z, cubin_inspector.MAX_STACK_BYTES_PER_THREAD,
             cubin_inspector.MAX_LOCAL_BYTES_PER_THREAD),
            (255, 65536, 49152, 166912, 167936, 1024, 1024, 1024, 64, 2147483647, 65535, 65535, 65536, 524288))

    def test_limits_equal_the_rocq_profile_text(self):
        for name, prefix in (("a100@v0", "a100"), ("h100@v0", "h100")):
            with self.subTest(profile=name):
                directory = ROOT / f"src/spec/profiles/{prefix}_v0"
                text = "".join((directory / f).read_text() for f in ("Limits.v", "Resources.v", "Launch.v"))
                defined = {key: int(value) for key, value in re.findall(r"Definition (\w+) : Z := (\d+)\.", text)}
                limits = profiles.profile(name)["limits"]
                self.assertEqual(limits["optin_workgroup_bytes_per_block"], defined["max_smem_per_block"])
                self.assertEqual(limits["workgroup_bytes_per_sm"], defined["max_smem_per_sm"])
                self.assertEqual(limits["static_workgroup_bytes"], defined["static_smem_limit"])
                self.assertEqual(limits["registers_per_thread"], defined["max_registers_per_thread"])
                self.assertEqual(limits["registers_per_block"], defined["max_registers_per_sm"])
                self.assertEqual(limits["local_bytes_per_thread"], defined[f"{prefix}_maximum_local_bytes_thread"])
                self.assertEqual(limits["stack_bytes_per_thread"], defined[f"{prefix}_stack_bytes_thread_policy"])
                self.assertEqual(limits["block_dim"], [defined["max_block_dim_x"], defined["max_block_dim_y"], defined["max_block_dim_z"]])
                self.assertEqual(limits["block_threads"], defined["max_threads_per_block"])
                self.assertEqual(limits["grid_dim"], [defined["max_grid_dim_x"], defined["max_grid_dim_y"], defined["max_grid_dim_z"]])
                # The occupancy limits of runtime/build/occupancy.py (#600).
                self.assertEqual(limits["resident_warps_per_sm"], defined["max_resident_warps_per_sm"])
                self.assertEqual(limits["resident_blocks_per_sm"], defined["max_resident_blocks_per_sm"])
                self.assertEqual(limits["workgroup_reserved_bytes_per_block"], defined["smem_reserved_by_cuda"])

    def test_target_selection_maps_to_its_profile(self):
        self.assertEqual(profiles.profile_for_target(TARGET), "a100@v0")
        self.assertEqual(profiles.profile_for_target({**TARGET, "profile": "a100-core-scalar-fp/v1"}), "a100@v0")
        self.assertEqual(profiles.profile_for_description({"target": TARGET, "target_profile": "a100@v0"}), "a100@v0")
        self.assertEqual(mlir_nvvm.binding_profile({"entry_point": "relu"}), "a100@v0")
        for target in (None, {}, {**TARGET, "profile": "h100-core-int/v1"}, {**TARGET, "architecture": "sm_90"},
                       {**TARGET, "profile": "b200-core-int/v1"}):
            with self.subTest(target=target), self.assertRaises(ValueError):
                profiles.profile_for_target(target)
        with self.assertRaises(ValueError):
            profiles.profile_for_description({"target": TARGET, "target_profile": "h100@v0"})
        with self.assertRaisesRegex(ValueError, "no admitted profile"):
            mlir_nvvm.binding_profile({"target": {**TARGET, "architecture": "sm_90"}})
        for name in ("b200@v0", "", None, "A100@V0", "H100@V0"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                profiles.profile(name)

    def test_device_checks(self):
        self.assertTrue(profiles.device_matches("a100@v0", (8, 0), "NVIDIA A100 80GB PCIe"))
        self.assertFalse(profiles.device_matches("a100@v0", (8, 6), "NVIDIA A100 80GB PCIe"))
        self.assertFalse(profiles.device_matches("a100@v0", (8, 0), "NVIDIA A30"))
        with self.assertRaisesRegex(ValueError, "differs from the A100 profile"):
            profiles.native_device_profile({"target": TARGET}, (9, 0), "NVIDIA H100")
        self.assertTrue(profiles.device_matches("h100@v0", (9, 0), "NVIDIA H100 80GB HBM3"))
        self.assertTrue(profiles.device_matches("h100@v0", (9, 0), "NVIDIA H200"))
        self.assertFalse(profiles.device_matches("h100@v0", (8, 0), "NVIDIA H100 80GB HBM3"))
        self.assertFalse(profiles.device_matches("h100@v0", (8, 0), "NVIDIA A100-SXM4-80GB"))

    def test_validate_ptx_uses_the_profile_target(self):
        mlir_nvvm.validate_ptx(PTX, "relu", ["input:pointer", "output:pointer"], profile="a100@v0")
        with self.assertRaisesRegex(ValueError, "differs from sm_80"):
            mlir_nvvm.validate_ptx(PTX.replace(b"sm_80", b"sm_90"), "relu", ["input:pointer", "output:pointer"])
        with self.assertRaises(ValueError):
            mlir_nvvm.validate_ptx(PTX, "relu", ["input:pointer", "output:pointer"], profile="h100@v0")


class PinsTests(unittest.TestCase):
    def setUp(self):
        self.legacy = json.loads((ROOT / "docs/toolchain_pins.json").read_text())

    def test_repository_pins_resolve_cleanly(self):
        resolved = profiles.resolve_pins(self.legacy, "a100@v0")
        self.assertEqual(resolved["sm_target"], "sm_80")
        example_pins = json.loads((EXAMPLE_HOST / "toolchain_pins.json").read_text())
        self.assertEqual(profiles.resolve_pins(example_pins, "a100@v0")["sm_target"], "sm_80")

    def test_single_profile_pins(self):
        resolved = profiles.resolve_pins(self.legacy, "a100@v0")
        self.assertEqual(resolved["paths"], self.legacy["paths"])
        self.assertEqual(resolved["tools"], self.legacy["tools"])
        self.assertEqual(resolved["sha256"], {})
        self.assertEqual(profiles.pinned_driver(self.legacy, "a100@v0"), "580.178.04")
        for change, message in ((dict(profile="h100@v0"), "serve"), (dict(sm_target="sm_90"), "strict A100"),
                                (dict(flags={**self.legacy["flags"], "fast_math": True}), "strict A100"),
                                (dict(tools={**self.legacy["tools"], "ptxas": "12.8.93"}), "ptxas version")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, message):
                profiles.resolve_pins({**self.legacy, **change}, "a100@v0")
        with self.assertRaises(ValueError):
            profiles.resolve_pins(self.legacy, "h100@v0")

    def test_multi_profile_pins(self):
        pins = {key: copy.deepcopy(self.legacy[key]) for key in ("tools", "flags", "paths")}
        pins["tools"].pop("ptxas")
        pins["paths"].pop("ptxas")
        pins["sha256"] = {"mlir_opt": "1" * 64}
        pins["profiles"] = {"a100@v0": {"sm_target": "sm_80", "tools": {"ptxas": "12.3.107"},
                                        "paths": {"ptxas": "/cuda-12.3/bin/ptxas"}, "sha256": {"ptxas": "2" * 64}}}
        resolved = profiles.resolve_pins(pins, "a100@v0")
        self.assertEqual(resolved["paths"]["ptxas"], "/cuda-12.3/bin/ptxas")
        self.assertEqual(resolved["paths"]["mlir_opt"], self.legacy["paths"]["mlir_opt"])
        self.assertEqual(resolved["sha256"], {"mlir_opt": "1" * 64, "ptxas": "2" * 64})
        self.assertEqual(profiles.expected_tool_sha256(resolved, "ptxas"), {"2" * 64})
        self.assertEqual(profiles.expected_tool_sha256(resolved, "cuobjdump"),
                         set(profiles.profile("a100@v0")["toolkit"]["cuobjdump_sha256"]))
        for change in ({"profiles": {}}, {"profiles": {"a100@v0": {"sm_target": "sm_90"}}},
                       {"profiles": {"a100@v0": {**pins["profiles"]["a100@v0"], "unknown": 1}}},
                       {"profiles": {"a100@v0": {**pins["profiles"]["a100@v0"], "sha256": {"ptxas": "short"}}}},
                       {"profiles": {"a100@v0": {**pins["profiles"]["a100@v0"], "sha256": {"llc": "3" * 64}}}}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                profiles.resolve_pins({**pins, **change}, "a100@v0")

    def test_tool_contents(self):
        with tempfile.TemporaryDirectory() as tmp:
            tool = Path(tmp) / "ptxas"
            tool.write_bytes(b"a ptxas build")
            digest = sha(tool.read_bytes())
            declared = profiles.resolve_pins({**self.legacy, "sha256": {"ptxas": digest}}, "a100@v0")
            self.assertEqual(profiles.check_tool_contents(declared, {"ptxas": tool}), {"ptxas": digest})
            # Without a declared hash, only the recorded contents pass.
            with self.assertRaisesRegex(ValueError, "contents differ"):
                profiles.check_tool_contents(profiles.resolve_pins(self.legacy, "a100@v0"), {"ptxas": tool})
            tool.write_bytes(b"another ptxas build")
            with self.assertRaisesRegex(ValueError, "contents differ"):
                profiles.check_tool_contents(declared, {"ptxas": tool})


@unittest.skipUnless(EXECUTABLE.is_file(), "the public compiler is not built")
class CompilerProfileTests(unittest.TestCase):
    def call(self, request):
        result = subprocess.run([str(EXECUTABLE), "--worker"], input=json.dumps(request).encode() + b"\n",
                                capture_output=True, check=True, timeout=600)
        return json.loads(result.stdout)

    def test_extracted_limits_equal_the_runtime_description(self):
        answer = self.call({"operation": "registry"})
        self.assertTrue(answer["ok"])
        self.assertEqual([entry["profile"] for entry in answer["profiles"]], list(profiles.PROFILE_IDS))
        for entry in answer["profiles"]:
            description = profiles.profile(entry["profile"])
            limits = description["limits"]
            for target in entry["targets"]:
                self.assertEqual(profiles.profile_for_target(target["selection"]), entry["profile"])
                self.assertEqual(target["launch_limits"], {"grid_dim": limits["grid_dim"], "block_dim": limits["block_dim"],
                                                           "block_threads": limits["block_threads"]})
                self.assertEqual(target["resource_limits"], {key: limits[key] for key in (
                    "static_workgroup_bytes", "registers_per_thread", "registers_per_block",
                    "local_bytes_per_thread", "stack_bytes_per_thread")})
            self.assertEqual({target["selection"]["profile"] for target in entry["targets"]},
                             set(description["selection_profiles"]))

    def test_profile_field_selects_and_records_the_profile(self):
        from kcert import Session
        from kcert.diagnostics import Rejected
        path = ROOT / "bench/micro/compiler_m2/increment"
        src = path.joinpath("source.mlir").read_bytes()
        contract = json.loads(path.joinpath("contract.json").read_text())
        witness = json.loads(path.joinpath("witness.json").read_text())
        a100 = Session(src, contract, witness=witness, target="a100@v0", device="profile-test", executable=EXECUTABLE)
        h100 = Session(src, contract, witness=witness, target="h100@v0", device="profile-test", executable=EXECUTABLE)
        self.assertEqual(a100.target, "a100@v0")
        self.assertEqual(h100.target, "h100@v0")
        self.assertNotEqual(h100.stages()[0].stage_identity, a100.stages()[0].stage_identity)
        with self.assertRaises(Rejected):
            Session(src, contract, witness=witness, target="b200@v0", device="profile-test", executable=EXECUTABLE)
        # h100-only profile gated by target selection
        tanh_src = b"""module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @t(%x: memref<4xf32>, %y: memref<4xf32>, %n: index) kernel {
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      scf.for %i = %c0 to %n step %c1 {
        %v = memref.load %x[%i] : memref<4xf32>
        %r = math.tanh %v {kcert.arithmetic = "h100-tanh-fp32/v1"} : f32
        memref.store %r, %y[%i] : memref<4xf32>
      }
      gpu.return
    }
  }
}"""
        tanh_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input", "alignment": 4},
                        {"argument": 1, "role": "output", "alignment": 4}],
            "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
            "separations": [[0, 1]],
        }
        s_h100 = Session(tanh_src, tanh_contract, target="h100@v0", device="profile-test", executable=EXECUTABLE)
        self.assertIn(b"llvm.inline_asm", s_h100.emit_one("t"))
        with self.assertRaises(Rejected):
            Session(tanh_src, tanh_contract, target="a100@v0", device="profile-test", executable=EXECUTABLE)

    def test_environment_profile(self):
        # A runner host selects its sessions' profile with KCERT_PROFILE (#588); the default sends no field.
        for value, expected in (("", None), ("a100@v0", None), ("h100@v0", "h100@v0")):
            with self.subTest(value=value), mock.patch.dict(os.environ, {"KCERT_PROFILE": value}):
                self.assertEqual(profiles.environment_profile(), expected)

    def test_h100_profile_report(self):
        entry = {item["profile"]: item for item in self.call({"operation": "registry"})["profiles"]}["h100@v0"]
        self.assertEqual(entry["tf32_mma_envelope"], "h100-mma-f32-tf32-m16n8k8-envelope/v1")
        self.assertEqual(entry["tf32_device_premise"], "h100_mma_tf32_numerical_conformance")
        self.assertEqual(entry["tf32_progress_premise"], "h100_mma_tf32_native_responds")
        self.assertEqual({target["selection"]["architecture"] for target in entry["targets"]}, {"sm_90a"})


class H100ProfileTests(unittest.TestCase):
    """The h100@v0 description (#577): sm_90a, PTX 8.0, the CUDA 12.3 toolkit, CC 9.0, H100 or H200."""

    def test_description(self):
        h100, a100 = profiles.profile("h100@v0"), profiles.profile("a100@v0")
        self.assertEqual((h100["sm_target"], h100["ptx_feature"], h100["ptx_version"], h100["cubin_sm"]),
                         ("sm_90a", "+ptx80", "8.0", "90a"))
        self.assertEqual(h100["device"], {"compute_capability": [9, 0], "name_contains": ["H100", "H200"]})
        self.assertEqual(h100["toolkit"], a100["toolkit"])
        self.assertEqual(h100["selection_profiles"], ["h100-core-int/v1", "h100-core-scalar-fp/v1"])
        self.assertEqual(h100["limits"], {**a100["limits"], "optin_workgroup_bytes_per_block": 232448,
                                          "workgroup_bytes_per_sm": 233472})
        self.assertEqual(profiles.profile_for_target({**TARGET, "profile": "h100-core-scalar-fp/v1",
                                                      "architecture": "sm_90a"}), "h100@v0")

    def test_backend_recipe(self):
        # sm_90a lowers the PTX-builder wgmma operations through convert-nvvm-to-llvm (#581).
        self.assertEqual(mlir_nvvm.lowering_pipeline("baseline", "h100@v0"),
                         mlir_nvvm.LOWERING_PIPELINE.replace("chip=sm_80", "chip=sm_90a").replace(
                             ",reconcile-unrealized-casts))", ",convert-nvvm-to-llvm,reconcile-unrealized-casts))"))
        self.assertNotIn("convert-nvvm-to-llvm", mlir_nvvm.lowering_pipeline("baseline", "a100@v0"))
        self.assertEqual(mlir_nvvm.ptxas_flags("h100@v0"), ["-arch=sm_90a", "-O3", "--fmad=false"])
        mlir_nvvm.validate_ptx(PTX.replace(b"sm_80", b"sm_90a"), "relu", ["input:pointer", "output:pointer"],
                               profile="h100@v0")
        with self.assertRaisesRegex(ValueError, "differs from sm_90a"):
            mlir_nvvm.validate_ptx(PTX.replace(b"sm_80", b"sm_90"), "relu", ["input:pointer", "output:pointer"],
                                   profile="h100@v0")

    def test_inspector_limits(self):
        resources = {"reg_count": 32, "stack_bytes": 0, "static_smem_bytes": 49152, "local_bytes": 0}
        plan = {"block_dim": [256, 1, 1], "grid_dim": [132, 1, 1]}
        self.assertTrue(cubin_inspector.check_deployment_obligations(resources, plan, "h100@v0"))
        self.assertFalse(cubin_inspector.check_deployment_obligations({**resources, "static_smem_bytes": 49153}, plan,
                                                                      "h100@v0"))

    def test_inspector_reserved_shared(self):
        # sm_90 cubins report the 1 KB reserve inside SHARED (a 48 KB static kernel reports 50176); sm_80 do not.
        def usage(shared):
            return f"Function k:\n  REG:32 STACK:0 SHARED:{shared} LOCAL:0 CONSTANT[0]:536\n"
        for shared, declared in ((50176, 49152), (1040, 16), (1024, 0), (0, 0)):
            self.assertEqual(cubin_inspector.parse_cuobjdump_output(usage(shared), "k", "h100@v0")["static_smem_bytes"],
                             declared)
        for profile in (None, "a100@v0"):
            self.assertEqual(cubin_inspector.parse_cuobjdump_output(usage(49152), "k", profile)["static_smem_bytes"],
                             49152)
        with self.assertRaisesRegex(ValueError, "below the 1024-byte reserve"):
            cubin_inspector.parse_cuobjdump_output(usage(16), "k", "h100@v0")

    def test_launch_refused_on_other_devices(self):
        description = {"target": {**TARGET, "profile": "h100-core-int/v1", "architecture": "sm_90a"},
                       "target_profile": "h100@v0"}
        self.assertEqual(profiles.native_device_profile(description, (9, 0), "NVIDIA H100 80GB HBM3"), "h100@v0")
        for capability, name in (((8, 0), "NVIDIA A100-SXM4-80GB"), ((9, 0), "NVIDIA A100"), ((8, 9), "NVIDIA H100")):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "differs from the H100 profile"):
                profiles.native_device_profile(description, capability, name)

    def test_example_host_pins(self):
        pins = json.loads((EXAMPLE_HOST / "toolchain_pins.json").read_text())
        resolved = profiles.resolve_pins(pins, "a100@v0")
        self.assertEqual((resolved["sm_target"], resolved["sha256"]), ("sm_80", {}))
        self.assertEqual(profiles.pinned_driver(pins, "a100@v0"), "580.178.04")
        activate = (EXAMPLE_HOST / "activate").read_text()
        self.assertIn("KCERT_TOOLCHAIN_PINS", activate)


if __name__ == "__main__":
    unittest.main()
