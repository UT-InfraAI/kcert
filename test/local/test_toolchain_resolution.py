#!/usr/bin/env python3
"""Tool resolution, version policy and recorded (not enforced) tool hashes (#1626)."""
from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime import profiles, toolchain  # noqa: E402
from runtime.backend import mlir_nvvm  # noqa: E402
from kcert import doctor  # noqa: E402

LLVM = "LLVM (http://llvm.org/):\n  LLVM version {v}\n  Optimized build.\n  Registered Targets:\n    nvptx64 - NVIDIA PTX 64-bit\n"
PTXAS = "ptxas: NVIDIA (R) Ptx optimizing assembler\nCuda compilation tools, release {r}, V{v}\n"
TRACKED_PINS = json.loads((ROOT / "docs/toolchain_pins.json").read_text())
# The tracked pins name one maintainer host's paths (kept byte-identical: recipes record their sha256).
# Tests use a copy without paths so the host they run on does not leak into resolution.
PINS = {key: value for key, value in TRACKED_PINS.items() if key != "paths"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_tool(path: Path, output: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/bin/sh\nexec /bin/cat <<'EOF'\n" + output + "EOF\n")
    path.chmod(0o755)
    return path


class Isolated(unittest.TestCase):
    """Each test sees only its own temporary PATH, wheel directory and CUDA home."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="kcert-toolchain-"))
        self.addCleanup(lambda: __import__("shutil").rmtree(self.tmp, ignore_errors=True))
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.wheels: list[Path] = []
        self.homes: list[Path] = []
        self.llvm_bins: list[Path] = []
        excluded = set(toolchain.ENV_OVERRIDES.values()) | {toolchain.STRICT_ENV, "CUDA_HOME", "CUDA_PATH"}
        environment = {key: value for key, value in os.environ.items() if key not in excluded}
        environment["PATH"] = str(self.bin)
        patches = [mock.patch.dict(os.environ, environment, clear=True),
                   mock.patch.object(toolchain, "nvidia_package_dirs", lambda: list(self.wheels)),
                   mock.patch.object(toolchain, "cuda_homes", lambda: list(self.homes)),
                   mock.patch.object(toolchain, "llvm_system_bins", lambda: list(self.llvm_bins))]
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)


class ResolutionTests(Isolated):
    def test_mlir_opt_environment_then_pins_then_path(self):
        on_path = write_tool(self.bin / "mlir-opt", LLVM.format(v="22.1.8"))
        self.assertEqual(toolchain.locate("mlir_opt", PINS), (on_path, "PATH"))
        llvm22 = self.tmp / "usr/lib/llvm-22/bin"
        self.llvm_bins.append(llvm22)
        in_llvm22 = write_tool(llvm22 / "mlir-opt", LLVM.format(v="22.1.8"))
        self.assertEqual(toolchain.locate("mlir_opt", PINS), (in_llvm22, "llvm-22"))
        versioned = write_tool(self.bin / "mlir-opt-22", LLVM.format(v="22.1.8"))
        self.assertEqual(toolchain.locate("mlir_opt", PINS), (versioned, "PATH"))
        pinned = write_tool(self.tmp / "pinned/mlir-opt", LLVM.format(v="22.1.8"))
        self.assertEqual(toolchain.locate("mlir_opt", {**PINS, "paths": {"mlir_opt": str(pinned)}}), (pinned, "pins"))
        override = write_tool(self.tmp / "override/mlir-opt", LLVM.format(v="22.1.8"))
        os.environ["KCERT_MLIR_OPT"] = str(override)
        self.assertEqual(toolchain.locate("mlir_opt", {**PINS, "paths": {"mlir_opt": str(pinned)}}),
                         (override, "env:KCERT_MLIR_OPT"))

    def test_missing_pins_paths_fall_through_but_environment_paths_must_exist(self):
        on_path = write_tool(self.bin / "ptxas", PTXAS.format(r="12.3", v="12.3.107"))
        self.assertEqual(toolchain.locate("ptxas", {**PINS, "paths": {"ptxas": str(self.tmp / "missing/ptxas")}}),
                         (on_path, "PATH"))
        os.environ["KCERT_LLC"] = str(self.tmp / "missing/llc")
        with self.assertRaisesRegex(toolchain.ToolchainError, "KCERT_LLC"):
            toolchain.locate("llc", PINS)

    @unittest.skipIf(os.geteuid() == 0, "root can stat inside an unreadable directory")
    def test_unreadable_pins_path_falls_through(self):
        on_path = write_tool(self.bin / "mlir-opt", LLVM.format(v="22.1.8"))
        hidden = write_tool(self.tmp / "private/bin/mlir-opt", LLVM.format(v="22.1.8"))
        (self.tmp / "private").chmod(0)
        self.addCleanup((self.tmp / "private").chmod, 0o755)
        self.assertEqual(toolchain.locate("mlir_opt", {**PINS, "paths": {"mlir_opt": str(hidden)}}), (on_path, "PATH"))

    def test_missing_tool_names_the_install(self):
        self.assertIsNone(toolchain.locate("mlir_opt", PINS))
        self.assertEqual(toolchain.resolve_tools(PINS), {})
        with self.assertRaisesRegex(toolchain.ToolchainError, "apt.llvm.org"):
            toolchain.tool_path("mlir_opt", PINS)
        with self.assertRaisesRegex(toolchain.ToolchainError, "nvidia-cuda-nvcc-cu12"):
            toolchain.tool_path("ptxas", PINS)

    def test_cuda_tools_cuda_home_then_wheel_then_system_then_path(self):
        on_path = write_tool(self.bin / "ptxas", PTXAS.format(r="12.3", v="12.3.107"))
        self.assertEqual(toolchain.locate("ptxas", PINS), (on_path, "PATH"))
        home = self.tmp / "cuda"
        self.homes.append(home)
        in_home = write_tool(home / "bin/ptxas", PTXAS.format(r="12.3", v="12.3.107"))
        self.assertEqual(toolchain.locate("ptxas", PINS), (in_home, "cuda:" + str(home)))
        wheel = self.tmp / "site/nvidia"
        self.wheels.append(wheel)
        in_wheel = write_tool(wheel / "cuda_nvcc/bin/ptxas", PTXAS.format(r="12.9", v="12.9.86"))
        self.assertEqual(toolchain.locate("ptxas", PINS), (in_wheel, "nvidia-wheel"))
        self.assertEqual(toolchain.libdevice_path(in_wheel), wheel / "cuda_nvcc/nvvm/libdevice/libdevice.10.bc")
        cuobjdump = write_tool(wheel / "cu13/bin/cuobjdump", "cuobjdump\n")
        self.assertEqual(toolchain.locate("cuobjdump", PINS), (cuobjdump, "nvidia-wheel"))
        # Explicit CUDA_HOME overrides the installed NVIDIA wheels (and cuobjdump follows as its sibling).
        env_home = self.tmp / "cuda-12.3"
        in_env_home = write_tool(env_home / "bin/ptxas", PTXAS.format(r="12.3", v="12.3.107"))
        env_cuobjdump = write_tool(env_home / "bin/cuobjdump", "cuobjdump\n")
        os.environ["CUDA_HOME"] = str(env_home)
        self.assertEqual(toolchain.locate("ptxas", PINS), (in_env_home, "env:CUDA_HOME"))
        self.assertEqual(toolchain.locate("cuobjdump", PINS), (env_cuobjdump, "ptxas-sibling"))

    def test_cuobjdump_prefers_the_pinned_ptxas_sibling(self):
        ptxas = write_tool(self.tmp / "cuda-12.3/bin/ptxas", PTXAS.format(r="12.3", v="12.3.107"))
        sibling = write_tool(self.tmp / "cuda-12.3/bin/cuobjdump", "cuobjdump\n")
        wheel = self.tmp / "site/nvidia"
        self.wheels.append(wheel)
        write_tool(wheel / "cu13/bin/cuobjdump", "cuobjdump\n")
        pins = {**PINS, "paths": {"ptxas": str(ptxas)}}
        self.assertEqual(toolchain.locate("cuobjdump", pins), (sibling, "ptxas-sibling"))
        self.assertEqual(toolchain.with_resolved_paths(pins)["paths"], {"ptxas": str(ptxas), "cuobjdump": str(sibling)})
        # The sibling of an overridden ptxas too, before the wheel.
        os.environ["KCERT_PTXAS"] = str(ptxas)
        self.assertEqual(toolchain.locate("cuobjdump", PINS), (sibling, "ptxas-sibling"))

    def test_backend_toolchain_record(self):
        home = self.tmp / "cuda"
        self.homes.append(home)
        ptxas = write_tool(home / "bin/ptxas", PTXAS.format(r="12.9", v="12.9.86"))
        cuobjdump = write_tool(home / "bin/cuobjdump", "cuobjdump\n")
        mlir_opt = write_tool(self.bin / "mlir-opt-22", LLVM.format(v="22.1.8"))
        library = toolchain.libdevice_path(ptxas)
        library.parent.mkdir(parents=True)
        library.write_bytes(b"libdevice")
        resolved = profiles.resolve_pins(PINS, "a100@v0")
        tested = {"mlir_opt": {sha(mlir_opt.read_bytes())}}
        import subprocess
        run = lambda tool: subprocess.run([str(tool), "--version"], capture_output=True, text=True, check=True).stdout
        paths, outputs, record = toolchain.backend_toolchain(resolved, lambda name: tested.get(name, ()), run)
        self.assertEqual(paths, {"mlir_opt": mlir_opt, "ptxas": ptxas, "cuobjdump": cuobjdump})
        self.assertIn("V12.9.86", outputs["ptxas"])
        self.assertEqual(record["policy"], "recorded")
        self.assertEqual({name: (entry["status"], entry["version"], entry["source"]) for name, entry in record["tools"].items()},
                         {"mlir_opt": ("tested", "22.1.8", "PATH"), "ptxas": ("untested", "12.9.86", "cuda:" + str(home)),
                          "cuobjdump": ("untested", None, "ptxas-sibling"),
                          "libdevice": ("untested", "12.9.86", "ptxas-toolkit")})
        os.environ[toolchain.STRICT_ENV] = "1"
        with self.assertRaisesRegex(toolchain.ToolchainError, "not the pinned 12.3.107"):
            toolchain.backend_toolchain(resolved, lambda name: tested.get(name, ()), run)

    def test_backend_toolchain_subset_does_not_require_cuobjdump(self):
        home = self.tmp / "cuda"
        self.homes.append(home)
        ptxas = write_tool(home / "bin/ptxas", PTXAS.format(r="12.9", v="12.9.86"))
        mlir_opt = write_tool(self.bin / "mlir-opt-22", LLVM.format(v="22.1.8"))
        resolved = profiles.resolve_pins(PINS, "a100@v0")
        import subprocess
        run = lambda tool: subprocess.run([str(tool), "--version"], capture_output=True, text=True, check=True).stdout
        paths, _, record = toolchain.backend_toolchain(
            resolved, lambda name: (), run, tools=("mlir_opt", "ptxas"))
        self.assertEqual(paths, {"mlir_opt": mlir_opt, "ptxas": ptxas})
        self.assertEqual(set(record["tools"]), {"mlir_opt", "ptxas"})


class VersionPolicyTests(Isolated):
    def test_llvm_22_only(self):
        self.assertEqual(toolchain.check_llvm_version(LLVM.format(v="22.1.8"), "22.1.8"), "22.1.8")
        self.assertEqual(toolchain.check_llvm_version(LLVM.format(v="22.1.3"), "22.1.8"), "22.1.3")
        for version in ("21.1.8", "23.0.0"):
            with self.subTest(version=version), self.assertRaisesRegex(toolchain.ToolchainError, "requires LLVM/MLIR 22.x"):
                toolchain.check_llvm_version(LLVM.format(v=version), "22.1.8")
        with self.assertRaisesRegex(toolchain.ToolchainError, "does not report"):
            toolchain.check_llvm_version("mlir-opt\n", "22.1.8")
        os.environ[toolchain.STRICT_ENV] = "1"
        with self.assertRaisesRegex(toolchain.ToolchainError, "not the pinned 22.1.8"):
            toolchain.check_llvm_version(LLVM.format(v="22.1.3"), "22.1.8")
        self.assertEqual(toolchain.check_llvm_version(LLVM.format(v="22.1.8"), "22.1.8"), "22.1.8")

    def test_ptxas_floor(self):
        self.assertEqual(toolchain.check_ptxas_version(PTXAS.format(r="12.9", v="12.9.86"), "12.3.107"), "12.9.86")
        with self.assertRaisesRegex(toolchain.ToolchainError, ">= 12.3"):
            toolchain.check_ptxas_version(PTXAS.format(r="12.2", v="12.2.140"), "12.3.107")
        os.environ[toolchain.STRICT_ENV] = "1"
        with self.assertRaisesRegex(toolchain.ToolchainError, "not the pinned 12.3.107"):
            toolchain.check_ptxas_version(PTXAS.format(r="12.9", v="12.9.86"), "12.3.107")

    def test_strict_switch(self):
        for value, expected in (("", False), ("0", False), ("false", False), ("1", True), ("yes", True)):
            os.environ[toolchain.STRICT_ENV] = value
            self.assertIs(toolchain.strict(), expected)


class RecordedHashTests(Isolated):
    def test_tested_and_untested_labels(self):
        tested_tool = self.tmp / "ptxas"
        tested_tool.write_bytes(b"tested ptxas")
        other_tool = self.tmp / "cuobjdump"
        other_tool.write_bytes(b"another cuobjdump")
        tested = {"ptxas": {sha(b"tested ptxas")}, "cuobjdump": {"0" * 64}}
        record = toolchain.record_tools({"ptxas": {"path": tested_tool, "source": "pins", "version": "12.3.107"},
                                         "cuobjdump": {"path": other_tool, "source": "PATH"}}, tested.__getitem__)
        self.assertEqual(record["policy"], "recorded")
        self.assertEqual(record["tools"]["ptxas"], {"path": str(tested_tool), "source": "pins", "version": "12.3.107",
                                                    "sha256": sha(b"tested ptxas"), "status": "tested"})
        self.assertEqual(record["tools"]["cuobjdump"]["status"], "untested")
        os.environ[toolchain.STRICT_ENV] = "1"
        with self.assertRaisesRegex(toolchain.ToolchainError, "cuobjdump contents differ"):
            toolchain.record_tools({"cuobjdump": {"path": other_tool}}, tested.__getitem__)
        self.assertEqual(toolchain.record_tools({"ptxas": {"path": tested_tool}}, tested.__getitem__)["policy"], "strict")
        self.assertEqual(toolchain.record_tools({"cuobjdump": {"path": other_tool}}, tested.__getitem__,
                                                enforce=False)["tools"]["cuobjdump"]["status"], "untested")

    def test_profile_tested_sets(self):
        resolved = profiles.resolve_pins(PINS, "a100@v0")
        toolkit = profiles.profile("a100@v0")["toolkit"]
        self.assertEqual(profiles.expected_tool_sha256(resolved, "libdevice"), {toolkit["libdevice_sha256"]})
        self.assertEqual(profiles.expected_tool_sha256(resolved, "ptxas"), set(toolkit["ptxas_sha256"]))

    def test_backend_libdevice_is_labelled(self):
        ptxas = write_tool(self.tmp / "cuda/bin/ptxas", PTXAS.format(r="12.9", v="12.9.86"))
        library = toolchain.libdevice_path(ptxas)
        library.parent.mkdir(parents=True)
        library.write_bytes(b"a newer libdevice")
        libraries = mlir_nvvm.backend_libraries(ptxas, "baseline", "a100@v0")
        self.assertEqual(libraries["libdevice"]["status"], "untested")
        self.assertEqual(libraries["libdevice"]["sha256"], sha(b"a newer libdevice"))
        os.environ[toolchain.STRICT_ENV] = "1"
        with self.assertRaisesRegex(ValueError, "libdevice differs"):
            mlir_nvvm.backend_libraries(ptxas, "baseline", "a100@v0")


class PinsFileTests(unittest.TestCase):
    def test_tracked_pins_major_matches_policy(self):
        self.assertEqual(TRACKED_PINS["tools"]["llvm_mlir"].split(".")[0], str(toolchain.LLVM_MAJOR))


class DoctorTests(Isolated):
    def install(self, llvm="22.1.8", ptxas=("12.9", "12.9.86"), driver="580.178.04"):
        write_tool(self.bin / "mlir-opt-22", LLVM.format(v=llvm))
        write_tool(self.bin / "llc-22", LLVM.format(v=llvm))
        wheel = self.tmp / "site/nvidia"
        self.wheels.append(wheel)
        ptxas_tool = write_tool(wheel / "cuda_nvcc/bin/ptxas", PTXAS.format(r=ptxas[0], v=ptxas[1]))
        library = toolchain.libdevice_path(ptxas_tool)
        library.parent.mkdir(parents=True)
        library.write_bytes(b"libdevice")
        write_tool(wheel / "cu13/bin/cuobjdump", "cuobjdump: NVIDIA (R) CUDA Object Utility\n")
        write_tool(self.bin / "nvidia-smi", f"NVIDIA A100 80GB PCIe, {driver}, 8.0\n")
        checker = self.tmp / "source_core"
        checker.write_bytes(b"checker")
        checker.chmod(0o755)
        os.environ["KCERT_SOURCE_CORE"] = str(checker)

    def doctor(self, *args):
        output = io.StringIO()
        with redirect_stdout(output):
            code = doctor.main(["--json", "--pins", str(ROOT / "docs/toolchain_pins.json"), *args])
        return code, json.loads(output.getvalue())

    def test_untested_tools_are_reported_not_refused(self):
        self.install()
        code, report = self.doctor()
        self.assertEqual((code, report["ok"], report["errors"]), (0, True, []))
        self.assertEqual(report["checker"]["sha256"], sha(b"checker"))
        self.assertEqual(report["policy"], "recorded")
        self.assertEqual({name: entry["status"] for name, entry in report["tools"].items()},
                         {"mlir_opt": "untested", "llc": "not-a-build-tool", "ptxas": "untested",
                          "cuobjdump": "untested", "libdevice": "untested"})
        self.assertEqual(report["tools"]["ptxas"]["version"], "12.9.86")
        self.assertEqual(report["tools"]["ptxas"]["source"], "nvidia-wheel")
        self.assertEqual(report["gpu"]["devices"][0]["profiles"], ["a100@v0"])
        self.assertTrue(any("untested" in warning for warning in report["warnings"]))

    def test_strict_refuses_untested_tools(self):
        self.install(ptxas=("12.3", "12.3.107"))
        code, report = self.doctor("--strict")
        self.assertEqual(code, 1)
        self.assertEqual(report["policy"], "strict")
        self.assertTrue(any("untested" in error and toolchain.STRICT_ENV in error for error in report["errors"]))
        self.assertNotIn(toolchain.STRICT_ENV, os.environ)

    def test_failures_are_explained(self):
        self.install(llvm="21.1.0", ptxas=("12.2", "12.2.140"), driver="535.104.05")
        os.environ["KCERT_SOURCE_CORE"] = str(self.tmp / "missing/source_core")
        code, report = self.doctor()
        self.assertEqual(code, 1)
        errors = "\n".join(report["errors"])
        for expected in ("checker not found", "requires LLVM/MLIR 22.x", "ptxas >= 12.3", "older than 545"):
            self.assertIn(expected, errors)

    def test_missing_gpu_is_a_warning_unless_required(self):
        self.install()
        (self.bin / "nvidia-smi").unlink()
        code, report = self.doctor()
        self.assertEqual(code, 0)
        self.assertTrue(any("nvidia-smi was not found" in warning for warning in report["warnings"]))
        code, report = self.doctor("--require-gpu")
        self.assertEqual(code, 1)

    def test_text_report_and_cli(self):
        self.install()
        from kcert import cli
        output = io.StringIO()
        with redirect_stdout(output):
            code = cli.main(["doctor", "--pins", str(ROOT / "docs/toolchain_pins.json")])
        self.assertEqual(code, 0)
        self.assertIn("kcert doctor: ok", output.getvalue())
        self.assertIn("untested", output.getvalue())

    def test_doctor_resolves_package_root_from_tmp_cwd(self):
        self.install()
        old_cwd = Path.cwd()
        try:
            os.chdir("/tmp")
            output = io.StringIO()
            with redirect_stdout(output):
                code = doctor.main(["--json"])
            report = json.loads(output.getvalue())
            self.assertEqual((code, report["ok"], report["errors"]), (0, True, []))
            self.assertEqual(Path(report["pins"]["path"]), ROOT / "docs/toolchain_pins.json")

            # Also verify default_checker resolves against the imported kcert repo root (not CWD)
            saved_core = os.environ.pop("KCERT_SOURCE_CORE", None)
            try:
                checker_path, _source = doctor.default_checker()
                self.assertTrue(
                    str(checker_path).startswith(str(ROOT)),
                    f"expected checker path under {ROOT}, got {checker_path}",
                )
            finally:
                if saved_core is not None:
                    os.environ["KCERT_SOURCE_CORE"] = saved_core
        finally:
            os.chdir(old_cwd)

    def test_bundled_pins_synced_and_fallback_resolves(self):
        docs_pins = ROOT / "docs/toolchain_pins.json"
        bundled_pins = ROOT / "runtime/toolchain_pins.json"
        self.assertTrue(bundled_pins.is_file())
        self.assertEqual(bundled_pins.read_bytes(), docs_pins.read_bytes())

        saved_env = os.environ.pop("KCERT_TOOLCHAIN_PINS", None)
        try:
            # Checkout prefers docs/toolchain_pins.json
            self.assertEqual(toolchain.default_pins_path(), docs_pins.resolve())
            # Wheel install without docs/ falls back to bundled runtime/toolchain_pins.json
            with mock.patch.object(toolchain, "ROOT", self.tmp / "wheel-site"):
                self.assertEqual(toolchain.default_pins_path(), bundled_pins.resolve())
                with mock.patch.object(doctor, "_PACKAGE_ROOT", self.tmp / "wheel-site"):
                    self.assertEqual(doctor.default_pins(), bundled_pins.resolve())
            # Environment override always wins
            custom = self.tmp / "custom_pins.json"
            os.environ["KCERT_TOOLCHAIN_PINS"] = str(custom)
            self.assertEqual(toolchain.default_pins_path(), custom.resolve())
            self.assertEqual(doctor.default_pins(), custom.resolve())
        finally:
            os.environ.pop("KCERT_TOOLCHAIN_PINS", None)
            if saved_env is not None:
                os.environ["KCERT_TOOLCHAIN_PINS"] = saved_env


if __name__ == "__main__":
    unittest.main()
