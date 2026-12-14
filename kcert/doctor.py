"""``kcert doctor``: report the checker, backend tools and GPU this host would use, and fail clearly.

Run it as ``kcert doctor`` (the console script) or ``python -m kcert.doctor``. It reports:

* the checker executable (``KCERT_SOURCE_CORE``, else the extracted ``source_core`` of the checkout) and sha256;
* the toolchain pins file and its sha256;
* ``mlir-opt`` and ``llc`` (LLVM/MLIR 22.x, NVPTX target), ``ptxas`` (>= 12.3), ``cuobjdump`` and libdevice:
  path, where it was found, version, sha256, and ``tested`` / ``untested`` against the target profile;
* the NVIDIA driver (>= 545 for CUDA 12.3 tools) and which target profile each GPU matches.

Untested tools are reported, not refused, unless ``KCERT_STRICT_TOOLCHAIN=1`` (or ``--strict``). A missing GPU
or driver is a warning: the host can still compile. ``--require-gpu`` makes it an error. The exit status is 0
when nothing failed and 1 otherwise.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any

_PACKAGE_ROOT = Path(__file__).resolve().parents[1]
if str(_PACKAGE_ROOT) not in sys.path:
    sys.path.insert(0, str(_PACKAGE_ROOT))

from runtime import profiles, toolchain
from runtime.file_digest import file_sha256

# Minimum driver for the CUDA major of the ptxas in use (CUDA 12.3: 545; CUDA 13.0: 580).
MIN_DRIVER = {12: (545, 0), 13: (580, 0)}


def _run(arguments: list[Any]) -> tuple[int, str]:
    try:
        result = subprocess.run([str(a) for a in arguments], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.SubprocessError) as error:
        return 1, str(error)
    return result.returncode, result.stdout + result.stderr


class Report:
    def __init__(self) -> None:
        self.sections: dict[str, Any] = {}
        self.errors: list[str] = []
        self.warnings: list[str] = []

    def error(self, message: str) -> None:
        self.errors.append(message)

    def warn(self, message: str) -> None:
        self.warnings.append(message)


def default_pins() -> Path:
    """Resolve the default toolchain pins file relative to the imported ``kcert`` root."""
    env = os.environ.get("KCERT_TOOLCHAIN_PINS")
    if env:
        return Path(env).expanduser().resolve()
    repo_pins = _PACKAGE_ROOT / "docs" / "toolchain_pins.json"
    if repo_pins.is_file():
        return repo_pins
    return toolchain.default_pins_path()


def default_checker() -> tuple[Path, str]:
    """The checker that ``kcert.Session`` would use, and how it was chosen."""
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env).resolve(), "env:KCERT_SOURCE_CORE"
    bundled = Path(__file__).resolve().parent / "_bin" / "source_core"
    if bundled.is_file():
        return bundled, "wheel:kcert/_bin"
    native = _PACKAGE_ROOT / "outputs" / "public-native" / "source_core"
    if native.exists():
        return native, "checkout:outputs/public-native"
    return _PACKAGE_ROOT / "outputs" / "public" / "source_core", "checkout:outputs/public"


def check_checker(report: Report) -> None:
    path, source = default_checker()
    entry: dict[str, Any] = {"path": str(path), "source": source}
    if not path.is_file():
        report.error(f"checker not found at {path}: build it (make proof, then python3 src/extract/build_public.py) "
                     f"or set KCERT_SOURCE_CORE to a source_core executable")
    elif not os.access(path, os.X_OK):
        report.error(f"checker at {path} is not executable")
    else:
        entry["sha256"] = file_sha256(path)
    report.sections["checker"] = entry


def check_pins(report: Report, pins_path: Path, profile: str) -> dict[str, Any] | None:
    entry: dict[str, Any] = {"path": str(pins_path), "profile": profile}
    report.sections["pins"] = entry
    try:
        data = pins_path.read_bytes()
        entry["sha256"] = hashlib.sha256(data).hexdigest()
        resolved = profiles.resolve_pins(json.loads(data), profile)
    except (OSError, ValueError) as error:
        report.error(f"toolchain pins {pins_path}: {error}")
        return None
    entry["llvm_mlir"] = resolved["tools"].get("llvm_mlir")
    entry["ptxas"] = resolved["tools"].get("ptxas")
    return resolved


def check_tools(report: Report, resolved: dict[str, Any], *, strict: bool | None = None) -> dict[str, Any]:
    tools: dict[str, Any] = {}
    report.sections["tools"] = tools
    pinned = resolved["tools"]
    strict_mode = toolchain.strict() if strict is None else strict
    found: dict[str, dict[str, Any]] = {}
    for name in toolchain.TOOLS:
        try:
            located = toolchain.locate(name, resolved)
        except toolchain.ToolchainError as error:
            report.error(str(error))
            tools[name] = {"status": "error"}
            continue
        if located is None:
            report.error(f'{name.replace("_", "-")} was not found: {toolchain.INSTALL_HINT[name]}')
            tools[name] = {"status": "missing"}
            continue
        path, source = located
        entry: dict[str, Any] = {"path": path, "source": source}
        code, text = _run([path, "--version"])
        try:
            if code:
                raise toolchain.ToolchainError(f"{name} at {path} --version failed: {text.strip()[:200]}")
            if name in ("mlir_opt", "llc"):
                entry["version"] = toolchain.check_llvm_version(
                    text, pinned.get("llvm_mlir"), name, path, strict_mode=strict_mode)
                if name == "llc" and "nvptx64" not in text:
                    raise toolchain.ToolchainError(f"llc at {path} was built without the NVPTX target")
            elif name == "ptxas":
                entry["version"] = toolchain.check_ptxas_version(
                    text, pinned.get("ptxas"), path, strict_mode=strict_mode)
            else:
                entry["version"] = (text.strip().splitlines() or [""])[-1]
        except toolchain.ToolchainError as error:
            report.error(str(error))
            entry["error"] = str(error)
        found[name] = entry
    if "ptxas" in found:
        library = toolchain.libdevice_path(found["ptxas"]["path"])
        if library.is_file():
            found["libdevice"] = {"path": library, "source": "ptxas-toolkit", "version": found["ptxas"].get("version")}
        else:
            report.error(f"libdevice is missing next to ptxas ({library}): use a complete CUDA toolkit or the "
                         f"nvidia-cuda-nvcc-cu12 wheel")
    # llc is not a backend build tool; its contents are reported with no tested set.
    tested = {name: profiles.expected_tool_sha256(resolved, name) if name != "llc" else frozenset() for name in found}
    recorded = toolchain.record_tools(found, lambda name: tested[name], enforce=False)
    for name, entry in recorded["tools"].items():
        if name == "llc":
            entry["status"] = "not-a-build-tool"
        elif entry["status"] == "untested" and strict_mode:
            report.error(f"{name} at {entry['path']} is untested (sha256 {entry['sha256'][:16]}...) and "
                         f"{toolchain.STRICT_ENV} is set: use the pinned toolchain or record its sha256 in the pins")
        elif entry["status"] == "untested":
            report.warn(f"{name} at {entry['path']} is untested (sha256 {entry['sha256'][:16]}...): builds record it "
                        f"as untested; {toolchain.STRICT_ENV}=1 refuses untested tools")
        tools[name] = entry
    report.sections["policy"] = "strict" if strict_mode else "recorded"
    return found


def _driver_tuple(text: str) -> tuple[int, int]:
    parts = text.strip().split(".")
    return int(parts[0]), int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 0


def check_gpu(report: Report, profile: str, ptxas_version: str | None, require_gpu: bool) -> None:
    complain = report.error if require_gpu else report.warn
    entry: dict[str, Any] = {}
    report.sections["gpu"] = entry
    smi = shutil.which("nvidia-smi")
    if smi is None:
        complain("nvidia-smi was not found: no NVIDIA driver on this host, so it can compile but not launch")
        return
    code, text = _run([smi, "--query-gpu=name,driver_version,compute_cap", "--format=csv,noheader"])
    if code or not text.strip():
        complain(f"nvidia-smi failed: {text.strip()[:200]}")
        return
    devices = []
    for line in text.strip().splitlines():
        fields = [field.strip() for field in line.split(",")]
        if len(fields) != 3:
            continue
        name, driver, capability = fields
        try:
            major, minor = (int(part) for part in capability.split("."))
        except ValueError:
            major, minor = -1, -1
        matches = [pid for pid in profiles.PROFILE_IDS if profiles.device_matches(pid, (major, minor), name)]
        devices.append({"name": name, "driver": driver, "compute_capability": capability, "profiles": matches})
    entry["devices"] = devices
    if not devices:
        complain("nvidia-smi listed no GPUs")
        return
    cuda_major = int(ptxas_version.split(".")[0]) if ptxas_version else 12
    floor = MIN_DRIVER.get(cuda_major, max(MIN_DRIVER.values()))
    entry["driver_floor"] = f"{floor[0]}.{floor[1]:02d}"
    for device in devices:
        try:
            too_old = _driver_tuple(device["driver"]) < floor
        except ValueError:
            too_old = True
        if too_old:
            report.error(f"driver {device['driver']} on {device['name']} is older than {floor[0]} "
                         f"(needed for CUDA {cuda_major} tools): update the NVIDIA driver")
    if not any(profile in device["profiles"] for device in devices):
        complain(f"no GPU matches the {profile} profile ({profiles.profile(profile)['device_family']}); "
                 f"set KCERT_PROFILE to one of: "
                 f"{', '.join(sorted({p for d in devices for p in d['profiles']})) or 'none (unsupported GPU)'}")


def _plain(value: Any) -> Any:
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, dict):
        return {key: _plain(item) for key, item in value.items()}
    if isinstance(value, list):
        return [_plain(item) for item in value]
    return value


def run(pins_path: Path, profile: str, require_gpu: bool = False, *, strict: bool | None = None) -> Report:
    report = Report()
    check_checker(report)
    resolved = check_pins(report, pins_path, profile)
    found: dict[str, Any] = {}
    if resolved is not None:
        found = check_tools(report, resolved, strict=strict)
    check_gpu(report, profile, found.get("ptxas", {}).get("version"), require_gpu)
    report.sections = _plain(report.sections)
    return report


def render(report: Report) -> str:
    lines = []
    checker = report.sections.get("checker", {})
    lines.append(f"checker    {checker.get('path')}  [{checker.get('source')}]")
    if checker.get("sha256"):
        lines.append(f"           sha256 {checker['sha256']}")
    pins = report.sections.get("pins", {})
    lines.append(f"pins       {pins.get('path')}  profile {pins.get('profile')}")
    if pins.get("sha256"):
        lines.append(f"           sha256 {pins['sha256']}")
    lines.append(f"policy     {report.sections.get('policy', 'n/a')}")
    for name, entry in report.sections.get("tools", {}).items():
        lines.append(f"{name:<10} {entry.get('path', '-')}  [{entry.get('source', '-')}]")
        if entry.get("version"):
            lines.append(f"           version {entry['version']}")
        if entry.get("sha256"):
            lines.append(f"           sha256 {entry['sha256']}  {entry.get('status')}")
        elif entry.get("status"):
            lines.append(f"           {entry['status']}")
    gpu = report.sections.get("gpu", {})
    for device in gpu.get("devices", []):
        lines.append(f"gpu        {device['name']}  driver {device['driver']}  sm {device['compute_capability']}  "
                     f"profiles {', '.join(device['profiles']) or 'none'}")
    for message in report.warnings:
        lines.append("warning: " + message)
    for message in report.errors:
        lines.append("error: " + message)
    lines.append("kcert doctor: " + ("FAILED" if report.errors else "ok"))
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="kcert doctor",
        description="Report the checker, backend tools, and GPU this host would use, and fail clearly.",
    )
    parser.add_argument(
        "--pins",
        type=Path,
        default=default_pins(),
        help="toolchain pins file (default: KCERT_TOOLCHAIN_PINS, else docs/toolchain_pins.json or bundled pins)",
    )
    parser.add_argument("--profile", default=os.environ.get("KCERT_PROFILE") or profiles.DEFAULT_PROFILE,
                        choices=profiles.PROFILE_IDS, help="target profile (default: KCERT_PROFILE, else a100@v0)")
    parser.add_argument("--strict", action="store_true", help=f"refuse untested tools (as {toolchain.STRICT_ENV}=1)")
    parser.add_argument("--require-gpu", action="store_true", help="fail when no supported GPU and driver are found")
    parser.add_argument("--json", action="store_true", help="print the report as JSON")
    args = parser.parse_args(argv)
    report = run(args.pins.expanduser().resolve(), args.profile, args.require_gpu,
                 strict=True if args.strict else None)
    if args.json:
        print(json.dumps({**report.sections, "warnings": report.warnings, "errors": report.errors,
                          "ok": not report.errors}, indent=2))
    else:
        print(render(report))
    return 1 if report.errors else 0


if __name__ == "__main__":
    sys.exit(main())
