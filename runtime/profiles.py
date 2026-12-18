"""Target profiles: the device and backend description of each KDSL target (#562).

``runtime/target_profiles.json`` describes each admitted profile: the PTX
target and version, the cubin architecture, the device checks, the pinned
toolkit contents and the resource limits. The backend, the cubin inspector and
the native launchers read these values instead of A100 constants. ``a100@v0``
is the default; ``h100@v0`` (#577) is compile-only on hosts without an H100:
the backend builds and inspects its kernels, and every launcher refuses a
device whose compute capability and name differ from the profile.

This module is trusted Python. The resource limits duplicate extracted Rocq
values; ``test/local/test_target_profiles.py`` compares them with the limits
that the built compiler reports through its ``profiles`` operation.

A toolchain pins file is either a single-profile file (its top-level
``profile`` names the one profile it serves; every existing pins file has this
form) or a multi-profile file with a ``profiles`` section whose entries
override the shared ``tools``, ``paths`` and ``sha256`` sections for one
profile. ``sha256`` sections are optional; they add tested tool contents (#550).

Tool contents are recorded, not enforced (#1626): each build receipt labels every tool ``tested`` (its
sha256 is in the profile's tested set or the pins' ``sha256``) or ``untested``. With ``KCERT_STRICT_TOOLCHAIN=1``
the backend refuses untested contents (``runtime.toolchain.record_tools``); :func:`check_tool_contents` is the
always-strict check of ``scripts/check_toolchain.py``. Pins ``paths`` are hints only; ``runtime/toolchain.py``
resolves the tools on each host.
"""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import re
from typing import Any
from runtime.file_digest import file_sha256

ROOT = Path(__file__).resolve().parents[1]
DESCRIPTION = ROOT / "runtime/target_profiles.json"
SCHEMA = "kcert.target-profiles/v1"
STRICT_FLAGS = {"fp_contract": "off", "flush_to_zero": False, "fast_math": False}
PINNED_TOOLS = ("mlir_opt", "ptxas", "cuobjdump")
_HASH = re.compile(r"[0-9a-f]{64}")
_BACKENDS = {"nvptx", "neuron-nki", "mosaic-tpu"}
_NVPTX_FIELDS = {
    "device_family", "selection_profiles", "sm_target", "ptx_feature",
    "ptx_version", "cubin_sm", "device", "toolkit", "limits",
}
_NEURON_NKI_FIELDS = {
    "backend", "device_family", "selection_profiles", "nc_arch", "target_instance",
    "lnc", "sbuf_partitions", "sbuf_partition_bytes", "sbuf_bytes",
    "psum_banks", "psum_bank_fp32_elems", "psum_bytes", "cc_flags",
}
_MOSAIC_TPU_FIELDS = {
    "backend", "device_family", "selection_profiles", "tpu_arch", "mxu_dim",
    "vreg_sublanes", "vreg_lanes", "vmem_bytes", "smem_bytes", "dma_sems",
}
_LIMITS = {"registers_per_thread", "registers_per_block", "static_workgroup_bytes", "optin_workgroup_bytes_per_block",
           "workgroup_bytes_per_sm", "block_threads", "block_dim", "grid_dim", "stack_bytes_per_thread",
           "local_bytes_per_thread", "resident_warps_per_sm", "resident_blocks_per_sm", "register_allocation_unit",
           "register_sub_partitions",
           "workgroup_allocation_unit", "workgroup_reserved_bytes_per_block"}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError("target profile description: " + message)


def _hashes(value: Any) -> bool:
    return isinstance(value, list) and bool(value) and all(isinstance(item, str) and _HASH.fullmatch(item) for item in value)


def _device_names(value: Any) -> bool:
    """A device name check: one substring, or a nonempty list of alternatives (h100@v0: H100 or H200)."""
    if isinstance(value, str):
        return bool(value)
    return isinstance(value, list) and bool(value) and all(isinstance(item, str) and item for item in value)


def _positive(value: Any) -> bool:
    return type(value) is int and value > 0


def _validate(data: Any) -> dict[str, Any]:
    _require(isinstance(data, dict) and set(data) == {"schema", "default", "toolchain", "profiles"}, "unknown layout")
    _require(data["schema"] == SCHEMA, "unknown schema")
    _require(isinstance(data["profiles"], dict) and data["default"] in data["profiles"], "the default profile is missing")
    toolchain = data["toolchain"]
    _require(isinstance(toolchain, dict) and set(toolchain) == {"mlir_opt"}, "unknown shared toolchain")
    _require(isinstance(toolchain["mlir_opt"], dict) and all(isinstance(k, str) and _hashes(v)
             for k, v in toolchain["mlir_opt"].items()), "malformed mlir-opt contents")
    selections = set()
    for name, entry in data["profiles"].items():
        _require(isinstance(name, str) and re.fullmatch(r"[a-z0-9_]+@v[0-9]+", name) is not None, "malformed profile id")
        _require(isinstance(entry, dict), f"{name}: profile entry must be a dict")
        backend = entry.get("backend", "nvptx")
        _require(isinstance(backend, str) and backend in _BACKENDS, f"{name}: unknown backend {backend!r}")
        _require(isinstance(entry.get("device_family"), str) and bool(entry["device_family"]),
                 f"{name}: malformed device_family")
        _require(isinstance(entry.get("selection_profiles"), list) and entry["selection_profiles"]
                 and all(isinstance(item, str) for item in entry["selection_profiles"]), f"{name}: malformed selections")
        _require(not selections & set(entry["selection_profiles"]), f"{name}: a selection profile names two profiles")
        selections |= set(entry["selection_profiles"])
        if backend == "neuron-nki":
            _require(set(entry) == _NEURON_NKI_FIELDS, f"{name}: unknown neuron-nki fields")
            _require(isinstance(entry["nc_arch"], str) and re.fullmatch(r"nc_v[0-9]+", entry["nc_arch"]) is not None,
                     f"{name}: malformed nc_arch")
            _require(isinstance(entry["target_instance"], str)
                     and re.fullmatch(r"trn[0-9]+[a-z0-9_-]*", entry["target_instance"]) is not None,
                     f"{name}: malformed target_instance")
            _require(_positive(entry["lnc"]), f"{name}: lnc")
            _require(_positive(entry["sbuf_partitions"]), f"{name}: sbuf_partitions")
            _require(_positive(entry["sbuf_partition_bytes"]), f"{name}: sbuf_partition_bytes")
            _require(_positive(entry["sbuf_bytes"]), f"{name}: sbuf_bytes")
            _require(entry["sbuf_partitions"] * entry["sbuf_partition_bytes"] == entry["sbuf_bytes"],
                     f"{name}: sbuf_bytes mismatch")
            _require(_positive(entry["psum_banks"]), f"{name}: psum_banks")
            _require(_positive(entry["psum_bank_fp32_elems"]), f"{name}: psum_bank_fp32_elems")
            _require(_positive(entry["psum_bytes"]), f"{name}: psum_bytes")
            _require(entry["sbuf_partitions"] * entry["psum_banks"] * entry["psum_bank_fp32_elems"] * 4
                     == entry["psum_bytes"], f"{name}: psum_bytes mismatch")
            _require(isinstance(entry["cc_flags"], list) and bool(entry["cc_flags"])
                     and all(isinstance(flag, str) and bool(flag) for flag in entry["cc_flags"]),
                     f"{name}: malformed cc_flags")
            continue
        if backend == "mosaic-tpu":
            _require(set(entry) == _MOSAIC_TPU_FIELDS, f"{name}: unknown mosaic-tpu fields")
            _require(isinstance(entry["tpu_arch"], str)
                     and re.fullmatch(r"tpu_v[0-9]+[a-z0-9_]*", entry["tpu_arch"]) is not None,
                     f"{name}: malformed tpu_arch")
            _require(_positive(entry["mxu_dim"]) and entry["mxu_dim"] % 128 == 0, f"{name}: mxu_dim")
            _require(_positive(entry["vreg_sublanes"]), f"{name}: vreg_sublanes")
            _require(_positive(entry["vreg_lanes"]), f"{name}: vreg_lanes")
            _require(_positive(entry["vmem_bytes"]) and entry["vmem_bytes"] % 4096 == 0, f"{name}: vmem_bytes")
            _require(_positive(entry["smem_bytes"]) and entry["smem_bytes"] % 4096 == 0, f"{name}: smem_bytes")
            _require(_positive(entry["dma_sems"]), f"{name}: dma_sems")
            continue
        _require(set(entry) - {"backend"} == _NVPTX_FIELDS, f"{name}: unknown fields")
        _require(re.fullmatch(r"sm_[0-9]+[af]?", entry["sm_target"]) is not None, f"{name}: malformed sm target")
        _require(re.fullmatch(r"\+ptx[0-9]+", entry["ptx_feature"]) is not None, f"{name}: malformed PTX feature")
        _require(re.fullmatch(r"[0-9]+\.[0-9]+", entry["ptx_version"]) is not None, f"{name}: malformed PTX version")
        _require(re.fullmatch(r"[0-9]+[af]?", entry["cubin_sm"]) is not None, f"{name}: malformed cubin architecture")
        device = entry["device"]
        _require(isinstance(device, dict) and set(device) == {"compute_capability", "name_contains"}
                 and isinstance(device["compute_capability"], list) and len(device["compute_capability"]) == 2
                 and all(type(v) is int and v >= 0 for v in device["compute_capability"])
                 and _device_names(device["name_contains"]), f"{name}: malformed device check")
        toolkit = entry["toolkit"]
        _require(isinstance(toolkit, dict) and set(toolkit) == {"cuda", "ptxas_version", "ptxas_sha256", "cuobjdump_sha256",
                 "libdevice_sha256"} and isinstance(toolkit["cuda"], str) and isinstance(toolkit["ptxas_version"], str)
                 and _hashes(toolkit["ptxas_sha256"]) and _hashes(toolkit["cuobjdump_sha256"])
                 and isinstance(toolkit["libdevice_sha256"], str) and _HASH.fullmatch(toolkit["libdevice_sha256"]),
                 f"{name}: malformed toolkit")
        limits = entry["limits"]
        _require(isinstance(limits, dict) and set(limits) == _LIMITS, f"{name}: unknown limits")
        for key, value in limits.items():
            if key in ("block_dim", "grid_dim"):
                _require(isinstance(value, list) and len(value) == 3 and all(_positive(v) for v in value), f"{name}: {key}")
            else:
                _require(_positive(value), f"{name}: {key}")
    return data


_DATA = _validate(json.loads(DESCRIPTION.read_text()))
DEFAULT_PROFILE: str = _DATA["default"]
ALL_PROFILE_IDS: tuple[str, ...] = tuple(sorted(_DATA["profiles"]))
PROFILE_IDS: tuple[str, ...] = tuple(
    sorted(name for name, entry in _DATA["profiles"].items() if entry.get("backend", "nvptx") == "nvptx")
)
NEURON_PROFILE_IDS: tuple[str, ...] = tuple(
    sorted(name for name, entry in _DATA["profiles"].items() if entry.get("backend") == "neuron-nki")
)
TPU_PROFILE_IDS: tuple[str, ...] = tuple(
    sorted(name for name, entry in _DATA["profiles"].items() if entry.get("backend") == "mosaic-tpu")
)


def backend_for_profile(name: str = DEFAULT_PROFILE) -> str:
    """The backend kind ('nvptx', 'neuron-nki', or 'mosaic-tpu') of profile ``name``."""
    return profile(name).get("backend", "nvptx")


def profile(name: str = DEFAULT_PROFILE) -> dict[str, Any]:
    """A copy of one profile description. Unknown profile ids are refused."""
    if type(name) is not str or name not in _DATA["profiles"]:
        raise ValueError(f"unknown target profile: {name!r}")
    result = copy.deepcopy(_DATA["profiles"][name])
    result["id"] = name
    return result


def environment_profile() -> str | None:
    """The session profile that ``KCERT_PROFILE`` selects for a ``Compiler(profile=None)`` (#588).

    A runner host whose device is not the default's (for example an H100 host for ``h100@v0``) sets ``KCERT_PROFILE``
    in its activation script, so existing native suites open their sessions under its profile. Unset, empty
    or the default profile gives ``None``: the session sends no profile field and its request bytes are
    unchanged. An unknown profile id is refused.
    """
    name = os.environ.get("KCERT_PROFILE") or None
    if name is None:
        return None
    profile(name)
    return None if name == DEFAULT_PROFILE else name


def profile_for_target(target: Any) -> str:
    """The profile id of a compiler target selection (the description's ``target``)."""
    if not isinstance(target, dict):
        raise ValueError("the compiler target selection is missing")
    for name, entry in _DATA["profiles"].items():
        if target.get("profile") in entry["selection_profiles"]:
            backend = entry.get("backend", "nvptx")
            if backend == "neuron-nki":
                expected_arch = entry["nc_arch"]
            elif backend == "mosaic-tpu":
                expected_arch = entry["tpu_arch"]
            else:
                expected_arch = entry["sm_target"]
            if target.get("architecture") != expected_arch:
                raise ValueError("the compiler target architecture differs from its profile")
            return name
    raise ValueError(f"no target profile admits the selection {target.get('profile')!r}")


def profile_for_description(description: Any) -> str:
    """The profile of a compiler description; a recorded ``target_profile`` must agree with its target."""
    if not isinstance(description, dict):
        raise ValueError("the compiler description is missing")
    name = profile_for_target(description.get("target"))
    if "target_profile" in description and description["target_profile"] != name:
        raise ValueError("the recorded target profile differs from the target selection")
    return name


def resolve_pins(pins: Any, name: str = DEFAULT_PROFILE) -> dict[str, Any]:
    """The tools, paths, flags and content pins that ``pins`` gives profile ``name``.

    A single-profile pins file must name ``name`` as its ``profile``. A
    multi-profile file must list ``name`` in ``profiles``. The selected
    toolchain must match the profile's target and pinned ptxas version and
    use the strict numerical flags.
    """
    description = profile(name)
    if not isinstance(pins, dict):
        raise ValueError("the toolchain pins are malformed")
    shared = {key: copy.deepcopy(pins.get(key, {})) for key in ("tools", "paths", "sha256")}
    sm_target = pins.get("sm_target")
    if "profiles" in pins:
        entries = pins["profiles"]
        if not isinstance(entries, dict) or name not in entries or not isinstance(entries[name], dict):
            raise ValueError(f"the toolchain pins do not serve the {name} profile")
        entry = entries[name]
        if set(entry) - {"sm_target", "tools", "paths", "sha256"}:
            raise ValueError("unknown per-profile pins field")
        for key in ("tools", "paths", "sha256"):
            if not isinstance(entry.get(key, {}), dict) or not isinstance(shared[key], dict):
                raise ValueError("malformed per-profile pins")
            shared[key].update(copy.deepcopy(entry.get(key, {})))
        sm_target = entry.get("sm_target", sm_target)
    elif pins.get("profile") != name:
        raise ValueError(f"the toolchain pins serve {pins.get('profile')!r}, not {name}")
    if (sm_target != description["sm_target"] or pins.get("flags") != STRICT_FLAGS
            or not all(isinstance(shared[key], dict) for key in ("tools", "paths", "sha256"))):
        raise ValueError(f"The backend requires the strict {description['device_family']} toolchain profile")
    if shared["tools"].get("ptxas") != description["toolkit"]["ptxas_version"]:
        raise ValueError(f"the pinned ptxas version differs from the {name} toolkit")
    if any(key not in PINNED_TOOLS or not isinstance(value, str) or not _HASH.fullmatch(value)
           for key, value in shared["sha256"].items()):
        raise ValueError("malformed tool content pins")
    return {"profile": name, "sm_target": sm_target, "flags": copy.deepcopy(pins["flags"]), **shared}


def expected_tool_sha256(resolved: dict[str, Any], tool: str) -> frozenset[str]:
    """Tested contents of one backend tool: the pins' own hash, otherwise the recorded contents."""
    if tool == "libdevice":
        return frozenset([profile(resolved["profile"])["toolkit"]["libdevice_sha256"]])
    if tool not in PINNED_TOOLS:
        raise ValueError("unknown backend tool")
    if tool in resolved["sha256"]:
        return frozenset([resolved["sha256"][tool]])
    if tool == "mlir_opt":
        return frozenset(_DATA["toolchain"]["mlir_opt"].get(resolved["tools"].get("llvm_mlir"), ()))
    return frozenset(profile(resolved["profile"])["toolkit"][tool + "_sha256"])


def check_tool_contents(resolved: dict[str, Any], paths: dict[str, Path]) -> dict[str, str]:
    """Hash each backend tool and refuse untested contents (#550); the strict-toolchain check."""
    digests = {}
    for tool, path in paths.items():
        digest = file_sha256(path)
        if digest not in expected_tool_sha256(resolved, tool):
            raise ValueError(f"the {tool} contents differ from the pinned toolchain; record its sha256 in the pins")
        digests[tool] = digest
    return digests


def device_matches(name: str, compute_capability: tuple[int, int], device_name: str) -> bool:
    """Whether a CUDA device has the compute capability and name of profile ``name``."""
    entry = profile(name)
    if entry.get("backend", "nvptx") != "nvptx":
        return False
    check = entry["device"]
    names = [check["name_contains"]] if isinstance(check["name_contains"], str) else check["name_contains"]
    return tuple(compute_capability) == tuple(check["compute_capability"]) and any(item in device_name for item in names)


def native_device_profile(description: Any, compute_capability: tuple[int, int], device_name: str) -> str:
    """The profile of a compiler description, refusing a device that differs from it."""
    name = profile_for_description(description)
    if not device_matches(name, compute_capability, device_name):
        raise ValueError(f"native device differs from the {profile(name)['device_family']} profile")
    return name


def pinned_driver(pins: Any, name: str) -> str:
    """The CUDA driver version that ``pins`` gives profile ``name``."""
    driver = resolve_pins(pins, name)["tools"].get("cuda_driver")
    if not isinstance(driver, str) or not driver:
        raise ValueError("the toolchain pins do not name a CUDA driver")
    return driver
