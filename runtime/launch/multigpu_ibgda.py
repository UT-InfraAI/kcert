"""NVSHMEM IBGDA multi-node / multi-GPU transport runtime for KCert (``P_M4``).

Implements the minimal-TCB Python runtime companion to
``runtime/launch/kcert_ibgda_device.cu`` and ``runtime/backend/verify_emitted_sync.py``:

1. **Availability probing** (``find_nvshmem_paths``, ``is_ibgda_available``):
   Probes ``TACC_NVSHMEM_INC`` / ``TACC_NVSHMEM_LIB``, ``NVSHMEM_HOME``,
   ``/opt/apps/nvshmem``, and standard toolkit/wheel paths without crashing when
   NVSHMEM is absent.
2. **Device wrapper & host shim compilation** (``build_ibgda_device_artifacts``):
   Race-free (``fcntl.flock`` + atomic ``os.replace``) compilation of
   ``kcert_ibgda_device.cu`` into:
     - ``kcert_ibgda_device_<sm>.o`` (``nvcc -O3 -arch=<sm> -dc``) for ``nvlink``
     - ``libkcert_ibgda_host_<sm>.so`` (``nvcc -O3 -arch=<sm> -shared``) for ctypes
3. **Fail-closed PTX -> NVSHMEM device-linked cubin pipeline**
   (``link_ptx_with_ibgda_nvshmem``):
   Runs ``assert_emitted_sync_valid`` (``P_M4`` ``ProxyRdma`` ordering + receiver
   ``ld.acquire.sys`` L1-coherency) **before** invoking ``ptxas -c`` and
   ``nvlink`` against ``kcert_ibgda_device_<sm>.o`` + ``libnvshmem_device.a``.
4. **Zero-MPI NVSHMEM bootstrap & symmetric memory runtime**
   (``IbgdaSymmetricAllocation``, ``IbgdaLoadedKernel``,
   ``MultiGpuIbgdaProcessContext``):
   Exchanges ``nvshmemx_uniqueid_t`` bytes via ``torch.distributed.broadcast_object_list``
   (working natively under ``torchrun``), calls ``nvshmemx_cumodule_init`` on
   every loaded cubin, exposes zero-copy PyTorch tensor views via
   ``__cuda_array_interface__``, and enforces the ``HostStreamBankReuse``
   stream-switch ``cudaEvent`` bridge contract over 2-bank ping-pong pools.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass, field
try:
    import fcntl
except ImportError:  # pragma: no cover - POSIX-only
    fcntl = None  # type: ignore[assignment]
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
from typing import Any, Callable, Sequence
import uuid
import weakref

try:
    import torch
    import torch.distributed as dist
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]

from runtime.backend.verify_emitted_sync import (
    assert_emitted_sync_valid,
)
from runtime.launch.cooperative import (
    DEFAULT_WATCHDOG_SECONDS,
    LaunchWatchdog,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    MultiGpuPlanRejected,
)
from runtime.launch.multigpu_ipc import (
    CUDA_SUCCESS,
    CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
    CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
    CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
    _CudaArrayInterfaceView,
    _bind_ipc_driver,
    _check_cuda,
    _dtype_to_cai_typestr,
    _pack_kernel_arg,
    _resolve_stream_ptr,
    _restore_current_context,
    _save_current_context,
    _sync_local_gpu,
    _zero_device_memory,
    load_ipc_cuda_driver,
)

try:
    from runtime.launch import fastlaunch as _fastlaunch
except Exception:  # pragma: no cover - optional C fastlaunch
    _fastlaunch = None  # type: ignore[assignment]

KCERT_IBGDA_DEVICE_CU: Path = Path(__file__).resolve().parent / "kcert_ibgda_device.cu"

IBGDA_COLLECTIVE_ABI: tuple[str, ...] = (
    "pointer",
    "pointer",
    "pointer",
    "pointer",
    "i64",
    "i32",
    "i32",
    "i64",
)

_SM_ARCH_RE = re.compile(r"^sm_[0-9]+[a-z]?$")

_NVSHMEM_INIT_LOCK = threading.Lock()
_NVSHMEM_INITIALIZED = False


# ---------------------------------------------------------------------------
# 1. NVSHMEM & CUDA toolchain discovery
# ---------------------------------------------------------------------------


def _validate_sm_arch(sm: str) -> str:
    if not isinstance(sm, str) or not _SM_ARCH_RE.fullmatch(sm):
        raise ValueError(f"multigpu_ibgda: invalid SM architecture {sm!r} (expected e.g. 'sm_90a')")
    return sm


def _find_cuda_tool(name: str) -> Path | None:
    """Locate a CUDA CLI tool (``nvcc``, ``ptxas``, ``nvlink``)."""
    env_key = f"KCERT_{name.upper()}"
    override = os.environ.get(env_key)
    if override:
        p = Path(override).expanduser()
        if p.is_file() and os.access(p, os.X_OK):
            return p.resolve()
        found = shutil.which(override)
        if found:
            return Path(found).resolve()

    for cuda_env in ("CUDA_HOME", "CUDA_PATH", "TACC_CUDA_DIR"):
        root = os.environ.get(cuda_env)
        if root:
            cand = Path(root).expanduser() / "bin" / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return cand.resolve()

    found = shutil.which(name)
    if found:
        return Path(found).resolve()
    return None


def _resolve_host_lib(lib_dir: Path) -> Path | None:
    """Locate ``libnvshmem_host.so`` (or versioned ``.so.*`` / static ``.a``) in ``lib_dir``."""
    for name in ("libnvshmem_host.so", "libnvshmem_host.a"):
        cand = lib_dir / name
        if cand.is_file():
            return cand.resolve()
    if lib_dir.is_dir():
        versioned = sorted(lib_dir.glob("libnvshmem_host.so.*"))
        for cand in versioned:
            if cand.is_file():
                return cand.resolve()
    return None


def _probe_nvshmem_pair(inc_dir: Path, lib_dir: Path) -> dict[str, Path] | None:
    """Return resolved NVSHMEM path dict if headers + device/host libs all exist."""
    if not (inc_dir.is_dir() and lib_dir.is_dir()):
        return None
    if not ((inc_dir / "nvshmem.h").is_file() and (inc_dir / "nvshmemx.h").is_file()):
        return None
    device_lib = lib_dir / "libnvshmem_device.a"
    if not device_lib.is_file():
        return None
    host_lib = _resolve_host_lib(lib_dir)
    if host_lib is None:
        return None
    return {
        "include": inc_dir.resolve(),
        "lib": lib_dir.resolve(),
        "device_lib": device_lib.resolve(),
        "host_lib": host_lib,
    }


def _probe_nvshmem_root(root: Path) -> dict[str, Path] | None:
    if not root.is_dir():
        return None
    inc_dir = root / "include"
    for lib_sub in ("lib", "lib64"):
        found = _probe_nvshmem_pair(inc_dir, root / lib_sub)
        if found is not None:
            return found
    return None


def find_nvshmem_paths() -> dict[str, Path] | None:
    """Probe environment variables and standard install paths for NVSHMEM headers & libs.

    Search priority:
      1. ``TACC_NVSHMEM_INC`` + ``TACC_NVSHMEM_LIB`` (TACC Vista / Lonestar modules)
      2. ``KCERT_NVSHMEM_HOME`` / ``NVSHMEM_HOME`` / ``TACC_NVSHMEM_DIR``
      3. Standard system/HPC directories (``/opt/apps/nvshmem``, ``/usr/local/nvshmem``,
         ``/opt/nvidia/nvshmem``, ``/usr``)
      4. Installed ``nvidia.nvshmem`` Python wheel (when present)

    Returns ``{"include", "lib", "device_lib", "host_lib"}`` or ``None`` if absent.
    """
    # 1. Explicit TACC include + lib env vars
    tacc_inc = os.environ.get("TACC_NVSHMEM_INC")
    tacc_lib = os.environ.get("TACC_NVSHMEM_LIB")
    if tacc_inc and tacc_lib:
        found = _probe_nvshmem_pair(Path(tacc_inc).expanduser(), Path(tacc_lib).expanduser())
        if found is not None:
            return found

    # 2. Root-based environment variables
    for env_var in ("KCERT_NVSHMEM_HOME", "NVSHMEM_HOME", "TACC_NVSHMEM_DIR"):
        val = os.environ.get(env_var)
        if val:
            found = _probe_nvshmem_root(Path(val).expanduser())
            if found is not None:
                return found

    # 3. Standard HPC & system install roots
    standard_roots = [
        Path("/opt/apps/nvshmem"),
        Path("/usr/local/nvshmem"),
        Path("/opt/nvidia/nvshmem"),
        Path("/usr"),
    ]
    for root in standard_roots:
        found = _probe_nvshmem_root(root)
        if found is not None:
            return found

    # 4. Standard Debian/Ubuntu multi-arch package layout (/usr/include/nvshmem_*)
    usr_inc = Path("/usr/include")
    if usr_inc.is_dir():
        for inc_cand in sorted(usr_inc.glob("nvshmem*"), reverse=True):
            for lib_cand in (
                Path("/usr/lib/x86_64-linux-gnu"),
                Path("/usr/lib/aarch64-linux-gnu"),
                Path("/usr/lib64"),
                Path("/usr/lib"),
            ):
                found = _probe_nvshmem_pair(inc_cand, lib_cand)
                if found is not None:
                    return found

    # 5. Optional Python wheel (nvidia-nvshmem-cu12)
    try:
        import importlib.util

        spec = importlib.util.find_spec("nvidia.nvshmem")
        if spec is not None and spec.submodule_search_locations:
            for loc in spec.submodule_search_locations:
                found = _probe_nvshmem_root(Path(loc))
                if found is not None:
                    return found
    except Exception:
        pass

    return None


def is_ibgda_available() -> bool:
    """Return True iff NVSHMEM headers/libs AND CUDA ``nvcc``/``ptxas``/``nvlink`` exist."""
    try:
        if find_nvshmem_paths() is None:
            return False
        return (
            _find_cuda_tool("nvcc") is not None
            and _find_cuda_tool("ptxas") is not None
            and _find_cuda_tool("nvlink") is not None
        )
    except Exception:
        return False


# ---------------------------------------------------------------------------
# 2. Device wrapper & host shim compilation + fail-closed PTX nvlink pipeline
# ---------------------------------------------------------------------------


def _default_ibgda_cache_dir() -> Path:
    env = os.environ.get("KCERT_IBGDA_CACHE_DIR") or os.environ.get("KCERT_MULTIGPU_CACHE_DIR")
    if env:
        return (Path(env).expanduser().resolve() / "ibgda").resolve()
    uid = os.getuid() if hasattr(os, "getuid") else 0
    return Path(tempfile.gettempdir()) / f"kcert_ibgda_cache_{uid}"


def _run_tool(cmd: Sequence[str], what: str) -> str:
    proc = subprocess.run(
        [str(c) for c in cmd],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        raise RuntimeError(
            f"multigpu_ibgda: {what} failed (rc={proc.returncode}): {detail}\n"
            f"  cmd: {' '.join(str(c) for c in cmd)}"
        )
    return proc.stdout or ""


def _atomic_file_build(
    target_path: Path,
    stamp_path: Path,
    expected_stamp: str,
    build_fn: Callable[[Path], None],
) -> Path:
    """Race-free content-stamped build using ``fcntl.flock`` + ``os.replace``."""
    target_path.parent.mkdir(parents=True, exist_ok=True)
    if target_path.is_file() and stamp_path.is_file():
        try:
            if stamp_path.read_text(encoding="ascii").strip() == expected_stamp:
                return target_path
        except OSError:
            pass

    lock_path = target_path.parent / f".{target_path.name}.lock"
    with open(lock_path, "a+b") as lock_file:
        if fcntl is not None:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            if target_path.is_file() and stamp_path.is_file():
                try:
                    if stamp_path.read_text(encoding="ascii").strip() == expected_stamp:
                        return target_path
                except OSError:
                    pass

            tmp_out = target_path.parent / (
                f".{target_path.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp{target_path.suffix}"
            )
            try:
                build_fn(tmp_out)
                if not tmp_out.is_file():
                    raise RuntimeError(f"multigpu_ibgda: build did not produce {tmp_out}")
                os.replace(tmp_out, target_path)
                tmp_stamp = target_path.parent / (
                    f".{stamp_path.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp"
                )
                tmp_stamp.write_text(expected_stamp + "\n", encoding="ascii")
                os.replace(tmp_stamp, stamp_path)
            finally:
                if tmp_out.exists():
                    try:
                        tmp_out.unlink()
                    except OSError:
                        pass
        finally:
            if fcntl is not None:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    return target_path


def build_ibgda_device_artifacts(
    sm: str,
    cache_dir: Path | str | None = None,
    *,
    nvshmem_paths: dict[str, Path] | None = None,
    source_cu: Path | None = None,
) -> tuple[Path, Path]:
    """Compile ``kcert_ibgda_device.cu`` into relocatable device object and host shared lib.

    Produces inside ``cache_dir``:
      1. ``kcert_ibgda_device_<sm>.o`` via ``nvcc -O3 -arch=<sm> -dc``
      2. ``libkcert_ibgda_host_<sm>.so`` via
         ``nvcc -O3 -arch=<sm> -DKCERT_IBGDA_HOST_ONLY -shared -Xcompiler -fPIC``
         linked against ``-lnvshmem_host -lcuda``.

    Returns ``(device_obj_path, host_so_path)``.
    """
    sm_clean = _validate_sm_arch(sm)
    nv_paths = nvshmem_paths if nvshmem_paths is not None else find_nvshmem_paths()
    if nv_paths is None:
        raise RuntimeError(
            "multigpu_ibgda: NVSHMEM installation not found; set TACC_NVSHMEM_INC / "
            "TACC_NVSHMEM_LIB or NVSHMEM_HOME"
        )
    nvcc = _find_cuda_tool("nvcc")
    if nvcc is None:
        raise RuntimeError("multigpu_ibgda: nvcc not found in PATH or CUDA_HOME")

    cu_path = (source_cu or KCERT_IBGDA_DEVICE_CU).expanduser().resolve()
    if not cu_path.is_file():
        raise FileNotFoundError(f"multigpu_ibgda: device wrapper source not found: {cu_path}")

    out_dir = (
        Path(cache_dir).expanduser().resolve()
        if cache_dir is not None
        else _default_ibgda_cache_dir()
    )
    out_dir.mkdir(parents=True, exist_ok=True)

    src_hash = hashlib.sha256(cu_path.read_bytes()).hexdigest()
    stamp = hashlib.sha256(
        f"{src_hash}|{sm_clean}|{nv_paths['include']}|{nv_paths['lib']}".encode("utf-8")
    ).hexdigest()

    dev_obj = out_dir / f"kcert_ibgda_device_{sm_clean}.o"
    dev_stamp = out_dir / f".kcert_ibgda_device_{sm_clean}.o.sha256"
    host_so = out_dir / f"libkcert_ibgda_host_{sm_clean}.so"
    host_stamp = out_dir / f".libkcert_ibgda_host_{sm_clean}.so.sha256"

    inc_dir = str(nv_paths["include"])
    lib_dir = str(nv_paths["lib"])

    def _build_dev(tmp_out: Path) -> None:
        _run_tool(
            [
                str(nvcc),
                "-O3",
                f"-arch={sm_clean}",
                "-dc",
                f"-I{inc_dir}",
                str(cu_path),
                "-o",
                str(tmp_out),
            ],
            f"nvcc device compile ({sm_clean})",
        )

    def _build_host(tmp_out: Path) -> None:
        _run_tool(
            [
                str(nvcc),
                "-O3",
                f"-arch={sm_clean}",
                "-DKCERT_IBGDA_HOST_ONLY",
                "-shared",
                "-Xcompiler",
                "-fPIC",
                f"-I{inc_dir}",
                str(cu_path),
                "-o",
                str(tmp_out),
                f"-L{lib_dir}",
                "-Xlinker",
                f"-rpath,{lib_dir}",
                "-lnvshmem_host",
                "-lcuda",
            ],
            f"nvcc host shared lib compile ({sm_clean})",
        )

    _atomic_file_build(dev_obj, dev_stamp, stamp, _build_dev)
    _atomic_file_build(host_so, host_stamp, stamp, _build_host)
    return dev_obj, host_so


def link_ptx_with_ibgda_nvshmem(
    ptx_text: str,
    sync_manifest: list[dict[str, Any]],
    sm: str,
    cache_dir: Path | str | None = None,
    verify: bool = True,
    *,
    entry_point: str | None = None,
    nvshmem_paths: dict[str, Path] | None = None,
) -> tuple[bytes, dict[str, Any]]:
    """Verify PTX under ``P_M4``, assemble relocatable device object, and ``nvlink`` with NVSHMEM.

    Fail-closed guarantee: when ``verify=True`` (default), ``assert_emitted_sync_valid``
    runs **before** invoking ``ptxas`` or ``nvlink``, so any ``P_M4`` violation
    (missing ``kcert_ibgda_quiet``, generic fence substitution, conditional quiet
    bypass, or missing ``ld.acquire.sys``) raises ``SyncTranslationValidationError``
    without ever invoking backend assembly or linking.
    """
    if not isinstance(ptx_text, str) or not ptx_text.strip():
        raise ValueError("multigpu_ibgda: ptx_text must be a non-empty string")

    # 1. Fail-closed P_M4 sync validation FIRST (before touching ptxas / nvlink).
    if verify:
        report = assert_emitted_sync_valid(
            sync_manifest=sync_manifest,
            ptx_text=ptx_text,
            entry_point=entry_point,
        )
        validation_report: dict[str, Any] = report.to_dict()
    else:
        validation_report = {"ok": None, "skipped": True}

    sm_clean = _validate_sm_arch(sm)
    nv_paths = nvshmem_paths if nvshmem_paths is not None else find_nvshmem_paths()
    if nv_paths is None:
        raise RuntimeError(
            "multigpu_ibgda: NVSHMEM installation not found; cannot device-link IBGDA PTX"
        )

    ptxas = _find_cuda_tool("ptxas")
    if ptxas is None:
        raise RuntimeError("multigpu_ibgda: ptxas not found in PATH or CUDA_HOME")
    nvlink = _find_cuda_tool("nvlink")
    if nvlink is None:
        raise RuntimeError("multigpu_ibgda: nvlink not found in PATH or CUDA_HOME")

    out_dir = (
        Path(cache_dir).expanduser().resolve()
        if cache_dir is not None
        else _default_ibgda_cache_dir()
    )
    out_dir.mkdir(parents=True, exist_ok=True)

    dev_obj, _host_so = build_ibgda_device_artifacts(
        sm_clean,
        out_dir,
        nvshmem_paths=nv_paths,
    )
    device_lib = nv_paths["device_lib"]

    ptx_bytes = ptx_text.encode("utf-8")
    dev_obj_hash = hashlib.sha256(dev_obj.read_bytes()).hexdigest()[:16]
    cubin_key = hashlib.sha256(
        ptx_bytes + f"|{sm_clean}|{dev_obj_hash}|{device_lib}".encode("utf-8")
    ).hexdigest()[:24]
    cubin_path = out_dir / f"kcert_ibgda_{sm_clean}_{cubin_key}.cubin"
    cubin_stamp = out_dir / f".kcert_ibgda_{sm_clean}_{cubin_key}.cubin.sha256"

    def _assemble_and_link(tmp_cubin: Path) -> None:
        tok = f"{os.getpid()}.{uuid.uuid4().hex[:8]}"
        tmp_ptx = out_dir / f".kcert_ibgda_{cubin_key}.{tok}.ptx"
        tmp_obj = out_dir / f".kcert_ibgda_{cubin_key}.{tok}.o"
        try:
            tmp_ptx.write_bytes(ptx_bytes)
            # 2. Assemble PTX to relocatable device object with standard `-c` flag.
            _run_tool(
                [
                    str(ptxas),
                    "-O3",
                    f"-arch={sm_clean}",
                    "-c",
                    str(tmp_ptx),
                    "-o",
                    str(tmp_obj),
                ],
                f"ptxas relocatable assemble ({sm_clean})",
            )
            # 3. Link user object + kcert_ibgda_device_<sm>.o + libnvshmem_device.a.
            _run_tool(
                [
                    str(nvlink),
                    f"-arch={sm_clean}",
                    "-o",
                    str(tmp_cubin),
                    str(tmp_obj),
                    str(dev_obj),
                    str(device_lib),
                ],
                f"nvlink IBGDA device link ({sm_clean})",
            )
        finally:
            for p in (tmp_ptx, tmp_obj):
                if p.exists():
                    try:
                        p.unlink()
                    except OSError:
                        pass

    _atomic_file_build(cubin_path, cubin_stamp, cubin_key, _assemble_and_link)
    return cubin_path.read_bytes(), validation_report


def _find_mlir_opt() -> Path:
    """Locate LLVM/MLIR ``mlir-opt`` without tripping on target-profile pin mismatches."""
    from runtime import toolchain

    env_override = os.environ.get("KCERT_MLIR_OPT")
    if env_override:
        cand = Path(env_override).expanduser()
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand.resolve()
        raise RuntimeError(f"multigpu_ibgda: KCERT_MLIR_OPT={env_override!r} is not an executable file")

    for root_var in ("KCERT_TOOLCHAIN_ROOT", "KDSL_TOOLCHAIN_ROOT"):
        tc_root = os.environ.get(root_var)
        if tc_root:
            cand = Path(tc_root).expanduser() / "llvm" / "bin" / "mlir-opt"
            if cand.is_file() and os.access(cand, os.X_OK):
                return cand.resolve()

    pins: dict[str, Any] | None = None
    try:
        pins_path = toolchain.default_pins_path()
        if pins_path.is_file():
            pins = json.loads(pins_path.read_text(encoding="utf-8"))
    except Exception:
        pins = None

    found = toolchain.locate("mlir_opt", pins)
    if found is not None:
        return found[0].resolve()

    for name in ("mlir-opt-22", "mlir-opt"):
        which = shutil.which(name)
        if which:
            return Path(which).resolve()

    raise RuntimeError(
        "multigpu_ibgda: mlir-opt not found; set KCERT_MLIR_OPT or KCERT_TOOLCHAIN_ROOT "
        "or provide precompiled PTX via KCERT_IBGDA_PRECOMPILED_PTX_DIR"
    )


def _select_ibgda_lowering_pipeline(chip: str) -> tuple[str, str]:
    """Return ``(profile, lowering_pipeline)`` for target SM architecture ``chip``."""
    from runtime.backend import mlir_nvvm

    sm_clean = _validate_sm_arch(chip)
    if sm_clean in ("sm_90", "sm_90a") or sm_clean.startswith("sm_9"):
        profile = "h100@v0"
    elif sm_clean == "sm_80" or sm_clean.startswith("sm_8"):
        profile = "a100@v0"
    else:
        profile = "h100@v0"
    pipeline = mlir_nvvm.lowering_pipeline("baseline", profile)
    if f"chip={sm_clean}" not in pipeline:
        pipeline = re.sub(r"chip=sm_[0-9]+[a-z]?", f"chip={sm_clean}", pipeline, count=1)
    return profile, pipeline


def _default_multigpu_core() -> Path:
    from runtime.toolchain import ROOT

    env = os.environ.get("KCERT_MULTIGPU_CORE")
    if env:
        return Path(env).expanduser().resolve()
    bundled = Path(__file__).resolve().parents[2] / "kcert" / "_bin" / "multigpu_core"
    if bundled.is_file():
        return bundled.resolve()
    return (ROOT / "outputs" / "public" / "multigpu_core").resolve()


def compile_ibgda_kernel_to_ptx(
    multigpu_core: Path | str,
    cli_args: Sequence[str],
    chip: str = "sm_90a",
) -> tuple[str, list[dict[str, Any]], str]:
    """Invoke ``multigpu_core`` to emit certified IBGDA MLIR and lower it to PTX via ``mlir-opt``.

    Selects ``h100@v0`` for ``sm_90``/``sm_90a`` and ``a100@v0`` for ``sm_80``, lowers using
    ``mlir_nvvm.lowering_pipeline("baseline", profile)`` + ``--gpu-module-to-binary=format=assembly``,
    and returns ``(ptx_text, sync_manifest, entry_point)``.
    """
    from runtime.backend import mlir_nvvm, multigpu_build

    core_path = Path(multigpu_core).expanduser().resolve()
    payload = multigpu_build.invoke_multigpu_core(core_path, [str(a) for a in cli_args])

    entry_point = payload.get("entry_point")
    mlir_text = payload.get("mlir")
    sync_manifest = payload.get("sync_manifest")
    if not isinstance(entry_point, str) or not entry_point.strip():
        raise RuntimeError(f"multigpu_ibgda: missing entry_point in multigpu_core output for {cli_args!r}")
    if not isinstance(mlir_text, str) or not mlir_text.strip():
        raise RuntimeError(f"multigpu_ibgda: missing MLIR in multigpu_core output for {cli_args!r}")
    if not isinstance(sync_manifest, list) or not sync_manifest:
        raise RuntimeError(f"multigpu_ibgda: missing or empty sync_manifest for {cli_args!r}")

    _profile, pipeline = _select_ibgda_lowering_pipeline(chip)
    mlir_opt = _find_mlir_opt()

    binary_pass = "--gpu-module-to-binary=format=assembly"
    ptxas = _find_cuda_tool("ptxas")
    if ptxas is not None:
        toolkit_root = ptxas.parent.parent
        if (toolkit_root / "nvvm" / "libdevice" / "libdevice.10.bc").is_file():
            binary_pass = f"--gpu-module-to-binary=format=assembly toolkit={toolkit_root}"

    with tempfile.TemporaryDirectory(prefix="kcert_ibgda_ptx_") as td:
        td_path = Path(td)
        in_mlir = td_path / "candidate.mlir"
        nvvm_mlir = td_path / "nvvm.mlir"
        asm_mlir = td_path / "assembly.mlir"
        in_mlir.write_text(mlir_text, encoding="utf-8")

        _run_tool(
            [str(mlir_opt), str(in_mlir), f"--pass-pipeline={pipeline}", "-o", str(nvvm_mlir)],
            f"mlir-opt lower IBGDA MLIR ({entry_point}, {chip})",
        )
        _run_tool(
            [str(mlir_opt), str(nvvm_mlir), binary_pass, "-o", str(asm_mlir)],
            f"mlir-opt gpu-module-to-binary ({entry_point}, {chip})",
        )
        ptx_bytes = mlir_nvvm.extract_ptx(asm_mlir.read_text(encoding="utf-8"))
        ptx_text = ptx_bytes.decode("ascii")

    return ptx_text, sync_manifest, entry_point


def _load_precompiled_ibgda_ptx(
    kernel_key: str,
) -> tuple[str, list[dict[str, Any]], str | None] | None:
    """Load ``<kernel_key>.ptx`` and ``<kernel_key>.manifest.json`` from ``KCERT_IBGDA_PRECOMPILED_PTX_DIR``."""
    pre_dir_env = os.environ.get("KCERT_IBGDA_PRECOMPILED_PTX_DIR")
    if not pre_dir_env:
        return None
    pre_dir = Path(pre_dir_env).expanduser().resolve()
    ptx_path = pre_dir / f"{kernel_key}.ptx"
    manifest_path = pre_dir / f"{kernel_key}.manifest.json"
    if not (ptx_path.is_file() and manifest_path.is_file()):
        return None
    ptx_text = ptx_path.read_text(encoding="utf-8")
    raw_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_entry: str | None = None
    if isinstance(raw_manifest, dict):
        sync_manifest = raw_manifest.get("sync_manifest")
        if isinstance(raw_manifest.get("entry_point"), str):
            manifest_entry = raw_manifest["entry_point"]
    else:
        sync_manifest = raw_manifest
    if not isinstance(sync_manifest, list) or not sync_manifest:
        raise RuntimeError(
            f"multigpu_ibgda: precompiled manifest {manifest_path} must be a non-empty list "
            "or object with non-empty 'sync_manifest'"
        )
    return ptx_text, sync_manifest, manifest_entry


def load_or_compile_ibgda_cubin(
    kernel_key: str,
    entry_point: str,
    cli_args: Sequence[str],
    sm: str,
    cache_dir: Path | str,
    multigpu_core: Path | str | None = None,
    verify: bool = True,
    *,
    nvshmem_paths: dict[str, Path] | None = None,
) -> tuple[bytes, dict[str, Any]]:
    """Obtain a sync-verified, NVSHMEM device-linked IBGDA cubin.

    Supports two zero-trust paths:
      1. Cross-arch precompiled PTX: if ``KCERT_IBGDA_PRECOMPILED_PTX_DIR`` contains
         ``<kernel_key>.ptx`` + ``<kernel_key>.manifest.json``, loads them directly
         (requiring neither ``multigpu_core`` nor ``mlir-opt`` on ``aarch64`` targets).
      2. Live compilation: invokes ``compile_ibgda_kernel_to_ptx(multigpu_core, cli_args, chip=sm)``.

    In BOTH paths, fail-closed ``assert_emitted_sync_valid`` runs before ``ptxas -c`` and
    ``nvlink``, and the final linked cubin is cached rank-safely (``fcntl.flock`` +
    atomic ``os.replace``) by ``(kernel_key, sm, sha256(ptx_text))`` inside ``cache_dir``.
    """
    sm_clean = _validate_sm_arch(sm)
    out_dir = Path(cache_dir).expanduser().resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    precompiled = _load_precompiled_ibgda_ptx(kernel_key)
    if precompiled is not None:
        ptx_text, sync_manifest, manifest_entry = precompiled
        resolved_entry = entry_point or manifest_entry or kernel_key
        source_kind = "precompiled_ptx"
    else:
        core_path = Path(multigpu_core).expanduser().resolve() if multigpu_core is not None else _default_multigpu_core()
        ptx_text, sync_manifest, compiled_entry = compile_ibgda_kernel_to_ptx(
            core_path,
            list(cli_args),
            chip=sm_clean,
        )
        resolved_entry = entry_point or compiled_entry
        source_kind = "compiled_mlir"

    ptx_sha = hashlib.sha256(ptx_text.encode("utf-8")).hexdigest()
    safe_key = re.sub(r"[^A-Za-z0-9_.-]+", "_", kernel_key)
    cached_cubin_path = out_dir / f"{safe_key}_{sm_clean}_{ptx_sha[:16]}.cubin"
    cached_stamp_path = out_dir / f".{safe_key}_{sm_clean}_{ptx_sha[:16]}.cubin.sha256"
    expected_stamp = f"{kernel_key}|{sm_clean}|{ptx_sha}"

    # Fast cache hit: STILL verify P_M4 sync invariant fail-closed before trusting cached cubin.
    if cached_cubin_path.is_file() and cached_stamp_path.is_file():
        try:
            if cached_stamp_path.read_text(encoding="ascii").strip() == expected_stamp:
                if verify:
                    rep = assert_emitted_sync_valid(
                        sync_manifest=sync_manifest,
                        ptx_text=ptx_text,
                        entry_point=resolved_entry,
                    )
                    report_dict: dict[str, Any] = rep.to_dict()
                else:
                    report_dict = {"ok": None, "skipped": True}
                cubin_bytes = cached_cubin_path.read_bytes()
                report_dict.update(
                    {
                        "kernel_key": kernel_key,
                        "entry_point": resolved_entry,
                        "sm": sm_clean,
                        "ptx_sha256": ptx_sha,
                        "cubin_sha256": hashlib.sha256(cubin_bytes).hexdigest(),
                        "source": source_kind,
                        "cache_hit": True,
                    }
                )
                return cubin_bytes, report_dict
        except OSError:
            pass

    # Fail-closed link (runs assert_emitted_sync_valid BEFORE ptxas/nvlink) + atomic named cache publish.
    report_holder: list[dict[str, Any]] = []

    def _build_named_cubin(tmp_cubin: Path) -> None:
        cubin_bytes_built, link_report = link_ptx_with_ibgda_nvshmem(
            ptx_text,
            sync_manifest,
            sm=sm_clean,
            cache_dir=out_dir,
            verify=verify,
            entry_point=resolved_entry,
            nvshmem_paths=nvshmem_paths,
        )
        tmp_cubin.write_bytes(cubin_bytes_built)
        report_holder.append(link_report)

    _atomic_file_build(cached_cubin_path, cached_stamp_path, expected_stamp, _build_named_cubin)
    cubin_bytes = cached_cubin_path.read_bytes()
    if report_holder:
        final_report = dict(report_holder[0])
        cache_hit = False
    else:
        # Another rank populated the named cache while we waited on the flock.
        if verify:
            rep = assert_emitted_sync_valid(
                sync_manifest=sync_manifest,
                ptx_text=ptx_text,
                entry_point=resolved_entry,
            )
            final_report = rep.to_dict()
        else:
            final_report = {"ok": None, "skipped": True}
        cache_hit = True

    final_report.update(
        {
            "kernel_key": kernel_key,
            "entry_point": resolved_entry,
            "sm": sm_clean,
            "ptx_sha256": ptx_sha,
            "cubin_sha256": hashlib.sha256(cubin_bytes).hexdigest(),
            "source": source_kind,
            "cache_hit": cache_hit,
        }
    )
    return cubin_bytes, final_report


def pack_ibgda_collective_args(
    sym_stg: int,
    sym_sig: int,
    local_src: int,
    local_dst: int,
    count: int,
    rank: int,
    world_size: int,
    epoch: int,
) -> tuple[
    ctypes.c_uint64,
    ctypes.c_uint64,
    ctypes.c_uint64,
    ctypes.c_uint64,
    ctypes.c_int64,
    ctypes.c_int32,
    ctypes.c_int32,
    ctypes.c_int64,
]:
    """Pack the exact 8-arg C ABI emitted by ``CollectiveIrPrinter.v`` for IBGDA kernels:

    ``(%sym_stg: ptr, %sym_sig: ptr, %local_src: ptr, %local_dst: ptr,
       %count: i64, %rank: i32, %world_size: i32, %epoch: i64)``.
    """
    return (
        ctypes.c_uint64(int(sym_stg)),
        ctypes.c_uint64(int(sym_sig)),
        ctypes.c_uint64(int(local_src)),
        ctypes.c_uint64(int(local_dst)),
        ctypes.c_int64(int(count)),
        ctypes.c_int32(int(rank)),
        ctypes.c_int32(int(world_size)),
        ctypes.c_int64(int(epoch)),
    )


# ---------------------------------------------------------------------------
# 3. HostStreamBankReuse stream-switch cudaEvent bridge & 2-bank ping-pong pool
# ---------------------------------------------------------------------------


def _stream_identity(stream: Any) -> int:
    """Return a canonical integer stream handle for cross-stream switch detection."""
    if stream is None:
        if torch is not None and torch.cuda.is_available():
            return int(torch.cuda.current_stream().cuda_stream)
        return 0
    if hasattr(stream, "cuda_stream"):
        return int(stream.cuda_stream)
    if isinstance(stream, ctypes.c_void_p):
        return int(stream.value or 0)
    return int(stream)


def _default_event_factory() -> Any:
    if torch is None or not torch.cuda.is_available():
        raise RuntimeError(
            "multigpu_ibgda: HostStreamBankReuseGuard requires PyTorch CUDA or an explicit event_factory"
        )
    return torch.cuda.Event(enable_timing=False)


class HostStreamBankReuseGuard:
    """Enforces the ``HostStreamBankReuse`` stream-switch ``cudaEvent`` bridge contract.

    In a 2-bank ping-pong symmetric staging pool, back-to-back launches on the
    **same** CUDA stream are ordered by CUDA stream FIFO semantics (zero extra
    events waited). Whenever the active launch switches to a **different** CUDA
    stream (``stream_id != last_stream_id`` or ``stream_id != bank_stream[bidx]``),
    this guard inserts non-blocking GPU-side ``stream.wait_event(prev_event)``
    bridge(s) BEFORE the new stream touches the symmetric bank or signal channel,
    preventing cross-stream WAR/RAW hazards without any CPU host synchronization.
    """

    def __init__(
        self,
        *,
        num_banks: int = 2,
        event_factory: Callable[[], Any] | None = None,
    ) -> None:
        if num_banks < 2:
            raise ValueError(f"HostStreamBankReuseGuard requires num_banks >= 2, got {num_banks}")
        self.num_banks = int(num_banks)
        self._event_factory = event_factory or _default_event_factory
        self._bank_seq: int = 0
        self._last_stream_id: int | None = None
        self._last_event: Any = None
        self._bank_last_stream_id: list[int | None] = [None] * self.num_banks
        self._bank_last_event: list[Any] = [None] * self.num_banks
        self.launches: int = 0
        self.stream_switches: int = 0
        self.bridge_waits: int = 0

    @property
    def bank_seq(self) -> int:
        return self._bank_seq

    @property
    def last_stream_id(self) -> int | None:
        return self._last_stream_id

    def next_bank_index(self) -> int:
        """Return the next ping-pong bank index (``0, 1, 0, 1, ...``)."""
        idx = self._bank_seq % self.num_banks
        self._bank_seq += 1
        return idx

    def _wait_event_on_stream(self, stream: Any, event: Any) -> None:
        if hasattr(stream, "wait_event"):
            stream.wait_event(event)
            return
        if torch is not None and torch.cuda.is_available():
            torch.cuda.current_stream().wait_event(event)
            return
        raise TypeError(
            f"Stream object {type(stream).__name__} does not support wait_event()"
        )

    def _record_event_on_stream(self, stream: Any, event: Any) -> None:
        if hasattr(event, "record"):
            event.record(stream)
            return
        if hasattr(stream, "record_event"):
            stream.record_event(event)
            return
        raise TypeError(
            f"Event object {type(event).__name__} does not support record()"
        )

    def before_launch(self, stream: Any, bank_idx: int) -> bool:
        """Bridge cross-stream transitions onto ``stream`` before touching ``bank_idx``.

        Returns ``True`` iff at least one ``wait_event`` bridge was inserted.
        """
        if not (0 <= bank_idx < self.num_banks):
            raise IndexError(f"bank_idx {bank_idx} out of range for {self.num_banks} banks")
        cur_sid = _stream_identity(stream)
        events_to_wait: list[Any] = []
        switched = False

        # 1. Pool-wide stream switch (orders cross-bank epoch / signal handoff)
        if (
            self._last_stream_id is not None
            and cur_sid != self._last_stream_id
            and self._last_event is not None
        ):
            switched = True
            events_to_wait.append(self._last_event)

        # 2. Target-bank stream switch (orders prior copy-out on this exact bank)
        bank_sid = self._bank_last_stream_id[bank_idx]
        bank_ev = self._bank_last_event[bank_idx]
        if bank_sid is not None and cur_sid != bank_sid and bank_ev is not None:
            switched = True
            if bank_ev not in events_to_wait:
                events_to_wait.append(bank_ev)

        if switched:
            self.stream_switches += 1
            for ev in events_to_wait:
                self._wait_event_on_stream(stream, ev)
                self.bridge_waits += 1

        return switched

    def after_launch(self, stream: Any, bank_idx: int) -> Any:
        """Record completion event on ``stream`` for ``bank_idx`` and pool state."""
        if not (0 <= bank_idx < self.num_banks):
            raise IndexError(f"bank_idx {bank_idx} out of range for {self.num_banks} banks")
        cur_sid = _stream_identity(stream)
        ev = self._event_factory()
        self._record_event_on_stream(stream, ev)
        self._last_stream_id = cur_sid
        self._last_event = ev
        self._bank_last_stream_id[bank_idx] = cur_sid
        self._bank_last_event[bank_idx] = ev
        self.launches += 1
        return ev

    def reset(self) -> None:
        """Reset recorded stream/event tracking (e.g., after an all-rank host sync)."""
        self._last_stream_id = None
        self._last_event = None
        self._bank_last_stream_id = [None] * self.num_banks
        self._bank_last_event = [None] * self.num_banks

    def stats(self) -> dict[str, Any]:
        return {
            "num_banks": self.num_banks,
            "bank_seq": self._bank_seq,
            "launches": self.launches,
            "stream_switches": self.stream_switches,
            "bridge_waits": self.bridge_waits,
            "last_stream_id": self._last_stream_id,
        }


# ---------------------------------------------------------------------------
# 4. Host C shim ctypes binding (`libkcert_ibgda_host_<sm>.so`)
# ---------------------------------------------------------------------------


class _IbgdaHostLib:
    """Typed ctypes wrapper around ``libkcert_ibgda_host_<sm>.so``."""

    def __init__(self, so_path: Path | str) -> None:
        self.so_path = Path(so_path).expanduser().resolve()
        lib = ctypes.CDLL(str(self.so_path))
        self._lib = lib

        lib.kcert_ibgda_uniqueid_size.argtypes = []
        lib.kcert_ibgda_uniqueid_size.restype = ctypes.c_int

        lib.kcert_ibgda_get_uniqueid.argtypes = [ctypes.c_void_p]
        lib.kcert_ibgda_get_uniqueid.restype = ctypes.c_int

        lib.kcert_ibgda_init_uniqueid.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
        lib.kcert_ibgda_init_uniqueid.restype = ctypes.c_int

        lib.kcert_ibgda_malloc.argtypes = [ctypes.c_size_t]
        lib.kcert_ibgda_malloc.restype = ctypes.c_void_p

        lib.kcert_ibgda_free.argtypes = [ctypes.c_void_p]
        lib.kcert_ibgda_free.restype = None

        lib.kcert_ibgda_module_init.argtypes = [ctypes.c_void_p]
        lib.kcert_ibgda_module_init.restype = ctypes.c_int

        lib.kcert_ibgda_module_finalize.argtypes = [ctypes.c_void_p]
        lib.kcert_ibgda_module_finalize.restype = ctypes.c_int

        lib.kcert_ibgda_barrier_all_on_stream.argtypes = [ctypes.c_void_p]
        lib.kcert_ibgda_barrier_all_on_stream.restype = None

        if hasattr(lib, "kcert_ibgda_barrier_all"):
            lib.kcert_ibgda_barrier_all.argtypes = []
            lib.kcert_ibgda_barrier_all.restype = None

        lib.kcert_ibgda_my_pe.argtypes = []
        lib.kcert_ibgda_my_pe.restype = ctypes.c_int

        lib.kcert_ibgda_n_pes.argtypes = []
        lib.kcert_ibgda_n_pes.restype = ctypes.c_int

        lib.kcert_ibgda_finalize.argtypes = []
        lib.kcert_ibgda_finalize.restype = None

    def uniqueid_size(self) -> int:
        sz = int(self._lib.kcert_ibgda_uniqueid_size())
        if sz <= 0:
            raise RuntimeError(f"multigpu_ibgda: invalid nvshmemx_uniqueid_t size {sz}")
        return sz

    def get_uniqueid(self) -> bytes:
        sz = self.uniqueid_size()
        buf = ctypes.create_string_buffer(sz)
        rc = int(self._lib.kcert_ibgda_get_uniqueid(ctypes.byref(buf)))
        if rc != 0:
            raise RuntimeError(f"multigpu_ibgda: kcert_ibgda_get_uniqueid failed (rc={rc})")
        return bytes(buf.raw)

    def init_uniqueid(self, uid_bytes: bytes, rank: int, world_size: int) -> None:
        sz = self.uniqueid_size()
        if len(uid_bytes) != sz:
            raise ValueError(
                f"multigpu_ibgda: uniqueid size mismatch: expected {sz} bytes, got {len(uid_bytes)}"
            )
        buf = ctypes.create_string_buffer(uid_bytes, sz)
        rc = int(self._lib.kcert_ibgda_init_uniqueid(ctypes.byref(buf), int(rank), int(world_size)))
        if rc != 0:
            raise RuntimeError(
                f"multigpu_ibgda: kcert_ibgda_init_uniqueid(rank={rank}, world_size={world_size}) "
                f"failed (rc={rc})"
            )

    def malloc(self, nbytes: int) -> int:
        ptr = self._lib.kcert_ibgda_malloc(ctypes.c_size_t(int(nbytes)))
        if not ptr:
            raise RuntimeError(
                f"multigpu_ibgda: kcert_ibgda_malloc({nbytes}) returned NULL "
                "(check NVSHMEM_SYMMETRIC_SIZE)"
            )
        return int(ptr)

    def free(self, ptr: int) -> None:
        if ptr:
            self._lib.kcert_ibgda_free(ctypes.c_void_p(int(ptr)))

    def module_init(self, mod: ctypes.c_void_p) -> None:
        rc = int(self._lib.kcert_ibgda_module_init(mod))
        if rc != 0:
            raise RuntimeError(f"multigpu_ibgda: kcert_ibgda_module_init failed (rc={rc})")

    def module_finalize(self, mod: ctypes.c_void_p) -> None:
        rc = int(self._lib.kcert_ibgda_module_finalize(mod))
        if rc != 0:
            raise RuntimeError(f"multigpu_ibgda: kcert_ibgda_module_finalize failed (rc={rc})")

    def barrier_all_on_stream(self, stream_ptr: ctypes.c_void_p) -> None:
        self._lib.kcert_ibgda_barrier_all_on_stream(stream_ptr)

    def barrier_all(self) -> None:
        if hasattr(self._lib, "kcert_ibgda_barrier_all"):
            self._lib.kcert_ibgda_barrier_all()
        else:
            self._lib.kcert_ibgda_barrier_all_on_stream(ctypes.c_void_p(0))

    def my_pe(self) -> int:
        return int(self._lib.kcert_ibgda_my_pe())

    def n_pes(self) -> int:
        return int(self._lib.kcert_ibgda_n_pes())

    def finalize(self) -> None:
        self._lib.kcert_ibgda_finalize()


# ---------------------------------------------------------------------------
# 5. IbgdaSymmetricAllocation, IbgdaBankPair, IbgdaLoadedKernel
# ---------------------------------------------------------------------------


def _require_torch() -> Any:
    if torch is None:
        raise RuntimeError("multigpu_ibgda requires PyTorch with CUDA support")
    if not torch.cuda.is_available():
        raise RuntimeError("multigpu_ibgda requires CUDA-capable GPUs")
    return torch


def _require_dist() -> Any:
    if dist is None:
        raise RuntimeError("multigpu_ibgda requires torch.distributed")
    if not dist.is_initialized():
        raise RuntimeError(
            "multigpu_ibgda requires torch.distributed.init_process_group() for multi-rank bootstrap"
        )
    return dist


class IbgdaSymmetricAllocation:
    """Symmetric NVSHMEM heap allocation with zero-copy PyTorch tensor view.

    Allocated collectively across all PEs via ``kcert_ibgda_malloc`` (which calls
    ``nvshmem_malloc``). Mirrors ``IpcSymmetricAllocation``'s ``local_ptr`` and
    ``local_tensor(dtype, shape)`` API so ``kcert/distributed.py`` can dispatch
    identically over NVLink IPC or InfiniBand IBGDA.
    """

    def __init__(
        self,
        host_lib: Any,
        cuda: Any,
        *,
        nbytes: int,
        rank: int,
        world_size: int,
        device_id: int,
        group: Any = None,
        zero: bool = False,
        stream: Any = None,
        min_alignment: int = SIGNAL_ALIGNMENT,
    ) -> None:
        if nbytes <= 0:
            raise MultiGpuPlanRejected(f"multigpu_ibgda: nbytes must be > 0, got {nbytes}")
        if world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu_ibgda: world_size must be >= 1, got {world_size}")
        if not (0 <= rank < world_size):
            raise MultiGpuPlanRejected(
                f"multigpu_ibgda: rank {rank} out of range for world_size={world_size}"
            )
        if min_alignment <= 0 or (min_alignment & (min_alignment - 1)) != 0:
            raise MultiGpuPlanRejected(
                f"multigpu_ibgda: min_alignment must be a power of 2, got {min_alignment}"
            )

        self._host_lib = host_lib
        self._cuda = cuda
        self.nbytes = int(nbytes)
        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(device_id)
        self._group = group
        self.min_alignment = int(min_alignment)
        self._closed = False
        self._live_views: list[weakref.ref[Any]] = []

        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)

        ptr = int(self._host_lib.malloc(self.nbytes))
        if ptr == 0:
            raise RuntimeError("multigpu_ibgda: kcert_ibgda_malloc returned null pointer")
        self._local_ptr = ptr

        if self._local_ptr % self.min_alignment != 0:
            self.close(barrier=False)
            raise MultiGpuPlanRejected(
                f"multigpu_ibgda: symmetric allocation 0x{self._local_ptr:x} is not "
                f"{self.min_alignment}-byte aligned"
            )

        if zero:
            try:
                self.zero_local(stream=stream, synchronize=True)
            except Exception:
                self.close(barrier=False)
                raise

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def local_ptr(self) -> int:
        if self._closed:
            raise RuntimeError("multigpu_ibgda: allocation has been closed")
        return self._local_ptr

    def zero_local(self, stream: Any = None, *, synchronize: bool = True) -> None:
        """Zero this PE's local symmetric allocation."""
        if self._closed:
            raise RuntimeError("multigpu_ibgda: cannot zero a closed allocation")
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        stream_ptr = _resolve_stream_ptr(stream, self.device_id)
        _zero_device_memory(
            self._cuda, self._local_ptr, self.nbytes, stream_ptr, synchronize=synchronize
        )

    def local_tensor(self, dtype: Any, shape: int | Sequence[int]) -> Any:
        """Return a non-owning zero-copy PyTorch CUDA tensor view over ``self.local_ptr``."""
        if self._closed:
            raise RuntimeError("multigpu_ibgda: cannot create tensor view on a closed allocation")
        th = _require_torch()
        if isinstance(shape, int):
            shape_tuple = (int(shape),)
        else:
            shape_tuple = tuple(int(dim) for dim in shape)
        if any(dim < 0 for dim in shape_tuple):
            raise ValueError(f"multigpu_ibgda: tensor shape must be non-negative, got {shape_tuple}")

        typestr, is_bf16 = _dtype_to_cai_typestr(dtype)
        numel = math.prod(shape_tuple) if shape_tuple else 1
        elem_size = th.empty((), dtype=dtype).element_size()
        req_bytes = numel * elem_size
        if req_bytes > self.nbytes:
            raise ValueError(
                f"multigpu_ibgda: view {shape_tuple} of {dtype} requires {req_bytes} bytes, "
                f"exceeding allocation size {self.nbytes}"
            )

        th.cuda.set_device(self.device_id)
        wrapper = _CudaArrayInterfaceView(
            self._local_ptr, shape_tuple, typestr, owner=self, read_only=False
        )
        tensor = th.as_tensor(wrapper, device=f"cuda:{self.device_id}")
        if is_bf16:
            tensor = tensor.view(th.bfloat16)
        if int(tensor.data_ptr()) != self._local_ptr:
            raise RuntimeError(
                f"multigpu_ibgda: zero-copy invariant violated: tensor.data_ptr()=0x{tensor.data_ptr():x} "
                f"!= local_ptr=0x{self._local_ptr:x}"
            )
        try:
            self._live_views = [r for r in self._live_views if r() is not None]
            self._live_views.append(weakref.ref(tensor))
        except TypeError:
            pass
        return tensor

    def close(self, *, barrier: bool = True) -> None:
        """Synchronize local GPU, optionally barrier across PEs, and ``nvshmem_free`` (idempotent)."""
        if self._closed:
            return
        self._closed = True
        ptr = self._local_ptr
        self._local_ptr = 0

        sync_err: Exception | None = None
        try:
            if self._cuda is not None:
                _sync_local_gpu(self._cuda, self.device_id)
        except Exception as exc:
            sync_err = exc

        if barrier and self.world_size > 1:
            if dist is not None and dist.is_initialized():
                dist.barrier(group=self._group)
            else:
                self._host_lib.barrier_all()

        free_err: Exception | None = None
        if ptr:
            try:
                self._host_lib.free(ptr)
            except Exception as exc:
                free_err = exc

        if sync_err is not None:
            raise sync_err
        if free_err is not None:
            raise free_err

    def __enter__(self) -> IbgdaSymmetricAllocation:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> bool:
        self.close(barrier=(exc_type is None))
        return False


@dataclass
class IbgdaBankPair:
    """Two-bank ping-pong NVSHMEM symmetric staging pool with ``HostStreamBankReuseGuard``."""

    bucket_bytes: int
    stg_allocs: tuple[Any, Any]
    out_allocs: tuple[Any, Any] | None = None
    guard: HostStreamBankReuseGuard = field(default_factory=HostStreamBankReuseGuard)

    @property
    def bank_seq(self) -> int:
        return self.guard.bank_seq

    def next_bank_index(self) -> int:
        return self.guard.next_bank_index()

    def acquire_bank(self, stream: Any) -> tuple[int, Any, Any | None, bool]:
        """Advance ping-pong bank index and apply ``HostStreamBankReuse`` stream-switch bridge."""
        bidx = self.guard.next_bank_index()
        bridged = self.guard.before_launch(stream, bidx)
        stg = self.stg_allocs[bidx]
        out = self.out_allocs[bidx] if self.out_allocs is not None else None
        return bidx, stg, out, bridged

    def record_bank(self, stream: Any, bank_idx: int) -> Any:
        """Record completion event for ``bank_idx`` on ``stream`` after kernel enqueue."""
        return self.guard.after_launch(stream, bank_idx)

    def close(self, *, barrier: bool = True) -> None:
        allocs: list[Any] = list(self.stg_allocs)
        if self.out_allocs is not None:
            allocs.extend(self.out_allocs)
        for alloc in allocs:
            alloc.close(barrier=barrier)
        self.guard.reset()


class IbgdaLoadedKernel:
    """Per-rank ``(CUmodule, CUfunction)`` initialized with ``nvshmemx_cumodule_init``."""

    def __init__(
        self,
        cuda: Any,
        host_lib: Any,
        device_id: int,
        entry_point: str,
        cubin_sha256: str,
        module: ctypes.c_void_p,
        function: ctypes.c_void_p,
        *,
        cubin_path: Path | None = None,
        configured_dynamic_smem: int = 0,
    ) -> None:
        self._cuda = cuda
        self._host_lib = host_lib
        self.device_id = int(device_id)
        self.cubin_path = cubin_path
        self.entry_point = entry_point
        self.cubin_sha256 = cubin_sha256
        self.module = module
        self.function = function
        self._configured_dynamic_smem = int(configured_dynamic_smem)
        self.unloaded = False

    def get_function(self) -> ctypes.c_void_p:
        if self.unloaded:
            raise RuntimeError(f"IBGDA kernel {self.entry_point!r} has already been unloaded")
        return self.function

    def ensure_dynamic_smem(self, requested_bytes: int) -> None:
        if requested_bytes <= self._configured_dynamic_smem:
            return
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        fn = self.get_function()
        maximum = ctypes.c_int()
        static = ctypes.c_int()
        _check_cuda(
            self._cuda.cuDeviceGetAttribute(
                ctypes.byref(maximum),
                CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
                self.device_id,
            ),
            f"cuDeviceGetAttribute(MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, dev={self.device_id})",
        )
        _check_cuda(
            self._cuda.cuFuncGetAttribute(
                ctypes.byref(static),
                CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
                fn,
            ),
            f"cuFuncGetAttribute(SHARED_SIZE_BYTES, dev={self.device_id})",
        )
        if requested_bytes > maximum.value - static.value:
            raise MultiGpuPlanRejected(
                f"multigpu_ibgda: device {self.device_id} dynamic_smem_bytes={requested_bytes} "
                f"exceeds opt-in limit {maximum.value - static.value}"
            )
        _check_cuda(
            self._cuda.cuFuncSetAttribute(
                fn,
                CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                int(requested_bytes),
            ),
            f"cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES, dev={self.device_id})",
        )
        self._configured_dynamic_smem = int(requested_bytes)

    def unload(self) -> None:
        """Finalize NVSHMEM device state via ``nvshmemx_cumodule_finalize`` and unload ``CUmodule``."""
        if self.unloaded:
            return
        self.unloaded = True
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        mod = self.module
        self.module = ctypes.c_void_p(0)
        if mod and mod.value:
            fin_err: Exception | None = None
            try:
                self._host_lib.module_finalize(mod)
            except Exception as exc:
                fin_err = exc
            _check_cuda(
                self._cuda.cuModuleUnload(mod),
                f"cuModuleUnload(dev={self.device_id}, entry={self.entry_point})",
            )
            if fin_err is not None:
                raise fin_err


# ---------------------------------------------------------------------------
# 6. MultiGpuIbgdaProcessContext (zero-MPI torchrun NVSHMEM runtime)
# ---------------------------------------------------------------------------


def _detect_sm_arch(device_id: int) -> str:
    if torch is not None and torch.cuda.is_available():
        major, minor = torch.cuda.get_device_capability(device_id)
        if major == 9 and minor == 0:
            return "sm_90a"
        return f"sm_{major}{minor}"
    return "sm_90a"


class MultiGpuIbgdaProcessContext:
    """Single-rank multi-process NVSHMEM IBGDA runtime context (zero MPI required).

    Bootstraps NVSHMEM under ``torchrun`` by calling ``kcert_ibgda_get_uniqueid``
    on rank 0, broadcasting the uniqueid bytes via
    ``torch.distributed.broadcast_object_list``, and initializing every PE via
    ``kcert_ibgda_init_uniqueid``.
    """

    def __init__(
        self,
        rank: int,
        world_size: int,
        device_id: int | None = None,
        group: Any = None,
        *,
        sm: str | None = None,
        cache_dir: Path | str | None = None,
        nvshmem_paths: dict[str, Path] | None = None,
        cuda: Any = None,
        host_lib: Any = None,
        bootstrap: bool = True,
        event_factory: Callable[[], Any] | None = None,
    ) -> None:
        if world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu_ibgda: world_size must be >= 1, got {world_size}")
        if not (0 <= rank < world_size):
            raise MultiGpuPlanRejected(
                f"multigpu_ibgda: rank {rank} out of range for world_size={world_size}"
            )

        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(rank) if device_id is None else int(device_id)
        self.group = group
        self.cache_dir = (
            Path(cache_dir).expanduser().resolve()
            if cache_dir is not None
            else _default_ibgda_cache_dir()
        )
        self._event_factory = event_factory
        self._uses_custom_cuda = cuda is not None

        if cuda is None:
            th = _require_torch()
            available = th.cuda.device_count()
            if self.device_id < 0 or self.device_id >= available:
                raise MultiGpuPlanRejected(
                    f"multigpu_ibgda: device_id {self.device_id} out of range for {available} visible GPUs"
                )
            self.cuda = load_ipc_cuda_driver()
            th.cuda.set_device(self.device_id)
            _ = th.empty(1, device=f"cuda:{self.device_id}")
            ctx = ctypes.c_void_p()
            _check_cuda(
                self.cuda.cuCtxGetCurrent(ctypes.byref(ctx)),
                f"cuCtxGetCurrent(dev={self.device_id})",
            )
            if not ctx.value:
                raise RuntimeError(
                    f"multigpu_ibgda: PyTorch primary context on GPU {self.device_id} is null"
                )
            self.primary_context = ctx
        else:
            self.cuda = cuda
            if hasattr(cuda, "cuCtxGetCurrent"):
                _bind_ipc_driver(cuda)
                ctx = ctypes.c_void_p()
                if cuda.cuCtxGetCurrent(ctypes.byref(ctx)) == CUDA_SUCCESS and ctx.value:
                    self.primary_context = ctx
                else:
                    self.primary_context = ctypes.c_void_p(1)
            else:
                self.primary_context = ctypes.c_void_p(1)

        self.sm = _validate_sm_arch(sm) if sm is not None else _detect_sm_arch(self.device_id)

        if host_lib is not None:
            self.host_lib = host_lib
            self.device_obj_path: Path | None = None
            self.host_so_path: Path | None = None
        else:
            dev_obj, host_so = build_ibgda_device_artifacts(
                self.sm,
                self.cache_dir,
                nvshmem_paths=nvshmem_paths,
            )
            self.device_obj_path = dev_obj
            self.host_so_path = host_so
            self.host_lib = _IbgdaHostLib(host_so)

        self._loaded_kernels: dict[tuple[str, str], IbgdaLoadedKernel] = {}
        self._allocations: list[IbgdaSymmetricAllocation] = []
        self._bank_pairs: dict[tuple[int, bool], IbgdaBankPair] = {}
        self._closed = False

        if bootstrap:
            self._bootstrap_nvshmem()

    def _bootstrap_nvshmem(self) -> None:
        """Exchange NVSHMEM uniqueid via ``torch.distributed.broadcast_object_list`` and init."""
        global _NVSHMEM_INITIALIZED
        with _NVSHMEM_INIT_LOCK:
            if _NVSHMEM_INITIALIZED:
                pe = self.host_lib.my_pe()
                npes = self.host_lib.n_pes()
                if pe != self.rank or npes != self.world_size:
                    raise RuntimeError(
                        f"multigpu_ibgda: NVSHMEM already initialized with (pe={pe}, npes={npes}), "
                        f"incompatible with (rank={self.rank}, world_size={self.world_size})"
                    )
                return

            uid_box: list[bytes | None] = [
                self.host_lib.get_uniqueid() if self.rank == 0 else None
            ]
            if self.world_size > 1:
                d = _require_dist()
                src_rank = 0
                if self.group is not None and hasattr(d, "get_global_rank"):
                    src_rank = int(d.get_global_rank(self.group, 0))
                d.broadcast_object_list(uid_box, src=src_rank, group=self.group)

            uid_bytes = uid_box[0]
            if not isinstance(uid_bytes, (bytes, bytearray)) or not uid_bytes:
                raise RuntimeError(
                    "multigpu_ibgda: failed to broadcast NVSHMEM uniqueid across ranks"
                )
            self.host_lib.init_uniqueid(bytes(uid_bytes), self.rank, self.world_size)
            pe = self.host_lib.my_pe()
            npes = self.host_lib.n_pes()
            if pe != self.rank or npes != self.world_size:
                raise RuntimeError(
                    f"multigpu_ibgda: NVSHMEM init mismatch: my_pe={pe} (expected {self.rank}), "
                    f"n_pes={npes} (expected {self.world_size})"
                )
            _NVSHMEM_INITIALIZED = True

    def __enter__(self) -> MultiGpuIbgdaProcessContext:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False

    def barrier(self, stream: Any = None) -> None:
        """Execute an NVSHMEM collective barrier (on ``stream`` if provided, else host barrier)."""
        if stream is not None:
            stream_ptr = _resolve_stream_ptr(stream, self.device_id)
            self.host_lib.barrier_all_on_stream(stream_ptr)
        elif self.world_size > 1:
            self.host_lib.barrier_all()

    def synchronize(
        self,
        stream: Any = None,
        *,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-ibgda-sync",
    ) -> None:
        """Synchronize this rank's CUDA stream under ``LaunchWatchdog`` protection."""
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        stream_ptr = _resolve_stream_ptr(stream, self.device_id)
        with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
            _check_cuda(
                self.cuda.cuStreamSynchronize(stream_ptr),
                f"cuStreamSynchronize(rank={self.rank}, dev={self.device_id})",
            )

    def allocate_symmetric(
        self,
        nbytes: int,
        *,
        zero: bool = False,
        min_alignment: int = SIGNAL_ALIGNMENT,
        barrier: bool = True,
        stream: Any = None,
    ) -> IbgdaSymmetricAllocation:
        """Collectively allocate a symmetric NVSHMEM buffer across all PEs."""
        if self._closed:
            raise RuntimeError("multigpu_ibgda: context has been closed")
        alloc = IbgdaSymmetricAllocation(
            self.host_lib,
            self.cuda,
            nbytes=nbytes,
            rank=self.rank,
            world_size=self.world_size,
            device_id=self.device_id,
            group=self.group,
            zero=zero,
            stream=stream,
            min_alignment=min_alignment,
        )
        if barrier and self.world_size > 1:
            self.barrier()
        self._allocations.append(alloc)
        return alloc

    def allocate_bank_pair(
        self,
        bucket_bytes: int,
        *,
        include_out: bool = True,
        zero: bool = False,
    ) -> IbgdaBankPair:
        """Allocate or reuse a 2-bank ping-pong NVSHMEM staging pool with stream-switch guard."""
        key = (int(bucket_bytes), bool(include_out))
        existing = self._bank_pairs.get(key)
        if existing is not None:
            return existing
        stg0 = self.allocate_symmetric(bucket_bytes, zero=zero, barrier=False)
        stg1 = self.allocate_symmetric(bucket_bytes, zero=zero, barrier=(not include_out))
        out_pair: tuple[IbgdaSymmetricAllocation, IbgdaSymmetricAllocation] | None = None
        if include_out:
            out0 = self.allocate_symmetric(bucket_bytes, zero=zero, barrier=False)
            out1 = self.allocate_symmetric(bucket_bytes, zero=zero, barrier=True)
            out_pair = (out0, out1)
        pair = IbgdaBankPair(
            bucket_bytes=int(bucket_bytes),
            stg_allocs=(stg0, stg1),
            out_allocs=out_pair,
            guard=HostStreamBankReuseGuard(event_factory=self._event_factory),
        )
        self._bank_pairs[key] = pair
        return pair

    def load_cubin(
        self,
        cubin: bytes | bytearray | Path | str,
        func_name: str,
        *,
        expected_sha256: str | None = None,
        dynamic_smem_bytes: int = 0,
    ) -> IbgdaLoadedKernel:
        """Load a device-linked IBGDA cubin via ``cuModuleLoadData`` and call ``kcert_ibgda_module_init``."""
        if self._closed:
            raise RuntimeError("multigpu_ibgda: cannot load cubin on closed context")

        cubin_path: Path | None = None
        if isinstance(cubin, (bytes, bytearray)):
            cubin_bytes = bytes(cubin)
        else:
            cubin_path = Path(cubin).expanduser().resolve()
            cubin_bytes = cubin_path.read_bytes()

        digest = hashlib.sha256(cubin_bytes).hexdigest()
        if expected_sha256 is not None and digest != expected_sha256:
            raise ValueError(
                f"multigpu_ibgda: cubin SHA256 mismatch: expected {expected_sha256}, got {digest}"
            )

        cache_key = (digest, func_name)
        cached = self._loaded_kernels.get(cache_key)
        if cached is not None and not cached.unloaded:
            if dynamic_smem_bytes > 0:
                cached.ensure_dynamic_smem(dynamic_smem_bytes)
            return cached

        raw_buf = ctypes.create_string_buffer(cubin_bytes, len(cubin_bytes))
        raw_ptr = ctypes.cast(raw_buf, ctypes.c_void_p)
        entry_bytes = func_name.encode("utf-8")

        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)

        mod = ctypes.c_void_p()
        _check_cuda(
            self.cuda.cuModuleLoadData(ctypes.byref(mod), raw_ptr),
            f"cuModuleLoadData(dev={self.device_id}, entry={func_name})",
        )
        fn = ctypes.c_void_p()
        module_inited = False
        try:
            # Critical: initialize NVSHMEM device state inside dynamically loaded CUmodule!
            self.host_lib.module_init(mod)
            module_inited = True
            _check_cuda(
                self.cuda.cuModuleGetFunction(ctypes.byref(fn), mod, entry_bytes),
                f"cuModuleGetFunction(dev={self.device_id}, entry={func_name})",
            )
        except Exception:
            if module_inited:
                try:
                    self.host_lib.module_finalize(mod)
                except Exception:
                    pass
            if mod.value:
                self.cuda.cuModuleUnload(mod)
            raise

        loaded = IbgdaLoadedKernel(
            cuda=self.cuda,
            host_lib=self.host_lib,
            device_id=self.device_id,
            entry_point=func_name,
            cubin_sha256=digest,
            module=mod,
            function=fn,
            cubin_path=cubin_path,
        )
        if dynamic_smem_bytes > 0:
            loaded.ensure_dynamic_smem(dynamic_smem_bytes)
        self._loaded_kernels[cache_key] = loaded
        return loaded

    def launch_ibgda(
        self,
        loaded: IbgdaLoadedKernel,
        binding: dict[str, Any] | None = None,
        kernel_args: Sequence[tuple[str, Any]] | None = None,
        *,
        sym_stg: int | None = None,
        sym_sig: int | None = None,
        local_src: int | None = None,
        local_dst: int | None = None,
        count: int | None = None,
        rank: int | None = None,
        world_size: int | None = None,
        epoch: int | None = None,
        grid_dim: Sequence[int] | None = None,
        block_dim: Sequence[int] | None = None,
        dynamic_smem_bytes: int = 0,
        stream: Any = None,
        bank_guard: HostStreamBankReuseGuard | None = None,
        bank_idx: int | None = None,
        use_fastlaunch: bool = True,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-ibgda-launch",
    ) -> None:
        """Enqueue an IBGDA kernel launch on ``stream`` with optional ``HostStreamBankReuse`` bridge.

        Supports both generic ``(loaded, binding, kernel_args)`` launches and the exact
        8-arg ``CollectiveIrPrinter.v`` ABI via keyword args:
        ``(sym_stg, sym_sig, local_src, local_dst, count, rank, world_size, epoch)``.
        """
        if self._closed:
            raise RuntimeError("multigpu_ibgda: cannot launch on closed context")
        if loaded.unloaded:
            raise RuntimeError("multigpu_ibgda: cannot launch unloaded IbgdaLoadedKernel")

        packed_8arg: tuple[Any, ...] | None = None
        if kernel_args is None:
            missing = [
                name
                for name, val in (
                    ("sym_stg", sym_stg),
                    ("sym_sig", sym_sig),
                    ("local_src", local_src),
                    ("local_dst", local_dst),
                    ("count", count),
                    ("epoch", epoch),
                )
                if val is None
            ]
            if missing:
                raise ValueError(
                    f"multigpu_ibgda: launch_ibgda requires kernel_args or 8-arg ABI fields (missing {missing})"
                )
            rk_val = self.rank if rank is None else int(rank)
            ws_val = self.world_size if world_size is None else int(world_size)
            packed_8arg = pack_ibgda_collective_args(
                int(sym_stg),  # type: ignore[arg-type]
                int(sym_sig),  # type: ignore[arg-type]
                int(local_src),  # type: ignore[arg-type]
                int(local_dst),  # type: ignore[arg-type]
                int(count),  # type: ignore[arg-type]
                rk_val,
                ws_val,
                int(epoch),  # type: ignore[arg-type]
            )
            kernel_args = [
                ("pointer", int(sym_stg)),  # type: ignore[arg-type]
                ("pointer", int(sym_sig)),  # type: ignore[arg-type]
                ("pointer", int(local_src)),  # type: ignore[arg-type]
                ("pointer", int(local_dst)),  # type: ignore[arg-type]
                ("i64", int(count)),  # type: ignore[arg-type]
                ("i32", rk_val),
                ("i32", ws_val),
                ("i64", int(epoch)),  # type: ignore[arg-type]
            ]

        if binding is None:
            g_tuple = tuple(int(v) for v in (grid_dim if grid_dim is not None else (4, 1, 1)))
            b_tuple = tuple(int(v) for v in (block_dim if block_dim is not None else (128, 1, 1)))
            binding = {
                "grid_dim": list(g_tuple),
                "block_dim": list(b_tuple),
                "dynamic_smem_bytes": int(dynamic_smem_bytes),
                "cooperative": False,
                "argument_abi": list(IBGDA_COLLECTIVE_ABI),
            }
        else:
            g_tuple = tuple(int(v) for v in (grid_dim if grid_dim is not None else binding["grid_dim"]))
            b_tuple = tuple(int(v) for v in (block_dim if block_dim is not None else binding["block_dim"]))

        if len(g_tuple) != 3 or len(b_tuple) != 3:
            raise ValueError("multigpu_ibgda: binding grid_dim and block_dim must have 3 elements")
        dynamic_smem = int(binding.get("dynamic_smem_bytes", dynamic_smem_bytes))
        uses_coop = bool(binding.get("cooperative", False))

        if dynamic_smem > 0:
            loaded.ensure_dynamic_smem(dynamic_smem)

        declared_abi = binding.get("argument_abi")
        if isinstance(declared_abi, list) and len(kernel_args) != len(declared_abi):
            raise ValueError(
                f"multigpu_ibgda: kernel expects {len(declared_abi)} args, got {len(kernel_args)}"
            )

        # Enforce HostStreamBankReuse stream-switch bridge BEFORE touching symmetric bank.
        if bank_guard is not None:
            if bank_idx is None:
                bank_idx = bank_guard.next_bank_index()
            bank_guard.before_launch(stream, bank_idx)

        stream_ptr = _resolve_stream_ptr(stream, self.device_id)
        gx, gy, gz = g_tuple
        bx, by, bz = b_tuple

        def _enqueue() -> None:
            if (
                use_fastlaunch
                and not self._uses_custom_cuda
                and _fastlaunch is not None
                and _fastlaunch.is_available()
                and gy == 1
                and gz == 1
                and by == 1
                and bz == 1
                and not uses_coop
                and hasattr(_fastlaunch, "launch_generic")
                and isinstance(loaded.get_function(), ctypes.c_void_p)
                and loaded.get_function().value
                and all(t in ("pointer", "u64", "i64", "i32", "u32", "f32", "f64") for t, _ in kernel_args)
            ):
                rc = _fastlaunch.launch_generic(
                    int(loaded.get_function().value),
                    gx,
                    bx,
                    dynamic_smem,
                    int(stream_ptr.value or 0),
                    0,
                    0,
                    kernel_args,
                )
                _check_cuda(
                    int(rc),
                    f"fastlaunch.launch_generic(rank={self.rank}, dev={self.device_id})",
                )
                return

            c_vals = (
                list(packed_8arg)
                if packed_8arg is not None
                else [_pack_kernel_arg(abi_type, val) for abi_type, val in kernel_args]
            )
            arr = (ctypes.c_void_p * len(c_vals))(*(ctypes.addressof(v) for v in c_vals))
            if hasattr(self.cuda, "cuCtxSetCurrent"):
                _check_cuda(
                    self.cuda.cuCtxSetCurrent(self.primary_context),
                    f"cuCtxSetCurrent(dev={self.device_id})",
                )
            if uses_coop:
                _check_cuda(
                    self.cuda.cuLaunchCooperativeKernel(
                        loaded.get_function(),
                        gx,
                        gy,
                        gz,
                        bx,
                        by,
                        bz,
                        dynamic_smem,
                        stream_ptr,
                        arr,
                    ),
                    f"cuLaunchCooperativeKernel(rank={self.rank}, dev={self.device_id})",
                )
            else:
                _check_cuda(
                    self.cuda.cuLaunchKernel(
                        loaded.get_function(),
                        gx,
                        gy,
                        gz,
                        bx,
                        by,
                        bz,
                        dynamic_smem,
                        stream_ptr,
                        arr,
                        None,
                    ),
                    f"cuLaunchKernel(rank={self.rank}, dev={self.device_id})",
                )

        has_saved_ctx, saved_ctx = _save_current_context(self.cuda)
        try:
            if synchronize:
                with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                    _enqueue()
                    _check_cuda(
                        self.cuda.cuStreamSynchronize(stream_ptr),
                        f"cuStreamSynchronize(rank={self.rank}, dev={self.device_id})",
                    )
            else:
                _enqueue()
        finally:
            _restore_current_context(self.cuda, has_saved_ctx, saved_ctx)

        if bank_guard is not None and bank_idx is not None:
            bank_guard.after_launch(stream, bank_idx)

    def close(self, *, barrier: bool = True, finalize_nvshmem: bool = False) -> None:
        """Free tracked symmetric allocations, finalize/unload CUmodules, optionally finalize NVSHMEM."""
        global _NVSHMEM_INITIALIZED
        if self._closed:
            return
        self._closed = True

        errors: list[Exception] = []

        # 1. Free all tracked allocations cleanly (bank pairs reference the same allocations).
        self._bank_pairs.clear()
        for alloc in reversed(self._allocations):
            if not alloc.closed:
                try:
                    alloc.close(barrier=barrier)
                except Exception as exc:
                    errors.append(exc)
        self._allocations.clear()

        # 2. Finalize NVSHMEM module state and unload every loaded CUmodule.
        for kernel in list(self._loaded_kernels.values()):
            if not kernel.unloaded:
                try:
                    kernel.unload()
                except Exception as exc:
                    errors.append(exc)
        self._loaded_kernels.clear()

        # 3. Optionally finalize process-global NVSHMEM state.
        if finalize_nvshmem:
            with _NVSHMEM_INIT_LOCK:
                if _NVSHMEM_INITIALIZED:
                    try:
                        self.host_lib.finalize()
                    except Exception as exc:
                        errors.append(exc)
                    finally:
                        _NVSHMEM_INITIALIZED = False

        if errors:
            raise errors[0]


__all__ = [
    "HostStreamBankReuseGuard",
    "IBGDA_COLLECTIVE_ABI",
    "IbgdaBankPair",
    "IbgdaLoadedKernel",
    "IbgdaSymmetricAllocation",
    "KCERT_IBGDA_DEVICE_CU",
    "MultiGpuIbgdaProcessContext",
    "build_ibgda_device_artifacts",
    "compile_ibgda_kernel_to_ptx",
    "find_nvshmem_paths",
    "is_ibgda_available",
    "link_ptx_with_ibgda_nvshmem",
    "load_or_compile_ibgda_cubin",
    "pack_ibgda_collective_args",
]
