"""Zero-TCB, zero-PyTorch-ABI C fast-launch helper for KCert multi-GPU kernels.

Compiles ``kcert_mgpu_fastlaunch.c`` on demand into a user-scoped, content-hashed
shared library using atomic ``fcntl.flock`` + ``os.replace`` publication (safe
under concurrent multi-rank ``torchrun`` startup), binds exact ``ctypes``
signatures once at load time, and exposes low-overhead Python wrappers that
collapse per-collective H2D metadata upload, grid-barrier counter reset,
cooperative/standard kernel launch, and D2D copy-out into a single C call.

Gracefully reports ``is_available() == False`` (never crashing on import) when
no C compiler or ``libcuda.so.1`` driver is available.
"""
from __future__ import annotations

import ctypes
try:
    import fcntl
except ImportError:  # pragma: no cover - POSIX-only
    fcntl = None  # type: ignore[assignment]
import hashlib
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import tempfile
import threading
from typing import Any, Sequence
import uuid

_SOURCE_PATH = Path(__file__).resolve().parent / "kcert_mgpu_fastlaunch.c"
_LOAD_LOCK = threading.Lock()

_LOAD_ATTEMPTED = False
_LIB: ctypes.CDLL | None = None
_SO_PATH: Path | None = None
_LAST_ERROR: str | None = None

# Bound raw ctypes function pointers (populated once on load for minimal overhead).
_c_launch_5: Any = None
_c_launch_6: Any = None
_c_launch_7: Any = None
_c_launch_7_h2d_i32: Any = None
_c_launch_8_a2a: Any = None
_c_launch_8_p2p: Any = None
_c_launch_generic: Any = None

_U64_KINDS = frozenset({"pointer", "ptr", "u64", "i64", "uint64", "int64"})
_U32_KINDS = frozenset({"i32", "u32", "int32", "uint32"})


def _default_cache_dir() -> Path:
    env = os.environ.get("KCERT_FASTLAUNCH_CACHE_DIR")
    if env:
        return Path(env).expanduser().resolve()
    mgpu_env = os.environ.get("KCERT_MULTIGPU_CACHE_DIR")
    if mgpu_env:
        return (Path(mgpu_env).expanduser().resolve() / "fastlaunch").resolve()
    uid = os.getuid() if hasattr(os, "getuid") else 0
    return Path(tempfile.gettempdir()) / f"kcert_fastlaunch_cache_{uid}"


def _find_compiler() -> str | None:
    override = os.environ.get("KCERT_FASTLAUNCH_CC")
    if override:
        return shutil.which(override) or (override if Path(override).is_file() else None)
    return shutil.which("gcc") or shutil.which("cc")


def _compile_shared_lib(src_path: Path) -> Path:
    src_bytes = src_path.read_bytes()
    digest = hashlib.sha256(src_bytes).hexdigest()[:16]
    arch = platform.machine() or "unknown"
    cache_dir = _default_cache_dir()
    cache_dir.mkdir(parents=True, exist_ok=True)

    so_name = f"libkcert_mgpu_fastlaunch_{digest}_{arch}.so"
    so_path = cache_dir / so_name
    if so_path.is_file():
        return so_path

    compiler = _find_compiler()
    if not compiler:
        raise RuntimeError("No C compiler (gcc/cc) found in PATH")

    lock_path = cache_dir / f"{so_name}.lock"
    with open(lock_path, "a+b") as lock_file:
        if fcntl is not None:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            if so_path.is_file():
                return so_path
            tmp_so = cache_dir / f".{so_name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp.so"
            cmd = [
                compiler,
                "-O3",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-shared",
                "-fPIC",
                str(src_path),
                "-o",
                str(tmp_so),
                "-ldl",
            ]
            try:
                proc = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    stderr = (proc.stderr or proc.stdout or "").strip()
                    raise RuntimeError(
                        f"Failed to compile {src_path.name} with {compiler} "
                        f"(rc={proc.returncode}): {stderr}"
                    )
                os.replace(tmp_so, so_path)
            finally:
                if tmp_so.exists():
                    try:
                        tmp_so.unlink()
                    except OSError:
                        pass
            return so_path
        finally:
            if fcntl is not None:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)


def _configure_signatures(lib: ctypes.CDLL) -> None:
    c_vp = ctypes.c_void_p
    c_u32 = ctypes.c_uint32
    c_i32 = ctypes.c_int32
    c_u64 = ctypes.c_uint64
    c_int = ctypes.c_int

    lib.kcert_fl_init.argtypes = []
    lib.kcert_fl_init.restype = c_int

    lib.kcert_fl_is_ready.argtypes = []
    lib.kcert_fl_is_ready.restype = c_int

    lib.kcert_fl_launch_5.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_i32, c_i32,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_5.restype = c_int

    lib.kcert_fl_launch_6.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_u64, c_i32, c_i32,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_6.restype = c_int

    lib.kcert_fl_launch_7.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_u64, c_u64, c_i32, c_i32,
        c_u64, c_vp, c_u64,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_7.restype = c_int

    lib.kcert_fl_launch_7_h2d_i32.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_u64, c_u64, c_i32, c_i32,
        c_u64, c_i32,
        c_i32, c_i32, c_i32, c_i32, c_i32, c_i32, c_i32, c_i32,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_7_h2d_i32.restype = c_int

    lib.kcert_fl_launch_8_a2a.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_u64, c_u64, c_u64, c_i32, c_i32,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_8_a2a.restype = c_int

    lib.kcert_fl_launch_8_p2p.argtypes = [
        c_vp, c_u32, c_u32, c_u32, c_vp,
        c_int, c_u64,
        c_u64, c_u64, c_u64, c_i32, c_i32, c_i32, c_i32, c_i32,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_8_p2p.restype = c_int

    lib.kcert_fl_launch_generic.argtypes = [
        c_vp,
        c_u32, c_u32, c_u32,
        c_u32, c_u32, c_u32,
        c_u32, c_vp,
        c_int, c_u64,
        c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(c_u64),
        c_u64, c_vp, c_u64,
        c_u64, c_u64, c_u64,
    ]
    lib.kcert_fl_launch_generic.restype = c_int


def _ensure_loaded() -> ctypes.CDLL | None:
    global _LOAD_ATTEMPTED, _LIB, _SO_PATH, _LAST_ERROR
    global _c_launch_5, _c_launch_6, _c_launch_7, _c_launch_7_h2d_i32
    global _c_launch_8_a2a, _c_launch_8_p2p, _c_launch_generic

    if _LOAD_ATTEMPTED:
        return _LIB

    with _LOAD_LOCK:
        if _LOAD_ATTEMPTED:
            return _LIB
        _LOAD_ATTEMPTED = True

        disabled = os.environ.get("KCERT_DISABLE_FASTLAUNCH", "").strip().lower()
        if disabled in ("1", "true", "yes", "on"):
            _LAST_ERROR = "disabled via KCERT_DISABLE_FASTLAUNCH"
            return None

        if not _SOURCE_PATH.is_file():
            _LAST_ERROR = f"fastlaunch C source not found: {_SOURCE_PATH}"
            return None

        try:
            so_path = _compile_shared_lib(_SOURCE_PATH)
            lib = ctypes.CDLL(str(so_path))
            _configure_signatures(lib)
            rc = lib.kcert_fl_init()
            if rc != 0:
                _LAST_ERROR = f"kcert_fl_init failed (code={rc}; libcuda.so.1 unavailable?)"
                return None

            _SO_PATH = so_path
            _LIB = lib
            _LAST_ERROR = None
            _c_launch_5 = lib.kcert_fl_launch_5
            _c_launch_6 = lib.kcert_fl_launch_6
            _c_launch_7 = lib.kcert_fl_launch_7
            _c_launch_7_h2d_i32 = lib.kcert_fl_launch_7_h2d_i32
            _c_launch_8_a2a = lib.kcert_fl_launch_8_a2a
            _c_launch_8_p2p = lib.kcert_fl_launch_8_p2p
            _c_launch_generic = lib.kcert_fl_launch_generic
            return _LIB
        except Exception as exc:  # pragma: no cover - graceful fallback path
            _LAST_ERROR = f"{type(exc).__name__}: {exc}"
            _LIB = None
            return None


def _load_or_raise() -> ctypes.CDLL:
    lib = _ensure_loaded()
    if lib is None:
        raise RuntimeError(f"kcert fastlaunch is unavailable: {_LAST_ERROR or 'unknown error'}")
    return lib


def is_available() -> bool:
    """Return True if the C fast-launch helper compiled, loaded, and resolved libcuda."""
    return _ensure_loaded() is not None


def last_error() -> str | None:
    """Return the last load/init error message, or None if available."""
    return _LAST_ERROR


def compiled_so_path() -> Path | None:
    """Return the compiled shared library path if loaded, else None."""
    _ensure_loaded()
    return _SO_PATH


def reset_cache_for_tests() -> None:
    """Reset module load state so tests can exercise fallback/re-init paths."""
    global _LOAD_ATTEMPTED, _LIB, _SO_PATH, _LAST_ERROR
    global _c_launch_5, _c_launch_6, _c_launch_7, _c_launch_7_h2d_i32
    global _c_launch_8_a2a, _c_launch_8_p2p, _c_launch_generic
    with _LOAD_LOCK:
        _LOAD_ATTEMPTED = False
        _LIB = None
        _SO_PATH = None
        _LAST_ERROR = None
        _c_launch_5 = None
        _c_launch_6 = None
        _c_launch_7 = None
        _c_launch_7_h2d_i32 = None
        _c_launch_8_a2a = None
        _c_launch_8_p2p = None
        _c_launch_generic = None


def _resolve_host_ptr(h2d_src: Any) -> tuple[Any, Any]:
    """Convert a host buffer/pointer into a ctypes c_void_p-compatible value plus keepalive ref."""
    if h2d_src is None or isinstance(h2d_src, (int, ctypes.c_void_p)):
        return h2d_src, None
    if isinstance(h2d_src, ctypes.Array):
        return ctypes.addressof(h2d_src), h2d_src
    if isinstance(h2d_src, bytes):
        buf = ctypes.create_string_buffer(h2d_src, len(h2d_src))
        return ctypes.addressof(buf), buf
    if isinstance(h2d_src, (bytearray, memoryview)):
        raw = bytes(h2d_src)
        buf = ctypes.create_string_buffer(raw, len(raw))
        return ctypes.addressof(buf), buf
    return h2d_src, None


def launch_5(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch a 5-arg (3 ptrs + 2 i32s) kernel with optional counter reset and D2D copy."""
    c_fn = _c_launch_5
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_5
    return c_fn(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4,
        copy_dst, copy_src, copy_bytes,
    )


def launch_6(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    a5: int,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch a 6-arg (4 ptrs + 2 i32s) kernel with optional counter reset and D2D copy."""
    c_fn = _c_launch_6
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_6
    return c_fn(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5,
        copy_dst, copy_src, copy_bytes,
    )


def launch_7(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    a5: int,
    a6: int,
    h2d_dst: int = 0,
    h2d_src: Any = None,
    h2d_bytes: int = 0,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch a 7-arg (5 ptrs + 2 i32s) kernel with optional H2D, counter reset, and D2D copy."""
    c_fn = _c_launch_7
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_7
    src_ptr, _keepalive = _resolve_host_ptr(h2d_src)
    return c_fn(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5, a6,
        h2d_dst, src_ptr, h2d_bytes,
        copy_dst, copy_src, copy_bytes,
    )


def launch_7_with_h2d_i32(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    a5: int,
    a6: int,
    h2d_dst: int = 0,
    h2d_vals: Sequence[int] = (),
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch a 7-arg kernel with an inline pre-launch int32 metadata H2D upload."""
    n = len(h2d_vals)
    if n <= 8:
        c_fn = _c_launch_7_h2d_i32
        if c_fn is None:
            _load_or_raise()
            c_fn = _c_launch_7_h2d_i32
        v0 = h2d_vals[0] if n > 0 else 0
        v1 = h2d_vals[1] if n > 1 else 0
        v2 = h2d_vals[2] if n > 2 else 0
        v3 = h2d_vals[3] if n > 3 else 0
        v4 = h2d_vals[4] if n > 4 else 0
        v5 = h2d_vals[5] if n > 5 else 0
        v6 = h2d_vals[6] if n > 6 else 0
        v7 = h2d_vals[7] if n > 7 else 0
        return c_fn(
            fn, gx, bx, smem, stream,
            needs_coop, counter_ptr,
            a0, a1, a2, a3, a4, a5, a6,
            h2d_dst, n,
            v0, v1, v2, v3, v4, v5, v6, v7,
            copy_dst, copy_src, copy_bytes,
        )

    arr = (ctypes.c_int32 * n)(*h2d_vals)
    return launch_7(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5, a6,
        h2d_dst=h2d_dst,
        h2d_src=ctypes.addressof(arr),
        h2d_bytes=n * 4,
        copy_dst=copy_dst,
        copy_src=copy_src,
        copy_bytes=copy_bytes,
    )


def launch_8_a2a(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    a5: int,
    a6: int,
    a7: int,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch an 8-arg alltoall (6 ptrs + 2 i32s) kernel with optional counter reset and D2D copy."""
    c_fn = _c_launch_8_a2a
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_8_a2a
    return c_fn(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5, a6, a7,
        copy_dst, copy_src, copy_bytes,
    )


def launch_8_p2p(
    fn: Any,
    gx: int,
    bx: int,
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    a0: int,
    a1: int,
    a2: int,
    a3: int,
    a4: int,
    a5: int,
    a6: int,
    a7: int,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch an 8-arg P2P exchange (3 ptrs + 5 i32s) kernel with optional counter reset and D2D copy."""
    c_fn = _c_launch_8_p2p
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_8_p2p
    return c_fn(
        fn, gx, bx, smem, stream,
        needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5, a6, a7,
        copy_dst, copy_src, copy_bytes,
    )


def _unpack_dim3(dim: int | Sequence[int]) -> tuple[int, int, int]:
    if isinstance(dim, int):
        return dim, 1, 1
    if len(dim) == 1:
        return int(dim[0]), 1, 1
    if len(dim) == 2:
        return int(dim[0]), int(dim[1]), 1
    if len(dim) == 3:
        return int(dim[0]), int(dim[1]), int(dim[2])
    raise ValueError(f"Expected int or 1..3-element dim tuple, got {dim!r}")


def launch_generic(
    fn: Any,
    grid_dim: int | Sequence[int],
    block_dim: int | Sequence[int],
    smem: int,
    stream: Any,
    needs_coop: int,
    counter_ptr: int,
    kernel_args: Sequence[tuple[str | int, Any]],
    *,
    h2d_dst: int = 0,
    h2d_src: Any = None,
    h2d_bytes: int = 0,
    copy_dst: int = 0,
    copy_src: int = 0,
    copy_bytes: int = 0,
) -> int:
    """Launch an arbitrary kernel ABI (up to 64 args) via ``kcert_fl_launch_generic``.

    Each element of ``kernel_args`` is ``(abi_kind, value)`` where ``abi_kind`` is:
    - ``0`` or ``"pointer"``/``"ptr"``/``"u64"``/``"i64"`` (64-bit integer/address)
    - ``1`` or ``"i32"``/``"u32"`` (32-bit integer)
    - ``"f32"`` (32-bit IEEE float) or ``"f64"`` (64-bit IEEE float)
    """
    c_fn = _c_launch_generic
    if c_fn is None:
        _load_or_raise()
        c_fn = _c_launch_generic

    gx, gy, gz = _unpack_dim3(grid_dim)
    bx, by, bz = _unpack_dim3(block_dim)
    nargs = len(kernel_args)
    if nargs > 0:
        kinds_arr = (ctypes.c_uint8 * nargs)()
        vals_arr = (ctypes.c_uint64 * nargs)()
        for idx, (abi, val) in enumerate(kernel_args):
            if abi == 0 or abi in _U64_KINDS:
                kinds_arr[idx] = 0
                vals_arr[idx] = int(val) & 0xFFFFFFFFFFFFFFFF
            elif abi == 1 or abi in _U32_KINDS:
                kinds_arr[idx] = 1
                vals_arr[idx] = int(val) & 0xFFFFFFFF
            elif abi == "f32":
                kinds_arr[idx] = 1
                vals_arr[idx] = struct.unpack("<I", struct.pack("<f", float(val)))[0]
            elif abi == "f64":
                kinds_arr[idx] = 0
                vals_arr[idx] = struct.unpack("<Q", struct.pack("<d", float(val)))[0]
            else:
                raise ValueError(f"Unsupported kernel_args ABI kind at index {idx}: {abi!r}")
    else:
        kinds_arr = None
        vals_arr = None

    src_ptr, _keepalive = _resolve_host_ptr(h2d_src)
    return c_fn(
        fn,
        gx, gy, gz,
        bx, by, bz,
        smem, stream,
        needs_coop, counter_ptr,
        nargs, kinds_arr, vals_arr,
        h2d_dst, src_ptr, h2d_bytes,
        copy_dst, copy_src, copy_bytes,
    )
