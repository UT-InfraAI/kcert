"""Coordinated multi-rank compilation, fail-closed TV, and atomic disk cache for ``kcert.dist``.

Delegates rank-safe ``flock`` + atomic ``os.replace`` publication to
``runtime.cache`` and fail-closed PTX/SASS sync translation validation to
``runtime.backend.multigpu_build.compile_certified_multigpu_kernel``.
"""
from __future__ import annotations

from dataclasses import dataclass
try:
    import fcntl
except ImportError:  # pragma: no cover - POSIX-only
    fcntl = None  # type: ignore[assignment]
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import Any, Sequence

from kcert.dist.pools import (
    _ORIG_DIST_FUNCS,
    _SymmetricStagingPool,
    _internal_dist_guard,
    dist,
)
from runtime.backend.multigpu_build import (
    compile_certified_multigpu_kernel,
    verify_multigpu_receipt,
)
from runtime.cache import (
    AtomicArtifactCache,
    atomic_write_text,
    file_stamp_matches,
    sha256_digest,
)
from runtime.launch.multigpu_ipc import IpcLoadedKernel
from runtime.toolchain import ROOT


def _load_sync_verifier() -> tuple[Any, Any]:
    """Return ``(verify_emitted_sync, assert_emitted_sync_valid)`` from ``runtime.backend``."""
    try:
        from runtime.backend import verify_emitted_sync as _mod

        return (
            getattr(_mod, "verify_emitted_sync", None),
            getattr(_mod, "assert_emitted_sync_valid", None),
        )
    except ImportError:
        return None, None


def default_multigpu_core_path() -> Path:
    """Resolve the ``multigpu_core`` compiler binary path."""
    env = os.environ.get("KCERT_MULTIGPU_CORE")
    if env:
        return Path(env).expanduser().resolve()
    # Supports both kcert/distributed.py and kcert/dist/compiler.py layouts
    kcert_pkg_dir = Path(__file__).resolve().parents[1]
    bundled = kcert_pkg_dir / "_bin" / "multigpu_core"
    if bundled.is_file():
        return bundled
    return (ROOT / "outputs" / "public" / "multigpu_core").resolve()


def _default_cache_dir() -> Path:
    env = os.environ.get("KCERT_MULTIGPU_CACHE_DIR")
    if env:
        return Path(env).expanduser().resolve()
    uid = os.getuid() if hasattr(os, "getuid") else 0
    return Path(tempfile.gettempdir()) / f"kcert_multigpu_cache_{uid}"


def _is_f16_sum_reduction_args(args_tuple: tuple[str, ...]) -> bool:
    """Return True if ``args_tuple`` compiles an FP16 sum reduction with bounded-sum precondition."""
    if len(args_tuple) < 2 or args_tuple[0] != "compile":
        return False
    sub = args_tuple[1]
    if sub == "twoshot_allreduce_f16":
        return True
    if sub in ("allreduce_typed", "reducescatter_typed", "fused_region_allreduce", "graph_allreduce_typed", "multimem_allreduce") and len(args_tuple) >= 8:
        return args_tuple[6] == "f16" and args_tuple[7] == "sum"
    if sub == "reduce_typed" and len(args_tuple) >= 9:
        return args_tuple[7] == "f16" and args_tuple[8] == "sum"
    return False


@dataclass(frozen=True)
class _CompiledCollectiveArtifact:
    key: str
    kernel_args: tuple[str, ...]
    cubin_path: Path
    cubin_sha256: str
    binding: dict[str, Any]
    compiler_provenance: dict[str, Any]
    sync_verified: bool | None
    sass_has_sys_ops: bool | None


_CORE_CAPABILITY_CACHE: dict[tuple[Path, int], frozenset[str]] = {}


def probe_multigpu_core_subcommands(core_path: Path | None = None) -> frozenset[str]:
    """Inspect ``multigpu_core --help`` and return the set of supported subcommands."""
    exe = (core_path or default_multigpu_core_path()).expanduser().resolve()
    if not exe.is_file():
        return frozenset()
    try:
        cache_key = (exe, int(exe.stat().st_mtime_ns))
    except OSError:
        return frozenset()
    cached = _CORE_CAPABILITY_CACHE.get(cache_key)
    if cached is not None:
        return cached
    proc = subprocess.run([str(exe), "--help"], capture_output=True, text=True)
    text = (proc.stdout or "") + "\n" + (proc.stderr or "")
    subcmds: set[str] = set()
    for line in text.splitlines():
        parts = line.strip().split()
        if len(parts) >= 3 and parts[0] == "multigpu_core" and parts[1] == "compile":
            subcmds.add(parts[2])
        elif len(parts) >= 2 and parts[0] == "multigpu_core":
            subcmds.add(parts[1])
    result = frozenset(subcmds)
    _CORE_CAPABILITY_CACHE[cache_key] = result
    return result


class CompilerMixin:
    """Coordinated multi-rank compilation, fail-closed TV, and disk/module caching."""

    def _get_hot_kernel(
        self,
        hot_key: tuple[Any, ...],
        kernel_args_fn: Any,
        *,
        group: Any,
        pool: _SymmetricStagingPool,
        default_max_ep: int = 2,
    ) -> tuple[_CompiledCollectiveArtifact, IpcLoadedKernel, int, int]:
        cached = self._hot_kernel_cache.get(hot_key)
        if cached is not None and not cached[1].unloaded:
            return cached
        art, loaded = self._get_or_compile(kernel_args_fn(), group=group, pool=pool)
        num_ch = int(art.binding.get("num_channels", 1))
        req_ep = int(art.binding.get("max_ep_per_launch", default_max_ep))
        entry = (art, loaded, num_ch, req_ep)
        self._hot_kernel_cache[hot_key] = entry
        return entry

    def _get_or_compile(
        self,
        kernel_args: Sequence[str],
        *,
        group: Any,
        pool: _SymmetricStagingPool,
    ) -> tuple[_CompiledCollectiveArtifact, IpcLoadedKernel]:
        args_tuple = tuple(str(a) for a in kernel_args)
        art = self._compiled.get(args_tuple)
        if art is None:
            art = self._compile_coordinated(args_tuple, group=group, pool=pool)
            self._compiled[args_tuple] = art
            rec_entry: dict[str, Any] = {
                "kernel_args": list(art.kernel_args),
                "entry_point": art.binding.get("entry_point"),
                "cubin_sha256": art.cubin_sha256,
                "sync_verified": art.sync_verified,
                "sass_has_sys_ops": art.sass_has_sys_ops,
            }
            if _is_f16_sum_reduction_args(art.kernel_args):
                rec_entry["fp16_sum_precondition_max_abs"] = self.fp16_max_abs_sum
            self._stats.compiled_kernels.append(rec_entry)

        load_key = (pool.device_id, art.key)
        loaded = self._loaded.get(load_key)
        if loaded is None or loaded.unloaded:
            loaded = pool.ctx.load_cubin(
                art.cubin_path,
                art.binding["entry_point"],
                expected_sha256=art.cubin_sha256,
                dynamic_smem_bytes=int(art.binding.get("dynamic_smem_bytes", 0)),
            )
            self._loaded[load_key] = loaded
        return art, loaded

    def _compile_coordinated(
        self,
        args_tuple: tuple[str, ...],
        *,
        group: Any,
        pool: _SymmetricStagingPool,
    ) -> _CompiledCollectiveArtifact:
        core_stat = self.core_path.stat()
        key_payload = json.dumps(
            {
                "core": str(self.core_path),
                "mtime_ns": core_stat.st_mtime_ns,
                "size": core_stat.st_size,
                "profile": self.profile,
                "disassemble": self.disassemble,
                "args": list(args_tuple),
            },
            sort_keys=True,
        )
        key = sha256_digest(key_payload)[:24]
        artifact_cache = AtomicArtifactCache(self.cache_dir)
        artifact_cache.ensure_dir()
        dest_dir = artifact_cache.path_for(key)
        lock_path = artifact_cache.path_for(f".lock_{key}")

        def _load_existing_meta(d: Path) -> dict[str, Any] | None:
            bp = d / "build.json"
            mp = d / "cache_meta.json"
            sp = d / ".cache_stamp"
            if not file_stamp_matches(mp, sp, key) or not bp.is_file():
                return None
            try:
                cache_meta = json.loads(mp.read_text(encoding="utf-8"))
                if cache_meta.get("sync_verified") is not True:
                    return None
                rec = verify_multigpu_receipt(bp)
                cubin_info = rec["files"]["cubin"]
                cubin_path = Path(cubin_info["path"])
                if not cubin_path.is_file():
                    return None
                sass_has_sys = cache_meta.get("sass_has_sys_ops")
                if sass_has_sys is None and isinstance(rec.get("sass_audit"), dict):
                    sass_has_sys = rec["sass_audit"].get("has_sys_scope_ops")
                return {
                    "cubin_path": str(cubin_path),
                    "cubin_sha256": str(cubin_info["sha256"]),
                    "binding": dict(rec["binding"]),
                    "compiler_provenance": dict(rec.get("compiler_provenance", {})),
                    "sync_verified": True,
                    "sass_has_sys_ops": sass_has_sys,
                }
            except Exception:
                return None

        # Rank 0 checks the on-disk cache (and compiles atomically on miss) strictly
        # under fcntl.flock (LOCK_SH for reads, LOCK_EX for clean+compile+publish) so
        # concurrent processes sharing KCERT_MULTIGPU_CACHE_DIR never race on rmtree
        # or .cache_stamp, then broadcasts metadata to all ranks in lockstep.
        meta_box: list[Any] = [None]
        if pool.rank == 0:
            try:
                existing: dict[str, Any] | None = None
                with open(lock_path, "a+b") as lock_file:
                    if fcntl is not None:
                        fcntl.flock(lock_file.fileno(), fcntl.LOCK_SH)
                    try:
                        existing = _load_existing_meta(dest_dir)
                    finally:
                        if fcntl is not None:
                            fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

                if existing is not None:
                    meta_box[0] = existing
                else:
                    with open(lock_path, "a+b") as lock_file:
                        if fcntl is not None:
                            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
                        try:
                            # Re-check inside LOCK_EX in case a sibling process finished first
                            rechecked = _load_existing_meta(dest_dir)
                            if rechecked is not None:
                                meta_box[0] = rechecked
                            else:
                                stamp_file = dest_dir / ".cache_stamp"
                                if stamp_file.is_file():
                                    try:
                                        stamp_file.unlink()
                                    except OSError:
                                        pass
                                if dest_dir.exists():
                                    shutil.rmtree(dest_dir, ignore_errors=True)
                                try:
                                    # Compile into dest_dir with mandatory fail-closed TV inside
                                    # build_multigpu_emission (require_sync_manifest=True).
                                    receipt = compile_certified_multigpu_kernel(
                                        self.core_path,
                                        list(args_tuple),
                                        dest_dir,
                                        profile=self.profile,
                                        disassemble=self.disassemble,
                                        require_sync_manifest=True,
                                    )
                                    core_out = receipt.get("core_output") or {}
                                    manifest = core_out.get("sync_manifest")
                                    if not isinstance(manifest, list) or len(manifest) == 0:
                                        raise RuntimeError(
                                            f"kcert.distributed: missing or empty sync_manifest for {args_tuple} (fail-closed)"
                                        )
                                    sync_val = receipt.get("sync_validation")
                                    if not isinstance(sync_val, dict) or sync_val.get("ok") is not True:
                                        raise RuntimeError(
                                            f"kcert.distributed: verify_emitted_sync failed: {sync_val}"
                                        )
                                    sass_has_sys = (
                                        receipt["sass_audit"].get("has_sys_scope_ops")
                                        if isinstance(receipt.get("sass_audit"), dict)
                                        else None
                                    )
                                    verify_multigpu_receipt(dest_dir / "build.json")
                                    cache_meta = {
                                        "sync_verified": True,
                                        "sass_has_sys_ops": sass_has_sys,
                                    }
                                    atomic_write_text(
                                        dest_dir / "cache_meta.json",
                                        json.dumps(cache_meta, indent=2) + "\n",
                                        encoding="utf-8",
                                    )
                                    atomic_write_text(
                                        dest_dir / ".cache_stamp",
                                        key + "\n",
                                        encoding="ascii",
                                    )
                                    meta_box[0] = {
                                        "cubin_path": str(Path(receipt["files"]["cubin"]["path"])),
                                        "cubin_sha256": str(receipt["files"]["cubin"]["sha256"]),
                                        "binding": dict(receipt["binding"]),
                                        "compiler_provenance": dict(receipt.get("compiler_provenance", {})),
                                        "sync_verified": True,
                                        "sass_has_sys_ops": sass_has_sys,
                                    }
                                except Exception:
                                    shutil.rmtree(dest_dir, ignore_errors=True)
                                    raise
                        finally:
                            if fcntl is not None:
                                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)
            except Exception as exc:
                meta_box[0] = {"error": f"{type(exc).__name__}: {exc}"}

        if pool.world_size > 1 and dist is not None and dist.is_initialized():
            with _internal_dist_guard():
                bcast_obj = _ORIG_DIST_FUNCS.get("broadcast_object_list", dist.broadcast_object_list)
                bcast_obj(meta_box, src=self._group_rank0_global(group), group=group)

        meta = meta_box[0]
        if not isinstance(meta, dict):
            raise RuntimeError(f"kcert.distributed: failed to compile kernel {args_tuple}")
        if "error" in meta:
            raise RuntimeError(
                f"kcert.distributed: rank 0 compile failed for {args_tuple}: {meta['error']}"
            )

        return _CompiledCollectiveArtifact(
            key=key,
            kernel_args=args_tuple,
            cubin_path=Path(meta["cubin_path"]),
            cubin_sha256=str(meta["cubin_sha256"]),
            binding=dict(meta["binding"]),
            compiler_provenance=dict(meta["compiler_provenance"]),
            sync_verified=meta["sync_verified"],
            sass_has_sys_ops=meta["sass_has_sys_ops"],
        )


__all__ = [
    "CompilerMixin",
    "_CORE_CAPABILITY_CACHE",
    "_CompiledCollectiveArtifact",
    "_default_cache_dir",
    "_is_f16_sum_reduction_args",
    "_load_sync_verifier",
    "default_multigpu_core_path",
    "probe_multigpu_core_subcommands",
]
