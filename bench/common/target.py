"""The target profile and device of a bench run (#568, part of #560).

Bench runners read the device, the GPU lock, the `-arch` flag and the device check from this module
instead of A100 literals. The selection comes from the environment:

- `KCERT_PROFILE`: the target profile of `runtime/target_profiles.json` (default `a100@v0`). An unknown
  profile is refused.
- `KCERT_BENCH_DEVICE`: the `cuda-uuid:<hex>` identity of the bench GPU. Without it, the first visible
  GPU is auto-detected via `nvidia-smi` (honoring `CUDA_VISIBLE_DEVICES` when set to a single GPU).
- `KCERT_BENCH_TARGET`: what compiler sessions bind. `architecture` (the default) binds `cuda-arch:<profile>`, so
  a build verifies on every GPU of the profile with its pinned driver; `device` binds the selected GPU's UUID.
  `DEVICE` always names the physical bench GPU, for the lock, contention and condition records.
- `KCERT_BENCH_LOCK`: the timing lock that serializes GPU phases. Without it, a per-device lock under `/tmp` is used.
- `KCERT_BENCH_LOCK_TIMEOUT`: seconds `gpu_lock()` waits for a busy lock before it fails (default 1800; 0: no
  bound).
- `KCERT_TOOLCHAIN_PINS`: the toolchain pins (see `runtime/toolchain.py`), for `toolkit()`.

With none of these set, every value equals the literal it replaces, so A100 runs on GPU 1 are unchanged.
This module only selects; the compiler, the backend and the launchers still check the device, the pins
and the driver themselves.

Shell scripts read a value with `python3 bench/common/target.py lock` (or `device`, `arch`, `sm`, `profile`).
"""
from __future__ import annotations

from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT =Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime import profiles  # noqa: E402

# Optional per-profile defaults (empty by default; auto-detects visible GPU via nvidia-smi).
BENCH_DEFAULTS: dict[str, dict[str, str]] = {}

PROFILE: str = os.environ.get('KCERT_PROFILE') or profiles.DEFAULT_PROFILE
_DESCRIPTION = profiles.profile(PROFILE)
FAMILY: str = _DESCRIPTION['device_family']
SM: str = _DESCRIPTION['sm_target']
ARCH: str = '-arch=' + SM
CUBIN_SM: str = _DESCRIPTION['cubin_sm']
PTX_FEATURE: str = _DESCRIPTION['ptx_feature']
COMPUTE_CAPABILITY: tuple[int, int] = tuple(_DESCRIPTION['device']['compute_capability'])
DEVICE_NAME: str = _DESCRIPTION['device']['name_contains']
_UUID = re.compile(r'cuda-uuid:[0-9a-f]{32}')


def _visible_device() -> str:
    visible = os.environ.get('CUDA_VISIBLE_DEVICES', '').strip()
    if ',' in visible:
        raise RuntimeError(f'multiple GPUs in CUDA_VISIBLE_DEVICES ({visible!r}); '
                           'set KCERT_BENCH_DEVICE or select a single GPU')
    cmd = ['nvidia-smi', '--query-gpu=uuid', '--format=csv,noheader']
    if visible:
        cmd = ['nvidia-smi', '-i', visible, '--query-gpu=uuid', '--format=csv,noheader']
    lines = [
        line.strip()
        for line in subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.splitlines()
        if line.strip()
    ]
    if not lines:
        raise RuntimeError(f'no visible GPU found for profile {PROFILE}; set KCERT_BENCH_DEVICE')
    return 'cuda-uuid:' + lines[0].removeprefix('GPU-').replace('-', '').lower()


def _device() -> str:
    selected = os.environ.get('KCERT_BENCH_DEVICE') or BENCH_DEFAULTS.get(PROFILE, {}).get('device') or _visible_device()
    if not _UUID.fullmatch(selected):
        raise RuntimeError(f'malformed bench device {selected!r}; expected cuda-uuid:<32 hex digits>')
    return selected


def _lock() -> str:
    selected = os.environ.get('KCERT_BENCH_LOCK') or BENCH_DEFAULTS.get(PROFILE, {}).get('lock')
    if selected:
        return selected
    return f"/tmp/kcert-{PROFILE.replace('@', '-')}-{_device().removeprefix('cuda-uuid:')[:12]}-timing.lock"


def _target_device() -> str:
    mode = os.environ.get('KCERT_BENCH_TARGET', 'architecture')
    if mode == 'architecture':
        return 'cuda-arch:' + PROFILE
    if mode == 'device':
        return _device()
    raise RuntimeError(f'unknown KCERT_BENCH_TARGET {mode!r}; expected architecture or device')


_LAZY = {'DEVICE': _device, 'LOCK': _lock, 'TARGET_DEVICE': _target_device}
_CACHE: dict[str, str] = {}


def __getattr__(name: str) -> str:
    # DEVICE and LOCK resolve on first use: a profile without defaults asks nvidia-smi only when a runner needs them.
    if name in _LAZY:
        if name not in _CACHE:
            _CACHE[name] = _LAZY[name]()
        return _CACHE[name]
    raise AttributeError(f'module {__name__!r} has no attribute {name!r}')


def lock_holders(path) -> list[str]:
    """The processes holding a `flock` on `path` (from /proc/locks; waiters, marked `->`, are not holders), each as
    "pid <n>: <command line>". Best effort: empty when /proc/locks is unreadable or names no holder."""
    try:
        inode = os.stat(path).st_ino
        lines = Path('/proc/locks').read_text().splitlines()
    except OSError:
        return []
    holders = []
    for line in lines:
        fields = line.split()
        if '->' in fields or len(fields) < 6 or fields[1] != 'FLOCK':
            continue
        if fields[5].rsplit(':', 1)[-1] != str(inode):
            continue
        try:
            command = Path(f'/proc/{fields[4]}/cmdline').read_bytes().replace(b'\0', b' ').decode(errors='replace')
        except OSError:
            command = '?'
        holders.append(f'pid {fields[4]}: {command.strip()[:200]}')
    return holders


def lock_timeout() -> float:
    """`KCERT_BENCH_LOCK_TIMEOUT` seconds (default 1800; 0 waits without a bound)."""
    value = float(os.environ.get('KCERT_BENCH_LOCK_TIMEOUT', '1800'))
    if value < 0:
        raise RuntimeError('KCERT_BENCH_LOCK_TIMEOUT must be at least 0')
    return value


@contextmanager
def gpu_lock(path=None, timeout=None, poll=1.0):
    """Hold the bench timing lock (an exclusive `flock`) for the duration of the block.

    A busy lock is never waited for silently (window 5 on the GH200, 2026-11-17: L1 #78 waited 20 minutes at 0% CPU
    for the lock before its build, behind a concurrent compute-sanitizer run, with no line in its log). The first
    refused attempt prints the lock and its holders to stderr; after `timeout` seconds (default `lock_timeout()`) a
    still-busy lock raises `RuntimeError` with "GPU lock busy" (the runners' busy pattern, so run_l1.sh retries the
    attempt). `flock` locks belong to open file descriptions: a process that already holds the lock through another
    `open()` waits for itself, so never nest this context."""
    path = __getattr__('LOCK') if path is None else path
    timeout = lock_timeout() if timeout is None else timeout
    with open(path, 'a') as handle:
        started, reported = time.monotonic(), False
        while True:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                waited = time.monotonic() - started
                holders = '; '.join(lock_holders(path)) or 'holder unknown'
                if timeout and waited >= timeout:
                    raise RuntimeError(f'GPU lock busy: {path} still held after {waited:.0f} s ({holders})') from None
                if not reported:
                    print(f'waiting for the GPU lock {path} ({holders}); bound {timeout or "none"} s',
                          file=sys.stderr, flush=True)
                    reported = True
                time.sleep(poll)
        if reported:
            print(f'acquired the GPU lock {path} after {time.monotonic() - started:.0f} s', file=sys.stderr, flush=True)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def device_matches(compute_capability, name: str) -> bool:
    """Whether a CUDA device has the compute capability and name of the selected profile."""
    return profiles.device_matches(PROFILE, tuple(compute_capability), name)


def require_device(compute_capability, name: str, error=RuntimeError, what: str = 'the bench') -> None:
    """Raise `error` unless the device matches the selected profile."""
    if not device_matches(compute_capability, name):
        raise error(f'{what} requires the admitted {FAMILY} profile')


def pinned_driver(pins: dict) -> str:
    """The CUDA driver version that a receipt's toolchain pins give the selected profile."""
    return profiles.pinned_driver(pins, PROFILE)


def toolkit(pins: Path | None = None) -> dict:
    """The selected profile's toolkit: CUDA version, ptxas version and the tool paths found on this host.

    `cuda_root` and `nvcc` derive from the resolved ptxas path (`<cuda_root>/bin/ptxas`); see
    `runtime/toolchain.py` for the resolution order.
    """
    from runtime import toolchain
    if pins is None:
        pins = toolchain.PINS
    resolved = toolchain.with_resolved_paths(profiles.resolve_pins(json.loads(Path(pins).read_text()), PROFILE))
    paths = dict(resolved['paths'])
    result = {'profile': PROFILE, 'cuda': _DESCRIPTION['toolkit']['cuda'],
              'ptxas_version': _DESCRIPTION['toolkit']['ptxas_version'], 'paths': paths}
    if 'ptxas' in paths:
        root = Path(paths['ptxas']).parent.parent
        result['cuda_root'] = str(root)
        result['nvcc'] = str(root / 'bin/nvcc')
    return result


def describe() -> dict:
    return {'profile': PROFILE, 'family': FAMILY, 'sm': SM, 'arch': ARCH, 'compute_capability': list(COMPUTE_CAPABILITY),
            'device_name': DEVICE_NAME, 'device': __getattr__('DEVICE'), 'lock': __getattr__('LOCK')}


def main(argv: list[str]) -> int:
    values = {'profile': lambda: PROFILE, 'family': lambda: FAMILY, 'sm': lambda: SM, 'arch': lambda: ARCH,
              'device': lambda: __getattr__('DEVICE'), 'lock': lambda: __getattr__('LOCK'),
              'json': lambda: json.dumps(describe(), sort_keys=True)}
    if len(argv) != 1 or argv[0] not in values:
        print('usage: target.py {' + ','.join(values) + '}', file=sys.stderr)
        return 2
    print(values[argv[0]]())
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
