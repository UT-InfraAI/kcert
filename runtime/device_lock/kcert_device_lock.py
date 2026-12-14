"""Hold a device lock from a process's first CUDA use until it exits (KCERT_DEVICE_LOCK=FILE).

Installed as a startup hook (kcert_device_lock.pth next to this file in the interpreter's site-packages, so it also loads
under `python3 -I`). With KCERT_DEVICE_LOCK unset it does nothing. With it set, the process takes flock(FILE, LOCK_EX) at
the first of:
- torch.cuda._lazy_init() (every torch CUDA tensor, stream, event or kernel goes through it);
- ctypes.CDLL of the driver, libcuda.so[.N] (the KDSL launch runtime and the ctypes runners; not the runtime libraries
  libcudart, libcublas, ... that `import torch` preloads);
- an import of cuda-python, cupy or pycuda;
- any other flock/lockf (lock order: the device lock always comes before the bench timing lock or any other lock, so
  a runner that takes KCERT_BENCH_LOCK before touching CUDA cannot deadlock against one that waits for it).
It never releases it: the kernel drops the lock when the process exits, after the driver has freed the process's
device memory. So the CPU-only part of a run (imports, the KDSL build, nvcc/ptxas) runs beside another run's GPU part,
and no two processes ever hold device memory at once.

The holder records its pid in KCERT_DEVICE_LOCK_OWNER; a process whose ancestor is the holder does not lock again, so a
runner's own subprocesses never wait on their parent (subprocess closes inherited fds, so the fd cannot be shared).
A detached process that outlives the holder no longer counts as covered once the holder's pid is gone from its
ancestry. The wait is printed to stderr, and with
OUT set the device conditions at the moment of the lock go to $OUT/conditions-at-lock.txt.
"""
import importlib.abc
import importlib.machinery
import os
import sys

_PATH = os.environ.get('KCERT_DEVICE_LOCK')
_held = False


def _ancestor(pid):
    """pid is this process or one of its ancestors (Linux /proc)."""
    p = os.getpid()
    for _ in range(64):
        if p == pid:
            return True
        if p <= 1:
            return False
        try:
            with open(f'/proc/{p}/stat') as st:
                p = int(st.read().rsplit(')', 1)[1].split()[1])
        except (OSError, ValueError, IndexError):
            return False
    return False


def acquire(reason='cuda'):
    global _held
    if _held or not _PATH:
        return
    import fcntl
    import time
    if _real_flock is None:
        _patch_fcntl(fcntl)
    owner = os.environ.get('KCERT_DEVICE_LOCK_OWNER')
    if owner and _ancestor(int(owner)):
        _held = True                                    # an ancestor holds it for this whole process tree
        return
    _held = True                                        # set first: the nvidia-smi snapshot below must not re-enter
    t0 = time.time()
    f = os.open(_PATH, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    _real_flock(f, fcntl.LOCK_EX)
    os.environ['KCERT_DEVICE_LOCK_OWNER'] = str(os.getpid())
    sys.stderr.write(f'=== device lock after {time.time() - t0:.1f} s (pid {os.getpid()}, at {reason})\n')
    sys.stderr.flush()
    out = os.environ.get('OUT')
    if out and os.path.isdir(out):
        import subprocess
        with open(os.path.join(out, 'conditions-at-lock.txt'), 'a') as c:
            subprocess.run(['nvidia-smi', '--query-gpu=timestamp,clocks.sm,clocks.mem,temperature.gpu,power.draw,'
                            'utilization.gpu,memory.used', '--format=csv,noheader'], stdout=c, stderr=c, check=False)
            subprocess.run(['nvidia-smi', '--query-compute-apps=pid,process_name,used_memory',
                            '--format=csv,noheader'], stdout=c, stderr=c, check=False)


def _patch_torch_cuda(mod):
    real = mod._lazy_init
    if getattr(real, '_kdv_locked', False):
        return

    def _lazy_init(*a, **k):
        acquire('torch.cuda._lazy_init')
        return real(*a, **k)
    _lazy_init._kdv_locked = True
    mod._lazy_init = _lazy_init


def _patch_ctypes(mod):
    real = mod.CDLL.__init__
    if getattr(real, '_kdv_locked', False):
        return

    def __init__(self, name, *a, **k):
        base = os.path.basename(str(name)) if name else ''
        if base == 'libcuda.dylib' or base == 'libcuda.so' or base.startswith('libcuda.so.'):   # the driver only
            acquire('ctypes.CDLL(libcuda)')
        return real(self, name, *a, **k)
    __init__._kdv_locked = True
    mod.CDLL.__init__ = __init__


def _patch_fcntl(mod):
    """Lock order: the device lock is always taken before any other lock (the bench timing lock above all). A runner
    that takes KCERT_BENCH_LOCK before its first CUDA use would otherwise hold it while waiting for the device lock, held
    by a run that waits for the bench lock (the 2026-11-22 ABBA deadlock on the GH200)."""
    global _real_flock
    if getattr(mod.flock, '_kdv_locked', False):
        return
    real_flock, real_lockf = mod.flock, mod.lockf
    _real_flock = real_flock

    def other(fd):
        try:
            a = os.fstat(fd if isinstance(fd, int) else fd.fileno())
            b = os.stat(_PATH)
            return (a.st_ino, a.st_dev) != (b.st_ino, b.st_dev)
        except (OSError, ValueError, AttributeError):
            return True

    def flock(fd, op):
        if not _held and not (op & mod.LOCK_UN) and other(fd):
            acquire('another lock (lock order)')
        return real_flock(fd, op)

    def lockf(fd, cmd, *a):
        if not _held and cmd != mod.LOCK_UN and other(fd):
            acquire('another lock (lock order)')
        return real_lockf(fd, cmd, *a)
    flock._kdv_locked = lockf._kdv_locked = True
    mod.flock, mod.lockf = flock, lockf


_real_flock = None
_POST = {'torch.cuda': _patch_torch_cuda, 'ctypes': _patch_ctypes, 'fcntl': _patch_fcntl}
_EAGER = ('cuda', 'cupy', 'pycuda')


class _Loader(importlib.abc.Loader):
    def __init__(self, inner, name):
        self.inner, self.name = inner, name

    def create_module(self, spec):
        return self.inner.create_module(spec)

    def exec_module(self, module):
        if self.name in _EAGER:
            acquire(f'import {self.name}')
        self.inner.exec_module(module)
        if self.name in _POST:
            _POST[self.name](module)


class _Finder(importlib.abc.MetaPathFinder):
    def find_spec(self, name, path, target=None):
        if name not in _POST and name not in _EAGER:
            return None
        for finder in sys.meta_path:
            if finder is self or not hasattr(finder, 'find_spec'):
                continue
            spec = finder.find_spec(name, path, target)
            if spec is not None:
                if spec.loader is not None and hasattr(spec.loader, 'exec_module'):
                    spec.loader = _Loader(spec.loader, name)
                return spec
        return None


def install():
    if not _PATH or any(isinstance(f, _Finder) for f in sys.meta_path):
        return
    for name, patch in _POST.items():
        if name in sys.modules:
            patch(sys.modules[name])
    sys.meta_path.insert(0, _Finder())


install()
