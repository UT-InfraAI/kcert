"""Run the ldmatrix bridge litmus (#1697). usage: run.py CUBIN LOCK|- OUT.json [--quick]. Needs torch and libcuda.

Runs every test, for ldmatrix.x4 and ldmatrix.x4.trans, in both forms. "wrong" counts checked thread-rounds in which
the lane received a word other than the assigned one. A hazard form with no wrong word is "not observed in N
thread-rounds": no evidence, not a pass. A control must have 0. The lock is held around kernel launches only."""
import sys, os, json, ctypes, fcntl, hashlib, random, threading, time, contextlib
from pathlib import Path
import torch
cub, lock, out = sys.argv[1:4]; Q = '--quick' in sys.argv
V = ctypes.c_void_p; cu = ctypes.CDLL('libcuda.so.1'); rng = random.Random(1697)
TESTS = 'LDM_CP_WAIT LDM_CP_BAR LDM_ST_BAR LDM_CP_WAR LDM_ROLE_CP LDM_ROLE_ST'.split()
ID = {n: i for i, n in enumerate(TESTS)}

@contextlib.contextmanager
def gpu_lock():
    if lock == '-':
        yield; return
    with open(lock) as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        try: yield
        finally: fcntl.flock(fh, fcntl.LOCK_UN)

def ck(r, w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')

def launch(name, grid, block, smem, *args):
    f = V(); ck(cu.cuModuleGetFunction(ctypes.byref(f), mod, name.encode()), name)
    vals = [ctypes.c_uint64(a.data_ptr()) if torch.is_tensor(a) else ctypes.c_uint32(a) for a in args]
    arr = (V * len(vals))(*[ctypes.cast(ctypes.byref(v), V) for v in vals])
    with gpu_lock():
        ck(cu.cuLaunchKernel(f, *[ctypes.c_uint(x) for x in (grid, 1, 1, block, 1, 1, smem)], None, arr, None), 'launch')
        torch.cuda.synchronize()

wd = threading.Timer(1800, lambda: (print('WATCHDOG: the device did not finish', flush=True), os._exit(9))); wd.daemon = True; wd.start()
t0 = time.time(); torch.cuda.init(); z = lambda n: torch.zeros(n, dtype=torch.int32, device='cuda'); z(1)
mod = V(); ck(cu.cuModuleLoadData(ctypes.byref(mod), Path(cub).read_bytes()), 'load')
sms = torch.cuda.get_device_properties(0).multi_processor_count
chunks = 1 << 17; words = chunks * 128
G = torch.empty(words, dtype=torch.int32, device='cuda')   # 64 MB of source chunks
launch('fill_src', (words + 255) // 256, 256, 0, G, words)
R = {'device': torch.cuda.get_device_name(0), 'cubin_sha256': hashlib.sha256(Path(cub).read_bytes()).hexdigest(),
     'launches_per_form': 3 if Q else 20, 'rounds_per_launch': 50 if Q else 400, 'blocks': 2 * sms, 'tests': {}}

def run(i, tr, bad):
    e = z(3); B = 2 * sms
    for _ in range(R['launches_per_form']):
        launch('ldm_litmus', B, 128, 1024, e, G, chunks, i, tr, bad, R['rounds_per_launch'], rng.getrandbits(30))
    w, _, k = [x & 0xffffffff for x in e.tolist()]
    return dict(wrong=w, thread_rounds=k)

for n in TESTS:
    for tr in (0, 1):
        key = f"{n}{'_TRANS' if tr else ''}"
        c = run(ID[n], tr, 0); b = run(ID[n], tr, 1)
        o = 'observed' if b['wrong'] else f"not observed in {b['thread_rounds']} thread-rounds"
        R['tests'][key] = dict(hazard=b, control=c, outcome=o, control_clean=c['wrong'] == 0)
        print(key, R['tests'][key], flush=True); Path(out).write_text(json.dumps(R, indent=1))
R['seconds'] = round(time.time() - t0, 1); Path(out).write_text(json.dumps(R, indent=1))
print('seconds', R['seconds'])
