"""FP8 inputs that the device model says are worse than any measured one (#1648). usage: worst.py CUBIN LOCK|- OUT.json

One subnormal operand (significand 1) times a power of two, and 31 equal products that the model drops whole.
`predicted` was computed from the model before any device run. Exit 1 if the device returns another word."""
import ctypes, fcntl, json, os, sys, threading
from pathlib import Path
cub, lock, out = sys.argv[1:4]; sys.argv = sys.argv[:1]
from model import decode, predict
CASES = dict(e4m3=(0x01, 0x78, 0x0f, 0x08))


def ratio(fmt, a, b, result):
    p = [decode(fmt, x)[0] * decode(fmt, y)[0] for x, y in zip(a, b)]; norm = sum(map(abs, p)); e = 0
    for _ in range(34): e += (norm + e) / 8192 + 2.0 ** -126
    return float(abs(result - sum(p)) / e)


def case(fmt, sub, big, x, y):
    a, b = [sub] + [x] * 31, [big] + [y] * 31
    p = predict(fmt, fmt, dict(seed='0x0', a=[hex(v) for v in a], b=[hex(v) for v in b]), 13, 14)
    return dict(a=a, b=b, predicted=float(p), predicted_ratio=ratio(fmt, a, b, p))


C = {'e4m3': case('e4m3', *CASES['e4m3']),
     'e5m2': max((case('e5m2', 1, i << 2, 7, j << 2) for i in range(1, 31) for j in range(1, 31)), key=lambda c: c['predicted_ratio'])}
if cub == '--predict':
    print({k: (v['predicted_ratio'], hex(v['b'][0]), hex(v['b'][1])) for k, v in C.items()}); sys.exit()
import torch
fh = None if lock == '-' else open(lock)
if fh: fcntl.flock(fh, fcntl.LOCK_EX)
t = threading.Timer(60, lambda: os._exit(9)); t.daemon = True; t.start()
V = ctypes.c_void_p; cu = ctypes.CDLL('libcuda.so.1'); torch.zeros(1, device='cuda'); mod = V()


def ck(r):
    if r: raise RuntimeError(f'CUDA error {r}')


ck(cu.cuModuleLoadData(ctypes.byref(mod), Path(cub).read_bytes())); ok = True
for fmt, c in C.items():
    A = torch.tensor(c['a'], dtype=torch.uint8, device='cuda').repeat(1, 64, 1).contiguous(); B = torch.tensor(c['b'], dtype=torch.uint8, device='cuda').repeat(1, 8, 1).contiguous()
    s = torch.zeros((1, 64, 8), dtype=torch.int32, device='cuda'); r = torch.full((1, 64, 8), -1, dtype=torch.int32, device='cuda'); f = V(); ck(cu.cuModuleGetFunction(ctypes.byref(f), mod, fmt.encode()))
    torch.cuda.synchronize(); v = [ctypes.c_uint64(x.data_ptr()) for x in (A, B, s, r)]; arr = (V * 4)(*[ctypes.cast(ctypes.byref(x), V) for x in v])
    ck(cu.cuLaunchKernel(f, *[ctypes.c_uint(x) for x in (1, 1, 1, 128, 1, 1, 0)], None, arr, None)); ck(cu.cuCtxSynchronize())
    w = sorted(set((r.long() & 0xffffffff).flatten().tolist())); x = [decode('f32', i)[0] for i in w]
    c.update(words=[hex(i) for i in w], measured=[float(i) for i in x], measured_ratio=[ratio(fmt, c['a'], c['b'], i) for i in x]); ok &= c['measured'] == [c['predicted']]
R = dict(device=torch.cuda.get_device_name(0), uuid=str(torch.cuda.get_device_properties(0).uuid), as_predicted=ok, cases=C)
Path(out).write_text(json.dumps(R, indent=1)); print(json.dumps({k: (v['predicted_ratio'], v['measured_ratio']) for k, v in C.items()}), 'as predicted:', ok); sys.exit(not ok)
