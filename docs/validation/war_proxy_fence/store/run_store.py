"""STORE / GENERIC-REFILL litmus runner (#1702 Part 2, user approval 2026-12-08 task 4; the one-CTA shape). GH200, CUDA driver API via ctypes; no torch needed.

  python run_litmus.py child FORM LAUNCHES STAGES SEED     -> one JSON line (counters summed over LAUNCHES launches)
  python run_litmus.py batch OUT.json [ROUNDS] [LAUNCHES] [STAGES]

batch runs ROUNDS rounds; each round runs every form once, in rotating order, as a separate child process with a
120 s timeout (a trap kills only that child's context; a hang is killed). Every form gets the same launch and stage
counts. GPU_LOCK (path) is flocked around each child; GPU_UUID filters the others() record.
"""
import sys, os, json, ctypes, fcntl, subprocess, time, contextlib, hashlib, struct
from pathlib import Path

D = Path(__file__).resolve().parent
CUBIN = D / 'store_war.cubin'
FORMS = ['grefill_lds', 'grefill_arrive_first', 'sts_tma', 'sts_tma_fenced', 'sts_tma_late']
NOUT = 4
SMEM = 32896            # sizeof(Smem): 2*16384 + 2*8 + 2*8 + 4, rounded up to 128
GRID = 264              # 2 CTAs per SM on a 132-SM GH200; no clusters


def child(form, launches, stages, seed):
    cu = ctypes.CDLL('libcuda.so.1'); V = ctypes.c_void_p; U64 = ctypes.c_uint64

    def ck(r, what):
        if r != 0:
            s = ctypes.c_char_p(); cu.cuGetErrorName(r, ctypes.byref(s))
            raise RuntimeError(f'{what}: {r} {s.value.decode() if s.value else ""}')
    cu.cuLaunchKernel.argtypes = [V, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
                                  ctypes.c_uint, ctypes.c_uint, V, V, V]
    cu.cuMemcpyHtoD_v2.argtypes = [U64, V, ctypes.c_size_t]
    cu.cuMemcpyDtoH_v2.argtypes = [V, U64, ctypes.c_size_t]
    cu.cuMemsetD32_v2.argtypes = [U64, ctypes.c_uint, ctypes.c_size_t]
    ck(cu.cuInit(0), 'init'); dev = ctypes.c_int(); ck(cu.cuDeviceGet(ctypes.byref(dev), 0), 'dev')
    ctx = V(); ck(cu.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev), 'ctx'); ck(cu.cuCtxSetCurrent(ctx), 'cur')
    mod = V(); ck(cu.cuModuleLoad(ctypes.byref(mod), str(CUBIN).encode()), 'module')
    fn = V(); ck(cu.cuModuleGetFunction(ctypes.byref(fn), mod, form.encode()), 'function')
    a = U64(); out = U64()
    ck(cu.cuMemAlloc_v2(ctypes.byref(a), 4 * 16384), 'alloc a')
    ck(cu.cuMemAlloc_v2(ctypes.byref(out), 4 * NOUT), 'alloc out')
    ha = b''.join(struct.pack('<4096f', *([float(t + 1)] * 4096)) for t in range(4))     # tile t: all words t + 1
    ck(cu.cuMemcpyHtoD_v2(a.value, ha, len(ha)), 'h2d a')
    tot = [0] * NOUT; t0 = time.time()
    for i in range(launches):
        ck(cu.cuMemsetD32_v2(out.value, 0, NOUT), 'zero out')
        pa, po = ctypes.c_uint64(a.value), ctypes.c_uint64(out.value)
        ps, pz = ctypes.c_int(stages), ctypes.c_uint32((seed * 1000003 + i * 7919) & 0x7fffffff)
        args = (V * 4)(*[ctypes.cast(ctypes.byref(x), V) for x in (pa, po, ps, pz)])
        ck(cu.cuLaunchKernel(fn, GRID, 1, 1, 256, 1, 1, SMEM, None, args, None), 'launch')
        ck(cu.cuCtxSynchronize(), 'sync')
        h = (ctypes.c_uint * NOUT)(); ck(cu.cuMemcpyDtoH_v2(h, out.value, 4 * NOUT), 'd2h')
        tot = [x + y for x, y in zip(tot, h)]
    return dict(form=form, launches=launches, stages_per_cta=stages, grid=GRID, bad_warp_stages=tot[0], aborts=tot[1],
                cta_stages=tot[2], poison_warp_stages=tot[3], seconds=round(time.time() - t0, 3))


def others():
    q = subprocess.run(['nvidia-smi', '--query-compute-apps=gpu_uuid,pid,used_memory', '--format=csv,noheader'],
                       capture_output=True, text=True).stdout
    return [l for l in q.splitlines() if l.strip() and os.environ.get('GPU_UUID', '') in l]


def verdict(per):
    fails = {f: per[f]['bad_warp_stages'] > 0 for f in FORMS}
    sound = {f: per[f]['aborts'] == 0 and per[f]['traps'] == 0 and per[f]['hangs'] == 0 for f in FORMS}
    return dict(fails=fails, poison={f: per[f]['poison_warp_stages'] for f in FORMS}, runs_clean=sound,
                reading='grefill_lds at 0 with grefill_arrive_first failing: no in-flight-load WAR against a generic refill '
                        '(the release of mbarrier.arrive orders the loads; (SrcStore, RdGeneric) as approved). sts_tma seeing '
                        'POISON while sts_tma_fenced stays at 0 (sts_tma_late failing as the control): a generic store can land '
                        'after the TMA write that the arrive let in, so a proxy fence is needed between a generic store and a '
                        'TMA overwrite (the approved sl_proxy <> VisGeneric rule). Diagnostic only; not evidence for any premise.')


def batch(outp, rounds, launches, stages):
    res = dict(_cubin_sha256=hashlib.sha256(CUBIN.read_bytes()).hexdigest(), _rounds=rounds, _launches=launches,
               _stages=stages, _grid=GRID, _start=time.strftime('%F %T'), _others_before=others(), runs=[])
    res['_device'] = subprocess.run(['nvidia-smi', '--query-gpu=name,driver_version', '--format=csv,noheader'],
                                    capture_output=True, text=True).stdout.strip()
    lock = os.environ.get('GPU_LOCK')
    for r in range(rounds):
        order = FORMS[r % len(FORMS):] + FORMS[:r % len(FORMS)]
        for f in order:
            seed = r * 131 + FORMS.index(f)
            with (open(lock) if lock else contextlib.nullcontext()) as fh:
                if fh: fcntl.flock(fh, fcntl.LOCK_EX)
                try:
                    p = subprocess.run([sys.executable, __file__, 'child', f, str(launches), str(stages), str(seed)],
                                       capture_output=True, text=True, timeout=120)
                    if p.returncode == 0:
                        rec = json.loads(p.stdout.strip().splitlines()[-1]); rec.update(trap=0, hang=0)
                    else:
                        rec = dict(form=f, trap=1, hang=0, error=(p.stderr or p.stdout)[-1500:])
                except subprocess.TimeoutExpired:
                    rec = dict(form=f, trap=0, hang=1, error='child exceeded 120 s and was killed')
            rec['round'] = r; res['runs'].append(rec); print(json.dumps(rec), flush=True)
            Path(outp).write_text(json.dumps(res, indent=1))
    per = {}
    for f in FORMS:
        rs = [x for x in res['runs'] if x['form'] == f]
        per[f] = {k: sum(x.get(k, 0) for x in rs) for k in ('bad_warp_stages', 'aborts', 'cta_stages', 'poison_warp_stages')}
        per[f].update(traps=sum(x['trap'] for x in rs), hangs=sum(x['hang'] for x in rs))
    res.update(per_form=per, verdict=verdict(per), _end=time.strftime('%F %T'), _others_after=others())
    Path(outp).write_text(json.dumps(res, indent=1)); print(json.dumps(res['verdict'], indent=1))


if __name__ == '__main__':
    if sys.argv[1] == 'child':
        print(json.dumps(child(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))))
    else:
        a = sys.argv[2:]
        batch(a[0], int(a[1]) if len(a) > 1 else 10, int(a[2]) if len(a) > 2 else 20, int(a[3]) if len(a) > 3 else 4096)
