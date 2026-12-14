"""LITMUS v3 runner (#1702 Part 2; user review Q3 (b)). GH200 only, CUDA driver API via ctypes; no torch or repo needed.

  python run_v3.py child FORM LAUNCHES_SCALE SEED   -> one JSON line (counters summed over the form's launches)
  python run_v3.py batch OUT.json [ROUNDS] [LAUNCHES_SCALE]
  python run_v3.py list                             -> the form table

batch runs ROUNDS rounds; each round runs every form once, in rotating order, as a separate child process with a
120 s timeout (a trap kills only that child's context; a hang is killed and recorded). GPU_LOCK (path) is flocked
around each child only; GPU_UUID filters the others() record. LAUNCHES_SCALE (default 1.0) scales every form's
launch count (minimum 1). Every in-kernel wait is bounded (see litmus_v3.cu).
"""
import sys, os, json, ctypes, fcntl, subprocess, time, contextlib, hashlib, struct
from pathlib import Path

D = Path(__file__).resolve().parent
V3 = D / 'litmus_v3.cubin'
ST = D / 'store_war.cubin'          # built here from ../litmus-store/store_war.cu, unchanged
G264 = 264                          # 132 2-CTA clusters (or 264 CTAs) on a 132-SM GH200

# name: (cubin, kernel, grid, stages, launches, launch, smem, family)
#   launch: 'plain' = cuLaunchKernel (compile-time __cluster_dims__ if any); ('ex', n) = cuLaunchKernelEx, cluster dim n
F = {}
def form(name, cubin, kernel, grid=G264, stages=4096, launches=20, launch='plain', smem=65536, family=''):
    F[name] = dict(cubin=cubin, kernel=kernel, grid=grid, stages=stages, launches=launches, launch=launch, smem=smem,
                   family=family)
for k in ['clean_cta_wgmma', 'clean_cluster_wgmma', 'clean_cta_lds_fenced', 'clean_cluster_lds_fenced',
          'hazard_early_arrive', 'diag_wg_arrive_before_slot', 'hazard_wg_arrive_before_issue', 'hazard_wg_arrive_first',
          'hazard_lds_unfenced', 'hazard_no_warpsync']:
    form(k, V3, k, family='H5')
for k in ['grefill_lds', 'grefill_arrive_first', 'sts_tma', 'sts_tma_fenced', 'sts_tma_late']:
    form(k, ST, k, smem=32896, family='STORE')
for k in ['onecta_lds_then_store_pre', 'onecta_lds_then_store_pre_relaxed']:
    form(k, V3, k, family='GREFILL_PRE')
for k in ['mctx_clean', 'mctx_hazard']:
    form(k, V3, k, family='MC_TX')
for k in ['init_clean', 'init_hazard']:
    form(k, V3, k, family='CLUSTER_INIT')
for k in ['exit_clean', 'exit_hazard']:
    form(k, V3, k, grid=4 * G264, stages=512, family='CLUSTER_EXIT')
form('h0_correct_ex', V3, 'h0_unguarded', stages=256, launches=3, launch=('ex', 2), family='H0')
form('h0_nocluster', V3, 'h0_unguarded', stages=256, launches=3, family='H0')
form('h0_nocluster_guarded', V3, 'h0_guarded', stages=256, launches=3, family='H0')
form('h0_dim4', V3, 'h0_unguarded', stages=256, launches=3, launch=('ex', 4), family='H0')
form('h0_dim4_guarded', V3, 'h0_guarded', stages=256, launches=3, launch=('ex', 4), family='H0')
form('h0_wrongdim', V3, 'clean_cta_lds_fenced', stages=256, launches=3, launch=('ex', 1), family='H0')
FORMS = list(F)
KEYS = ('bad_warp_stages', 'aborts', 'cta_stages', 'wgmma_mismatch', 'bad_rank0', 'bad_rank1', 'h0_detected',
        'poison_warp_stages')


class LaunchAttr(ctypes.Structure):
    _fields_ = [('id', ctypes.c_int), ('pad', ctypes.c_char * 4), ('x', ctypes.c_uint), ('y', ctypes.c_uint),
                ('z', ctypes.c_uint), ('rest', ctypes.c_char * 52)]


class LaunchConfig(ctypes.Structure):
    _fields_ = [('gx', ctypes.c_uint), ('gy', ctypes.c_uint), ('gz', ctypes.c_uint), ('bx', ctypes.c_uint),
                ('by', ctypes.c_uint), ('bz', ctypes.c_uint), ('smem', ctypes.c_uint), ('stream', ctypes.c_void_p),
                ('attrs', ctypes.POINTER(LaunchAttr)), ('nattrs', ctypes.c_uint)]


def child(name, scale, seed):
    c = F[name]; launches = max(1, int(round(c['launches'] * scale)))
    cu = ctypes.CDLL('libcuda.so.1'); Vp = ctypes.c_void_p; U64 = ctypes.c_uint64

    def err(r):
        s = ctypes.c_char_p(); cu.cuGetErrorName(r, ctypes.byref(s)); return f'{r} {s.value.decode() if s.value else ""}'

    def ck(r, what):
        if r != 0: raise RuntimeError(f'{what}: {err(r)}')
    cu.cuLaunchKernel.argtypes = [Vp, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
                                  ctypes.c_uint, ctypes.c_uint, Vp, Vp, Vp]
    cu.cuLaunchKernelEx.argtypes = [ctypes.POINTER(LaunchConfig), Vp, Vp, Vp]
    cu.cuFuncSetAttribute.argtypes = [Vp, ctypes.c_int, ctypes.c_int]
    cu.cuMemcpyHtoD_v2.argtypes = [U64, Vp, ctypes.c_size_t]
    cu.cuMemcpyDtoH_v2.argtypes = [Vp, U64, ctypes.c_size_t]
    cu.cuMemsetD32_v2.argtypes = [U64, ctypes.c_uint, ctypes.c_size_t]
    ck(cu.cuInit(0), 'init'); dev = ctypes.c_int(); ck(cu.cuDeviceGet(ctypes.byref(dev), 0), 'dev')
    ctx = Vp(); ck(cu.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev), 'ctx'); ck(cu.cuCtxSetCurrent(ctx), 'cur')
    mod = Vp(); ck(cu.cuModuleLoad(ctypes.byref(mod), str(c['cubin']).encode()), 'module')
    fn = Vp(); ck(cu.cuModuleGetFunction(ctypes.byref(fn), mod, c['kernel'].encode()), 'function')
    ck(cu.cuFuncSetAttribute(fn, 8, c['smem']), 'max dynamic smem')       # CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES
    nout = 4 if c['cubin'] == ST else 9
    a = U64(); ones = U64(); out = U64()
    ck(cu.cuMemAlloc_v2(ctypes.byref(a), 4 * 16384), 'alloc a')
    ck(cu.cuMemAlloc_v2(ctypes.byref(ones), 8192), 'alloc ones')
    ck(cu.cuMemAlloc_v2(ctypes.byref(out), 4 * 16), 'alloc out')
    ha = b''.join(struct.pack('<4096f', *([float(t + 1)] * 4096)) for t in range(4))     # tile t: every word t + 1
    ck(cu.cuMemcpyHtoD_v2(a.value, ha, len(ha)), 'h2d a')
    ho = struct.pack('<2048f', *([1.0] * 2048)); ck(cu.cuMemcpyHtoD_v2(ones.value, ho, len(ho)), 'h2d ones')
    tot = [0] * nout; t0 = time.time(); rejected = None
    for i in range(launches):
        ck(cu.cuMemsetD32_v2(out.value, 0, 16), 'zero out')
        pa, pb, po = ctypes.c_uint64(a.value), ctypes.c_uint64(ones.value), ctypes.c_uint64(out.value)
        ps, pz = ctypes.c_int(c['stages']), ctypes.c_uint32((seed * 1000003 + i * 7919) & 0x7fffffff)
        if c['cubin'] == ST:   # store_war.cu signature: (a, out, stages, seed)
            args = (Vp * 4)(*[ctypes.cast(ctypes.byref(x), Vp) for x in (pa, po, ps, pz)])
        else:
            args = (Vp * 5)(*[ctypes.cast(ctypes.byref(x), Vp) for x in (pa, pb, po, ps, pz)])
        if c['launch'] == 'plain':
            r = cu.cuLaunchKernel(fn, c['grid'], 1, 1, 256, 1, 1, c['smem'], None, args, None)
        else:
            at = LaunchAttr(); at.id = 4; at.x, at.y, at.z = c['launch'][1], 1, 1    # CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION
            cfg = LaunchConfig(c['grid'], 1, 1, 256, 1, 1, c['smem'], None, ctypes.pointer(at), 1)
            r = cu.cuLaunchKernelEx(ctypes.byref(cfg), fn, args, None)
        if r != 0:              # refused at launch: an observation (nothing ran)
            rejected = f'launch: {err(r)}'; break
        ck(cu.cuCtxSynchronize(), 'sync')
        h = (ctypes.c_uint * nout)(); ck(cu.cuMemcpyDtoH_v2(h, out.value, 4 * nout), 'd2h')
        tot = [x + y for x, y in zip(tot, h)]
    if nout == 4: tot = tot[:3] + [0, 0, 0, 0, tot[3]]                     # store_war: out[3] = POISON warp-stages
    rec = dict(form=name, kernel=c['kernel'], launches=launches, stages_per_cta=c['stages'], grid=c['grid'],
               launch=c['launch'], seconds=round(time.time() - t0, 3), **dict(zip(KEYS, tot[:8])))
    rec['rejected'] = 1 if rejected else 0
    if rejected: rec['error'] = rejected
    return rec


def others():
    q = subprocess.run(['nvidia-smi', '--query-compute-apps=gpu_uuid,pid,used_memory', '--format=csv,noheader'],
                       capture_output=True, text=True).stdout
    return [l for l in q.splitlines() if l.strip() and os.environ.get('GPU_UUID', '') in l]


def verdict(per):
    """Diagnostic only. 'fired' = any observation (bad words, POISON, aborted waits, trap, hang)."""
    def fired(f):
        p = per[f]; return any(p[k] > 0 for k in ('bad_warp_stages', 'poison_warp_stages', 'aborts', 'traps', 'hangs'))
    def clean(f):
        p = per[f]; return not fired(f) and p['rejected'] == 0 and p['wgmma_mismatch'] == 0
    hz = ['hazard_early_arrive', 'hazard_no_warpsync', 'hazard_lds_unfenced']
    cl = ['clean_cta_wgmma', 'clean_cluster_wgmma', 'clean_cta_lds_fenced', 'clean_cluster_lds_fenced']
    enough = min(per[f]['cta_stages'] for f in cl) >= max(per[f]['cta_stages'] for f in hz)
    v = dict(fired={f: fired(f) for f in FORMS})
    v['H5_evidence_rule'] = ('evidence' if all(fired(f) for f in hz) and all(clean(f) for f in cl) and enough
                             else 'not evidence')
    lds = all(clean(f) for f in cl[2:]) and fired('hazard_lds_unfenced') and fired('hazard_no_warpsync')
    v['H5_lds_arm'] = 'clean 0, both hazards fired' if lds else 'see per_form'
    if not all(clean(f) for f in cl[:2]): v['H5_wgmma_arm'] = 'clean wgmma form failed: see per_form'
    elif fired('hazard_early_arrive'): v['H5_wgmma_arm'] = 'clean 0, early-arrive hazard fired'
    elif fired('hazard_wg_arrive_before_issue') or fired('hazard_wg_arrive_first'):
        v['H5_wgmma_arm'] = 'checker shown (arrive-before-issue/arrive-first fired); early-arrive detection unshown'
    else: v['H5_wgmma_arm'] = 'detection unshown (no wgmma hazard fired)'
    for fam, c, h in [('MC_TX', 'mctx_clean', 'mctx_hazard'), ('CLUSTER_INIT', 'init_clean', 'init_hazard'),
                      ('CLUSTER_EXIT', 'exit_clean', 'exit_hazard'), ('STS_TMA', 'sts_tma_fenced', 'sts_tma'),
                      ('GREFILL', 'grefill_lds', 'grefill_arrive_first'),
                      ('GREFILL_PRE', 'onecta_lds_then_store_pre', 'onecta_lds_then_store_pre_relaxed')]:
        v[fam] = dict(clean_ok=clean(c), hazard_fired=fired(h))
    v['STS_TMA']['late_control_fired'] = fired('sts_tma_late')
    n = lambda f: per[f]['launches_total'] * F[f]['grid']
    v['H0'] = dict(correct_ex_ok=clean('h0_correct_ex'),
                   nocluster_failed=fired('h0_nocluster') or per['h0_nocluster']['rejected'] > 0,
                   dim4_failed=fired('h0_dim4') or per['h0_dim4']['rejected'] > 0,
                   nocluster_guard_detects_all=per['h0_nocluster_guarded']['h0_detected'] == n('h0_nocluster_guarded'),
                   dim4_guard_detects_all=per['h0_dim4_guarded']['h0_detected'] == n('h0_dim4_guarded'),
                   wrongdim_rejected_or_failed=per['h0_wrongdim']['rejected'] > 0 or fired('h0_wrongdim'))
    v['note'] = 'Diagnostic only. See README.md for which result counts as evidence for which premise.'
    return v


def batch(outp, rounds, scale):
    res = dict(_cubin_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (V3, ST)}, _rounds=rounds,
               _scale=scale, _forms={k: {**F[k], 'cubin': F[k]['cubin'].name} for k in FORMS},
               _start=time.strftime('%F %T'), _others_before=others(), runs=[])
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
                    p = subprocess.run([sys.executable, __file__, 'child', f, str(scale), str(seed)],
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
        per[f] = {k: sum(x.get(k, 0) for x in rs) for k in KEYS + ('rejected',)}
        per[f].update(traps=sum(x['trap'] for x in rs), hangs=sum(x['hang'] for x in rs),
                      launches_total=sum(x.get('launches', 0) for x in rs),
                      errors=sorted({x['error'][-200:] for x in rs if 'error' in x}))
    res.update(per_form=per, verdict=verdict(per), _end=time.strftime('%F %T'), _others_after=others())
    Path(outp).write_text(json.dumps(res, indent=1)); print(json.dumps(res['verdict'], indent=1))


if __name__ == '__main__':
    if sys.argv[1] == 'child':
        print(json.dumps(child(sys.argv[2], float(sys.argv[3]), int(sys.argv[4]))))
    elif sys.argv[1] == 'list':
        for k in FORMS: print(k, {**F[k], 'cubin': F[k]['cubin'].name})
    else:
        a = sys.argv[2:]
        batch(a[0], int(a[1]) if len(a) > 1 else 10, float(a[2]) if len(a) > 2 else 1.0)
