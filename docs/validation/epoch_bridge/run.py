"""Run the epoch-bridge litmus (#1703). usage: run.py CUBIN LOCK|- OUT.json [--quick] [--faulting NAME]. Needs torch and libcuda.

Runs every test of the device in both forms. "wrong" counts thread-rounds with a wrong word, "timeouts" polls that ran out of
budget. A hazard form with neither is "not observed in N thread-rounds": no evidence, not a pass. A control must have neither.
--faulting runs one test that is expected to trap or hang, alone; use one process per test and an outer timeout."""
import sys,os,json,ctypes,fcntl,hashlib,random,threading,time
from pathlib import Path
import torch
cub,lock,out=sys.argv[1:4]; Q='--quick' in sys.argv; F=sys.argv[sys.argv.index('--faulting')+1] if '--faulting' in sys.argv else None
V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1'); rng=random.Random(1703)
SYNC='RAW WAW WAR CP_READ CP_WRITE CP_CP CP_WAR CP_WAW UNINIT BAR_COUNT BAR_REUSE ROLE_STORE ROLE_CP'.split()
ASYNC='TMA_READ TMA_WRITE TMA_WAR TMA_TMA WG_WRITE WG_TMA WG_FENCE WG_RACE WG_TMA_READ BULK_FENCE BULK_RACE BULK_WRITE BULK_TMA_READ OVER_ARRIVE REINIT ROLE_ELECT WG_REG_FENCE WG_REG_READ DOUBLE_ARRIVE OLD_PARITY_ALL OLD_PARITY_ONE'.split()
FAULT='MB_NOINIT MB_RACE TMA_NO_EXPECT MB_ZERO'.split()
ID={n:i for i,n in enumerate(SYNC)}|{n:32+i for i,n in enumerate(ASYNC)}|{n:64+i for i,n in enumerate(FAULT)}
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
def launch(name,grid,block,smem,*args):
    f=V(); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,name.encode()),name)
    vals=[ctypes.c_uint64(a.data_ptr()) if torch.is_tensor(a) else ctypes.c_uint32(a) for a in args]
    arr=(V*len(vals))(*[ctypes.cast(ctypes.byref(v),V) for v in vals])
    ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (grid,1,1,block,1,1,smem)],None,arr,None),'launch'); torch.cuda.synchronize()
fh=None if lock=='-' else open(lock)
if fh: fcntl.flock(fh,fcntl.LOCK_EX)
w=threading.Timer(60 if F else 420,lambda:(print('WATCHDOG: the device did not finish',flush=True),os._exit(9))); w.daemon=True; w.start() # ends a hung launch
t0=time.time(); torch.cuda.init(); z=lambda n:torch.zeros(n,dtype=torch.int32,device='cuda'); z(1)
mod=V(); ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load')
hop=torch.cuda.get_device_capability()[0]==9; sms=torch.cuda.get_device_properties(0).multi_processor_count
chunks=1<<17; G=(1+(torch.arange(chunks,device='cuda')&1023)).float().repeat_interleave(512) # 256 MB
O=torch.zeros(512*2*sms,device='cuda')
R={'device':torch.cuda.get_device_name(0),'cubin_sha256':hashlib.sha256(Path(cub).read_bytes()).hexdigest(),'tests':{}}
def run(n,bad):
    e=z(3); i=ID[n]; B=2*sms; L=1 if F else 3 if Q else 20; rounds=1 if F else 50 if Q else 400
    for _ in range(L*(20 if n.startswith('BAR_') else 1)):
        s=rng.getrandbits(30)
        if n.startswith('BAR_'): launch('bar_litmus',64*B,128,512,e,i,bad,s)
        elif i<32: launch('sync_litmus',B,128,1024,e,G,chunks,i,bad,rounds,s)
        elif n.startswith('WG_REG'): launch(f'{n}_{bad}',B,128,4352,e,rounds)
        else: launch('async_litmus',1 if F else B,256,4352,e,G,chunks,O,i,bad,rounds,s)
    w,t,k=[x&0xffffffff for x in e.tolist()]
    return dict(wrong=w,timeouts=t,thread_rounds=k)
for n in [F] if F else SYNC+(ASYNC if hop else []):
    c=run(n,0); R['tests'][n]=dict(control=c); Path(out).write_text(json.dumps(R,indent=1))
    try: b=run(n,1)
    except RuntimeError as x: b=dict(error=str(x).splitlines()[0])
    o='trapped' if 'error' in b else 'observed' if b['wrong'] or b['timeouts'] else f"not observed in {b['thread_rounds']} thread-rounds"
    R['tests'][n]=dict(hazard=b,control=c,outcome=o,control_clean=not(c['wrong'] or c['timeouts']))
    print(n,R['tests'][n],flush=True); Path(out).write_text(json.dumps(R,indent=1))
    if 'error' in b: break # the CUDA context is gone
if fh: fcntl.flock(fh,fcntl.LOCK_UN)
print('seconds',round(time.time()-t0,1))
