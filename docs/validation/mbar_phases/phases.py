"""usage: phases.py CUBIN TEST control|hazard OUT.json. One form of one test in this process. Needs torch and libcuda.
OUT.json says "running" with the launch number before each launch, so a trap or a hang leaves a record of where it happened."""
import sys,os,json,ctypes,hashlib,random,threading,time
from pathlib import Path
import torch
cub,name,form,out=sys.argv[1:5]; i='LEAD_TX STAGE_RING CONVERTER LEAD_WAIT RING_OVER_TX'.split().index(name); bad=['control','hazard'].index(form)
R=dict(test=name,form=form,cubin_sha256=hashlib.sha256(Path(cub).read_bytes()).hexdigest(),status='setup')
def put(**k): R.update(k); Path(out).write_text(json.dumps(R,indent=1))
def hung(): put(status='watchdog'); print(name,form,'WATCHDOG',flush=True); os._exit(9)
t=threading.Timer(90,hung); t.daemon=True; t.start()
V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1'); rng=random.Random(1697+i)
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
put(); torch.cuda.init(); torch.zeros(1,device='cuda'); mod=V(); f=V()
ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load'); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,b'phases'),'function')
B=2*torch.cuda.get_device_properties(0).multi_processor_count; chunks=1<<17
G=(1+(torch.arange(chunks,device='cuda')&1023)).float().repeat_interleave(512); e=torch.zeros(3,dtype=torch.int32,device='cuda'); torch.cuda.synchronize()
R['device']=torch.cuda.get_device_name(0); t0=time.time()
try:
    for k in range(400 if i==3 else 4 if bad else 40):
        put(status='running',launch=k)
        a=[ctypes.c_uint64(e.data_ptr()),ctypes.c_uint64(G.data_ptr())]+[ctypes.c_uint32(x) for x in (chunks,i,bad,600,rng.getrandbits(30))]
        ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (B,1,1,256,1,1,128+6*2048)],None,(V*7)(*[ctypes.cast(ctypes.byref(x),V) for x in a]),None),'launch'); torch.cuda.synchronize()
    w,l,n=[x&0xffffffff for x in e.tolist()]; put(status='done',wrong=w,timeouts=l,thread_chunks=n,seconds=round(time.time()-t0,2))
except RuntimeError as x: put(status='trapped',error=str(x).splitlines()[0])
ok=R['status']=='done' and not R['wrong'] and not R['timeouts']
put(verdict=('clean' if ok else 'FAILED') if not bad else ('not observed' if ok else 'observed')); print(json.dumps(R),flush=True); os._exit(0 if bad or ok else 1)
