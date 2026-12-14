"""Run the vote/flag litmus (#1702). usage: run.py CUBIN LOCK|- OUT.json [--quick]. Needs torch and libcuda.

"wrong": thread-rounds with a wrong decision; "split_rounds": rounds in which two threads of a block decided differently.
A hazard form with neither is "not observed in N thread-rounds": no evidence, not a pass. A control must have neither."""
import sys,os,json,ctypes,fcntl,hashlib,random,threading,time
from pathlib import Path
import torch
cub,lock,out=sys.argv[1:4]; Q='--quick' in sys.argv; V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1'); rng=random.Random(1702)
TESTS='SAME_ROLE OTHER_ROLE WRONG_BAR OVERWRITE STALE PARTIAL BARE_VOTE P7_VOTE'.split()
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
fh=None if lock=='-' else open(lock)
if fh: fcntl.flock(fh,fcntl.LOCK_EX)
w=threading.Timer(300,lambda:(print('WATCHDOG: the device did not finish',flush=True),os._exit(9))); w.daemon=True; w.start()
t0=time.time(); torch.cuda.init(); torch.zeros(1,device='cuda'); mod=V(); ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load')
f=V(); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,b'vote_litmus'),'function'); B=2*torch.cuda.get_device_properties(0).multi_processor_count
def run(i,bad):
    tot=[0,0,0]
    for _ in range(3 if Q else 20):
        e=torch.zeros(3,dtype=torch.int32,device='cuda')
        vals=[ctypes.c_uint64(e.data_ptr())]+[ctypes.c_uint32(x) for x in (i,bad,50 if Q else 400,rng.getrandbits(30))]
        arr=(V*5)(*[ctypes.cast(ctypes.byref(v),V) for v in vals])
        ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (B,1,1,128,1,1,1536)],None,arr,None),'launch'); torch.cuda.synchronize()
        tot=[a+(b&0xffffffff) for a,b in zip(tot,e.tolist())]
    return dict(wrong=tot[0],split_rounds=tot[1],thread_rounds=tot[2])
R={'device':torch.cuda.get_device_name(0),'cubin_sha256':hashlib.sha256(Path(cub).read_bytes()).hexdigest(),'tests':{}}
for i,n in enumerate(TESTS):
    c,b=run(i,0),run(i,1); o='observed' if b['wrong'] or b['split_rounds'] else f"not observed in {b['thread_rounds']} thread-rounds"
    R['tests'][n]=dict(hazard=b,control=c,outcome=o,control_clean=not(c['wrong'] or c['split_rounds'])); print(n,R['tests'][n],flush=True)
    Path(out).write_text(json.dumps(R,indent=1)+'\n')
if fh: fcntl.flock(fh,fcntl.LOCK_UN)
print('seconds',round(time.time()-t0,1))
