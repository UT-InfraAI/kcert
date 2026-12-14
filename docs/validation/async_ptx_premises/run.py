"""Run the async PTX premise litmus. usage: run.py CUBIN LOCK|- OUT.json [--quick]. Needs torch (device memory) and libcuda."""
import sys,json,ctypes,fcntl,random,hashlib,math
from pathlib import Path
import torch
cub,lock,out=sys.argv[1:4]; Q='--quick' in sys.argv; V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1'); rng=random.Random(1649)
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
def func(n):
    f=V(); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,n.encode()),n); return f
def launch(f,grid,block,smem,*args):
    vals=[ctypes.c_uint64(a.data_ptr()) if torch.is_tensor(a) else a if isinstance(a,ctypes._SimpleCData) else ctypes.c_int32(a) if a<0 else ctypes.c_uint32(a) for a in args]
    arr=(V*len(vals))(*[ctypes.cast(ctypes.byref(v),V) for v in vals])
    ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (grid,1,1,block,1,1,smem)],None,arr,None),'launch'); torch.cuda.synchronize()
z=lambda n:torch.zeros(n,dtype=torch.int32,device='cuda')
def _open_lock(path):
    if path == '-':
        return None
    try:
        return open(path, 'a+')
    except PermissionError:
        return open(path, 'r')
fh=_open_lock(lock)
if fh: fcntl.flock(fh,fcntl.LOCK_EX)
torch.cuda.init(); z(1); mod=V(); ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load')
hop=torch.cuda.get_device_capability()[0]==9; sms=torch.cuda.get_device_properties(0).multi_processor_count
R={'device':torch.cuda.get_device_name(0),'cubin_sha256':hashlib.sha256(Path(cub).read_bytes()).hexdigest()}
print(R,flush=True)
# P1: ordering and release for arbitrary warp sets, two ids at once; P2: "bar.sync 0"; control: one warp skips.
f=func('bar_order'); G=sms*2
def order(form,cases):
    bad=gen=fired=0
    for _ in range(cases):
        W=rng.choice((4,8,12,12,16,32)); ws=list(range(W)); rng.shuffle(ws)
        a=rng.randint(2,W-1) if form!=1 else W; b=0 if form==1 else rng.choice([0]+list(range(2,W-a+1)))
        m0=sum(1<<w for w in ws[:a]); m1=sum(1<<w for w in ws[a:a+b]); i0,i1=rng.sample(range(16),2); e=z(2)
        launch(f,G,32*W,4*32*W,e,m0,m1,i0,i1,100 if Q else 400,rng.getrandbits(30),form)
        x,y=e.tolist(); bad+=x; gen+=y; fired+=x>0
    return dict(launches=cases,violations=bad,warp_generations=gen,launches_with_violations=fired)
n=20 if Q else 200
R['P1_order']=order(0,n); R['P2_bar0_full_block']=order(1,n); R['P1_control_one_warp_skips']=order(2,20)
f=func('bar_count'); c=[]
for W,k in ((4,1),(4,2),(8,2),(8,4),(12,4),(12,6),(16,8),(32,16),(12,12)):
    e=z(3); launch(f,G,32*W,128,e,k,100 if Q else 400,rng.getrandbits(30)); t=e.tolist()
    c.append(dict(warps=W,count=32*k,released_early=t[0],saw_exactly_count=t[1],releases=t[2]))
R['P1_count']=c
f=func('tids'); c=[]
for b in (128,384,32,1024):
    e,h=z(1),z(b); launch(f,1000,b,0,e,h,b); c.append(dict(block=b,bad=int(e),each_tid_once_per_block=bool((h==1000).all())))
R['P5_tids']=c
if hop:
    f=func('tma'); cu.cuTensorMapEncodeTiled.argtypes=[V,ctypes.c_int,ctypes.c_uint32,V,V,V,V,V]+[ctypes.c_int]*4
    res=dict(loads=0,by_rank={},by_elem={},oob=0,max_box_bytes=0,not_completed=0,bytes_left_over=0,data_mismatch=0,control_plus16_completed=0); bad=[]
    fmt={1:0,2:1,4:7,8:8} # U8,U16,F32,F64
    N=60 if Q else 600
    while res['loads']<N:
        rank=rng.randint(1,5); e=rng.choice((1,2,4,8))
        box=[rng.choice([x for x in range(16//math.gcd(16,e),257,16//e)])]+[rng.choice((1,2,3,5,8,16,17,64,256)) for _ in range(rank-1)]
        nb=e*math.prod(box)
        if nb>40000 or nb<32: continue
        dim=[b+rng.choice((0,1,7,16)) for b in box]; dim[0]=(dim[0]*e+15)//16*16//e
        if e*math.prod(dim)>2**26: continue
        st=[]; s=e*dim[0]
        for d in dim[1:]: st.append(s); s*=d
        co=[rng.randint(0,d-b) if rng.random()<.6 else rng.randint(-(b-1),d-1) for d,b in zip(dim,box)]
        co[0]=co[0]*e//16*16//e # the innermost start offset must be a multiple of 16 bytes: the device faults otherwise
        data=torch.randint(1,256,(s,),dtype=torch.uint8,device='cuda')
        buf=(ctypes.c_uint8*192)(); ad=(ctypes.addressof(buf)+63)//64*64
        A=lambda t,x:ctypes.cast((t*max(1,len(x)))(*x),V)
        ck(cu.cuTensorMapEncodeTiled(ad,fmt[e],rank,data.data_ptr(),A(ctypes.c_uint64,dim),A(ctypes.c_uint64,st),A(ctypes.c_uint32,box),A(ctypes.c_uint32,[1]*rank),0,0,0,0),f'encode {dim} {box} {e}')
        raw=torch.frombuffer(bytearray((ctypes.c_uint8*128).from_address(ad)),dtype=torch.uint8); hold=torch.zeros(256,dtype=torch.uint8,device='cuda'); o=(-hold.data_ptr())%64; hold[o:o+128]=raw.cuda(); m=hold[o:o+128]
        ot=z(4); img=torch.zeros(nb//4,dtype=torch.int32,device='cuda'); launch(f,1,1,nb+256,ot,img,m,rank,nb,*(co+[0]*(5-rank)),3)
        # expected image: the box, zero outside the tensor
        src=data.view(*reversed(dim),e); exp=torch.zeros(*reversed(box),e,dtype=torch.uint8,device='cuda'); S=[];T=[]
        for c0,b,d in zip(reversed(co),reversed(box),reversed(dim)):
            lo,hi=max(c0,0),min(c0+b,d); S.append(slice(lo,hi)); T.append(slice(lo-c0,hi-c0))
        exp[tuple(T)]=src[tuple(S)]
        t=ot.tolist(); same=torch.equal(exp.reshape(-1),img.view(torch.uint8)); isoob=any(c0<0 or c0+b>d for c0,b,d in zip(co,box,dim))
        res['loads']+=1; res['oob']+=isoob; res['by_rank'][rank]=res['by_rank'].get(rank,0)+1; res['by_elem'][e]=res['by_elem'].get(e,0)+1; res['max_box_bytes']=max(res['max_box_bytes'],nb)
        res['not_completed']+=t[0]!=1; res['bytes_left_over']+=t[1]!=1; res['data_mismatch']+=not same; res['control_plus16_completed']+=t[2]
        if t!=[1,1,0,0] or not same: bad.append(dict(rank=rank,elem=e,box=box,dim=dim,co=co,out=t,same=same))
    res['unexpected']=bad[:10]; R['P4_tma_box_bytes']=res
    f=func('wdesc'); r=dict(launches=0,wrong_A=0,wrong_B=0,control_shift16=0,control_shift16_detected=0,control_next_slot=0,control_next_slot_detected=0); ex=[]
    for off in (0,16,128,1040):
        for slot in (2048,2064,4096,5120):
            for which in (0,1):
                slots=min(14,(46000-2048-off)//slot)
                for s in range(slots):
                    def read(shift):
                        o=torch.zeros(512,dtype=torch.float32,device='cuda'); launch(f,1,128,2048+off+slots*slot,o,off,slot,slots,s,which,shift)
                        return sorted(set(o.tolist())) # rows are identified by their values
                    v=read(0); want=[8.*(1+64*s+i) for i in range(64 if which==0 else 8)]
                    r['launches']+=1; r['wrong_A' if which==0 else 'wrong_B']+=v!=want
                    if v!=want and len(ex)<4: ex.append(dict(off=off,slot=slot,s=s,which=which,got=v[:12],want=want[:12]))
                    if s+1<slots: # controls: 16 bytes too far, and the next slot
                        for n,d in (('control_shift16',1),('control_next_slot',slot//16)): r[n]+=1; r[n+'_detected']+=read(d)!=want
    r['examples']=ex; R['P3b_descriptor_start']=r
    # last, because it can kill the CUDA context: expect 16 bytes fewer than the last box
    try: ot=z(4); launch(func('tma'),1,1,nb+256,ot,img,m,rank,nb,*(co+[0]*(5-rank)),4); res['control_minus16']='clean' if ot[3].item() else 'mbarrier not clean'
    except RuntimeError as x: res['control_minus16']='trapped: '+str(x).splitlines()[0]
if fh: fcntl.flock(fh,fcntl.LOCK_UN)
Path(out).write_text(json.dumps(R,indent=1)); print(json.dumps(R,indent=1))
