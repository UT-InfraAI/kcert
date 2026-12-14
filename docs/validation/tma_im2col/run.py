"""TMA im2col litmus (#1648). usage: run.py CUBIN LOCK|- OUT.json [--cases N] [--start I] [--minus16] | run.py --self-check

Tests tma_im2col_conformance (spec/target/TmaIm2col.v, i2_*) and tma_im2col5_conformance (TmaIm2col5.v, i5_*) as stated:
- completion: expect_tx(128*pixels) completes and leaves no byte over; control: expect_tx(128*pixels+16) never completes;
- placement: word (i,c) at wg_xor_swizzle 3 (dst+128i+4c) is i2_value / i5_value, +0 outside the tensor.
Cases: production geometries first, then random maps and loads over the whole domain of i2_map_validb / i2_load_validb
(corners -16..15, offsets 0..15, 1..256 pixels, any base pixel of the box, any 1024-byte page up to the shared memory
limit). "strided" cases (element strides above 1, used by contraction.strided_leaf conv_nhwc_splitk) are OUTSIDE both
premises: a diagnostic against the natural generalisation the printer relies on.
Detection: `wrong_model` counts loads whose device image differs from five wrong models (must be > 0 for each).
Case I is drawn from seed (1648, I), so a run that traps at case I resumes with --start I+1. Exit 3 means a trap."""
import sys,json,ctypes,fcntl,hashlib,random,threading,time,os
from pathlib import Path
import torch
PAGES=216 # 221184 bytes of pages; shared memory limit 232448
# name, rank, (C,W,H,D,N), lower (w,h,d), upper (w,h,d), pixels, strides (w,h,d)
def conv(name,C,W,H,N,K,P,px=256,DH=1,D=1,s=1): # K=(kw,kh[,kd]), P=(pw,ph[,pd]); corners as WgmmaConvPrinter sets them
    r=3+len(K)-1; K=tuple(K)+(1,)*(3-len(K)); P=tuple(P)+(0,)*(3-len(P)); dl=(1,DH,1)
    return name,r,(C,W,H,D,N),tuple(-p for p in P),tuple(p-(k-1)*d for p,k,d in zip(P,K,dl)),px,(s,s,1),tuple((k-1)*d for k,d in zip(K,dl))
PROD=[conv('k3p0',64,126,126,8,(3,3),(0,0)),conv('k3p1',128,56,56,16,(3,3),(1,1)),conv('k5x7-dil2',64,48,40,4,(7,5),(0,0),DH=2),conv('pad4x2',64,33,17,8,(5,3),(4,2)),
 conv('k7p3',32,224,224,4,(7,7),(3,3)),conv('k1',256,14,14,32,(1,1),(0,0)),conv('k16p15',32,40,40,3,(16,16),(15,15)),conv('splitk64-k3p1',512,7,7,64,(3,3),(1,1),px=64),
 conv('splitk64-k1',1024,14,14,16,(1,1),(0,0),px=64),conv('splitk64-k3p1-wide',64,56,56,64,(3,3),(1,1),px=64),
 ('folded-corner0',4,(64,128,128,1,8),(0,0,0),(0,0,0),256,(1,1,1),(1,1,0)),('compact-corner0',5,(32,32,32,32,4),(0,0,0),(0,0,0),256,(1,1,1),(2,2,2)),
 conv('l2-77-k5p4',64,16,16,4,(5,5,5),(4,4,4),D=8),conv('3d-k3p0',64,32,32,2,(3,3,3),(0,0,0),D=16),conv('3d-k3p1',32,32,32,4,(3,3,3),(1,1,1),D=16),conv('3d-k7p3',32,20,18,2,(7,7,7),(3,3,3),D=12)]
STR=[conv(f'strided-s{s}-k{k}-c{C}-w{W}',C,W,W,N,(k,k),(p,p),px=64,s=s) for s,k,p,C,W,N in
 ((2,3,1,128,56,16),(2,3,1,256,28,16),(2,3,1,512,14,32),(2,1,0,64,56,16),(2,1,0,256,28,32),(2,1,0,32,57,4),(2,7,3,32,224,2),(2,7,3,64,113,2),(2,3,0,64,55,4),(3,3,1,64,50,4),(4,4,0,96,224,1),(8,8,0,32,130,2),(7,9,4,32,61,3))]
box=lambda m:[(e+u-l-1)//s+1 for e,u,l,s in zip(m[2][1:4],m[4],m[3],m[6])] # stride 1: extent+upper-lower
def random_map(r):
    rank=r.choice((4,5)); ex=lambda hi:r.choice((1,2,3,r.randint(1,hi),r.randint(1,hi)))
    while 1:
        C=32*r.choice((1,1,2,3,4,8)); e=[ex(60),ex(60),ex(20) if rank==5 else 1]; N=ex(6); l=[r.choice((-16,15,0,r.randint(-16,15))) for _ in e]; u=[r.choice((-16,15,0,r.randint(-16,15))) for _ in e]
        if rank==4: l[2]=u[2]=0
        m=('random',rank,(C,*e,N),tuple(l),tuple(u),r.choice((256,256,64,128,1,255,r.randint(1,256))),(1,1,1),(15,15,15 if rank==5 else 0))
        if min(box(m))>0 and C*e[0]*e[1]*e[2]*N<=2**24: return m
def loads(m,r,n):
    B=box(m); vol=B[0]*B[1]*B[2]; N=m[2][4]; P=m[5]; tot=N*vol; out=[]
    while len(out)<n:
        L=r.choice((0,B[0]-1,vol-1,vol-P//2,vol,tot-1,tot-P,tot-P//3,r.randrange(tot),r.randrange(tot),r.randrange(tot)))
        if not 0<=L<tot: continue
        q=[L%B[0],L//B[0]%B[1],L//(B[0]*B[1])%B[2]]; o=[r.choice((0,h,r.randint(0,h))) for h in m[7]]
        out.append([32*r.randrange(m[2][0]//32)]+[l+s*v for l,s,v in zip(m[3],m[6],q)]+[L//vol]+o+[r.choice((0,1,2,3,PAGES-(P*128+1023)//1024,r.randint(0,PAGES-(P*128+1023)//1024)))])
    return out
def image(m,L,mode=''):
    """i2_value / i5_value of every word, [loads, pixels, 32] in shared-memory order; word of element e is e+1"""
    C,W,H,Dp,N=m[2]; B=box(m); P=m[5]; L=L.long(); col=lambda j:L[:,j,None]; i=torch.arange(P,device=L.device)[None]; vol=B[0]*B[1]*B[2]
    q=[(col(1+j)-m[3][j])//m[6][j] for j in range(3)]; lin=((col(4)*B[2]+q[2])*B[1]+q[1])*B[0]+q[0]+i
    if mode=='wrap_in_image': lin=col(4)*vol+lin%vol
    n=lin//vol; w=m[3][0]+m[6][0]*(lin%B[0]); h=m[3][1]+m[6][1]*(lin//B[0]%B[1]); d=m[3][2]+m[6][2]*(lin//(B[0]*B[1])%B[2])
    if mode=='h_first': h=m[3][1]+m[6][1]*(lin%B[1]); w=m[3][0]+m[6][0]*(lin//B[1]%B[0])
    if mode!='no_offsets': w,h,d=w+col(5),h+col(6),d+col(7)
    ins=(n<N)&(d>=0)&(d<Dp)&(h>=0)&(h<H)&(w>=0)&(w<W)
    if mode=='clamped': ins=n<N; w,h,d=w.clamp(0,W-1),h.clamp(0,H-1),d.clamp(0,Dp-1)
    e=((((n*Dp+d)*H+h)*W+w)*C+col(0))[...,None]+torch.arange(32,device=L.device)+1; v=torch.where(ins[...,None],e,0)
    if mode=='linear': return v
    c=torch.arange(32,device=L.device)[None]; src=c^((i[0,:,None]%8)*4) # wg_xor_swizzle 3: 16-byte chunk XOR (row mod 8)
    return torch.gather(v,2,src[None].expand(len(L),P,32))
MODES='linear wrap_in_image h_first no_offsets clamped'.split()
def self_check():
    """image() against expected() of the older probes, which was written separately"""
    sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'test/native')); import check_h100_tma_im2col as A,check_h100_tma_im2col5 as B; n=0
    for X in (A,B):
        for case in X.CASES:
            g=X.geometry(case); x=X.tensor_words(g); r4=X is A
            m=(g['name'],4 if r4 else 5,(g['C'],g['W'],g['H'],1 if r4 else g['D'],g['N']),(g['lw'],g['lh'],0 if r4 else g['ld']),(g['uw'],g['uh'],0 if r4 else g['ud']),g['P'],(1,1,1),0)
            for l,ld in X.loads_of(g)[::7]:
                f=[ld[0],ld[1],ld[2],0,ld[3],ld[4],ld[5],0,ld[6]] if r4 else [*ld[:8],ld[8]]
                assert image(m,torch.tensor([f]))[0].flatten().tolist()==X.expected(g,x,l,ld),(case,ld); n+=1
    r=random.Random(5)
    for m in [*PROD,*STR,*(random_map(r) for _ in range(2000))]:
        assert all(-16<=v<=15 for v in m[3]+m[4]) and min(box(m))>0,m
        for c,w,h,d,nn,*o,pg in loads(m,r,8): assert 0<=c<=m[2][0]-32 and 0<=nn<m[2][4] and all(l<=v<e+u for v,l,e,u in zip((w,h,d),m[3],m[2][1:4],m[4])) and all(0<=v<=15 for v in o) and 0<=pg and 1024*pg+128*m[5]<=1024*PAGES
    print('self-check passed:',n,'loads agree with the older probes; every generated map and load is in the premise domain')
if sys.argv[1]=='--self-check': self_check(); sys.exit()
cub,lock,out=sys.argv[1:4]; opt=lambda n,d:int(sys.argv[sys.argv.index(n)+1]) if n in sys.argv else d
NC,START=opt('--cases',1500),opt('--start',0); V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1')
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
fh=None if lock=='-' else open(lock)
if fh: fcntl.flock(fh,fcntl.LOCK_EX)
w=threading.Timer(300,lambda:(print('WATCHDOG: more than 300 s',flush=True),os._exit(9))); w.daemon=True; w.start()
t0=time.time(); torch.cuda.init(); torch.zeros(1,device='cuda'); mod=V(); ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load'); f=V(); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,b'im2col'),'im2col'); ck(cu.cuFuncSetAttribute(f,8,1024*(PAGES+1)+64),'shared memory size') # MAX_DYNAMIC_SHARED_SIZE_BYTES
cu.cuTensorMapEncodeIm2col.argtypes=[V,ctypes.c_int,ctypes.c_uint32,V,V,V,V,V,ctypes.c_uint32,ctypes.c_uint32,V]+[ctypes.c_int]*4
X=torch.arange(1,2**28+1,dtype=torch.int32,device='cuda') # element e holds e+1; packed tensors of every case start here
def encode(m):
    rk=m[1]; C,W,H,Dp,N=m[2]; dims=[C,W,H,N] if rk==4 else [C,W,H,Dp,N]; st=[4]; A=lambda t,x:ctypes.cast((t*len(x))(*x),V)
    for d in dims: st.append(st[-1]*d)
    es=[1,m[6][0],m[6][1]]+([m[6][2]] if rk==5 else [])+[1]; buf=(ctypes.c_uint8*192)(); ad=(ctypes.addressof(buf)+63)//64*64; assert st[-1]<=4*X.numel()
    rc=cu.cuTensorMapEncodeIm2col(ad,7,rk,X.data_ptr(),A(ctypes.c_uint64,dims),A(ctypes.c_uint64,st[1:-1]),A(ctypes.c_int,m[3][:rk-2]),A(ctypes.c_int,m[4][:rk-2]),32,m[5],A(ctypes.c_uint32,es),0,3,2,0) # FLOAT32; SWIZZLE_128B, L2_128B, fill none
    if rc: return rc,None
    h=torch.zeros(256,dtype=torch.uint8,device='cuda'); o=(-h.data_ptr())%64; h[o:o+128]=torch.frombuffer(bytearray((ctypes.c_uint8*128).from_address(ad)),dtype=torch.uint8).cuda(); return 0,h[o:o+128]
def launch(m,mp,L,mode):
    n=len(L); o=torch.zeros((n,4),dtype=torch.int32,device='cuda'); img=torch.full((n,8192),-2,dtype=torch.int32,device='cuda'); torch.cuda.synchronize()
    v=[ctypes.c_uint64(x.data_ptr()) for x in (o,img,mp,L)]+[ctypes.c_uint32(x) for x in (m[1],m[5],PAGES,mode)]; a=(V*8)(*[ctypes.cast(ctypes.byref(x),V) for x in v])
    ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (n,1,1,128,1,1,1024*(PAGES+1)+64)],None,a,None),'launch'); ck(cu.cuCtxSynchronize(),'run'); return o,img[:,:32*m[5]].view(n,m[5],32)
prev=json.loads(Path(out).read_text()) if START else None
R=prev or dict(device=torch.cuda.get_device_name(0),uuid=str(getattr(torch.cuda.get_device_properties(0),'uuid','unknown')),cubin_sha256=hashlib.sha256(Path(cub).read_bytes()).hexdigest(),runner_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),groups={},failures=[],trapped=[],encode_refused=[])
ALL=len(PROD)+len(STR)
def case(i):
    r=random.Random(f'1648-{i}'); return ('production',PROD[i],r) if i<len(PROD) else ('random',random_map(r),r) if i<len(PROD)+NC else ('strided_outside_premise',STR[i-len(PROD)-NC],r)
if '--minus16' in sys.argv: # expected to trap; run in its own process, last
    m=PROD[0]; rc,mp=encode(m); L=torch.tensor(loads(m,random.Random(1),1),dtype=torch.int32,device='cuda')
    try: o,_=launch(m,mp,L,2); res='NOT DETECTED: mbarrier clean' if int(o[0,0]) else 'mbarrier not clean'
    except RuntimeError as x: res='trapped: '+str(x)
    Path(out).write_text(json.dumps(dict(control_minus16=res))); print(res); sys.exit()
for i in range(START,ALL+NC):
    g,m,r=case(i); G=R['groups'].setdefault(g,dict(maps=0,rank4=0,rank5=0,loads=0,words=0,fill_words=0,not_completed=0,bytes_left_over=0,wrong_words=0,wrong_loads=0,written_outside_box=0,plus16_loads=0,plus16_completed=0,wrong_model={k:0 for k in MODES}))
    rc,mp=encode(m)
    if rc: R['encode_refused'].append(dict(case=i,map=m,error=rc)); continue
    n=64 if g=='random' else 512; l=loads(m,r,n); L=torch.tensor(l,dtype=torch.int32,device='cuda')
    ctl=int(i%8==0 or g!='random')
    try: o,img=launch(m,mp,L,ctl)
    except RuntimeError as x:
        R['trapped'].append(dict(case=i,group=g,map=m,error=str(x))); Path(out).write_text(json.dumps(R,indent=1)); print('TRAP',i,g,m,x,flush=True); os._exit(3)
    img=img.long(); want=image(m,L); bad=(img!=want).sum((1,2)); t=o.sum(0).tolist()
    for k,v in dict(maps=1,rank4=m[1]==4,rank5=m[1]==5,loads=n,words=want.numel(),fill_words=int((want==0).sum()),not_completed=n-t[0],bytes_left_over=n-t[1],wrong_words=int(bad.sum()),wrong_loads=int((bad>0).sum()),written_outside_box=t[3],plus16_loads=n*ctl,plus16_completed=t[2]).items(): G[k]+=v
    for k in MODES: G['wrong_model'][k]+=int((img!=image(m,L,k)).any(2).any(1).sum())
    if t[0]!=n or t[1]!=n or t[2] or t[3] or bad.any():
        j=int(bad.argmax()); R['failures'].append(dict(case=i,group=g,map=m,totals=t,load=l[j],wrong_words=int(bad[j]))) if len(R['failures'])<40 else None; print('FAIL',i,g,m,t,l[j],int(bad[j]),flush=True); Path(out).write_text(json.dumps(R,indent=1))
R['seconds']=round(time.time()-t0,1); Path(out).write_text(json.dumps(R,indent=1)); print(json.dumps({k:v for k,v in R.items() if k!='failures'},indent=1)); print('failures',len(R['failures']))
