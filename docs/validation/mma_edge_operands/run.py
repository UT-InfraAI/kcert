"""Edge-operand litmus for the MMA envelope premises (#1648). usage: run.py CUBIN LOCK|- OUT.json [--scale N] [--seed S] [--only NAME,..] [--families NAME,..]

Tests mma_numerical_conformance (spec/target/MmaEnvelope.v): for every scalar output whose input passes mma_guardb, the
result is finite and |result - ideal| <= mma_error(norm). Every operand value and product is exact in binary64; the sums
are screened in binary64 (relative error below 2^-47 of the norm, against budgets of at least 2^-20 of it) and the worst
outputs, every violation kept in the report, and a random sample are decided again in exact integers.

Per family: `violations`; `max_ratio` (error / budget); `half_budget_violations` (outputs outside an envelope with half
the allowances); `flush_detectable` (outputs on which a device that flushed subnormal operands would be reported);
`no_subnormal` (the same counts over outputs whose 2K operands are all zero or normal); `smallest_violating_partner` (log2).
`model`: a device model fitted to the GH200 words, tested on every output. E is the largest nominal exponent of the
nonzero terms (K products and the seed); a subnormal operand counts as exponent 1 and is not normalized. Each term is cut
toward zero to a multiple of 2^(E-G), and the exact sum of the cut terms is cut to P significant bits. GH200: G=13, P=14 for
FP8; G=25, P=24 for BF16 and TF32. `bound_exceeded`: error above (K+1) 2^(E-G) + 2^(1-P) |cut sum| + 2^-126.
`word_differs`: not the predicted word (cut sums below 2^-126 not counted).
`option_c` (E4M3 and E5M2 only): the FP8 premise since #1648 (fp8_mma_error, spec/target/MmaFp8Numerics.v), error within
34 allowances of 2^-13 of max(norm, 2^E) and of 2^-10 (E4M3) or 2^-11 (E5M2) of the norm; `violations` and `max_ratio`. On the A100 G=24 only approximates the unit.
The family `zeros` (only with --families) has zero and normal operands: zero times large next to smaller products.
tf32_sync is the positive control: the premise as it stood before #1026, which the devices violate on subnormal
operands. The run is only meaningful if it reports violations there. The mixed FP8 pairs have no premise (diagnostic)."""
import sys,json,ctypes,fcntl,hashlib,random,threading,time,os
from pathlib import Path
import torch
cub,lock,out=sys.argv[1:4]; opt=lambda n,d:sys.argv[sys.argv.index(n)+1] if n in sys.argv else d
SCALE=int(opt('--scale',4)); SEED=int(opt('--seed',1648)); ONLY=opt('--only','').split(',') if '--only' in sys.argv else None
F=dict(bf16=dict(f=7,top=254,bias=127,ones=0,w=16),tf32=dict(f=10,top=254,bias=127,ones=0,w=19),
  e4m3=dict(f=3,top=15,bias=7,ones=1,w=8),e5m2=dict(f=2,top=30,bias=15,ones=0,w=8))
# name: left, right, rows, K, log2 denominator, allowances (per profile), unit exponent of the .v file, role
T={'bf16_sync':('bf16','bf16',16,16,23,(18,18),266,('premise a100_mma_bf16_numerical_conformance','diagnostic: no sm_90a premise')),
 'tf32_sync':('tf32','tf32',16,8,23,(10,11),298,('positive control',)*2),
 'bf16_wgmma':('bf16','bf16',64,16,23,(18,18),266,(None,'premise h100_wgmma_bf16_numerical_conformance')),
 'e4m3':('e4m3','e4m3',64,32,13,(34,34),149,(None,'premise h100_wgmma_e4m3_numerical_conformance')),
 'e5m2':('e5m2','e5m2',64,32,13,(34,34),149,(None,'premise h100_wgmma_e5m2_numerical_conformance')),
 'e4m3xe5m2':('e4m3','e5m2',64,32,13,(34,34),149,(None,'diagnostic: no premise')),
 'e5m2xe4m3':('e5m2','e4m3',64,32,13,(34,34),149,(None,'diagnostic: no premise'))}
CAP=dict(e4m3=10,e5m2=11)  # log2 of the option C cap denominator
V=ctypes.c_void_p; cu=ctypes.CDLL('libcuda.so.1')
def ck(r,w):
    if r: raise RuntimeError(f'{w}: CUDA error {r}')
fh=None if lock=='-' else open(lock)
if fh: fcntl.flock(fh,fcntl.LOCK_EX)
w=threading.Timer(540,lambda:(print('WATCHDOG: more than 540 s',flush=True),os._exit(9))); w.daemon=True; w.start()
t0=time.time(); D='cuda'; torch.cuda.init(); g=torch.Generator(D).manual_seed(SEED); rng=random.Random(SEED)
torch.zeros(1,device=D); mod=V(); ck(cu.cuModuleLoadData(ctypes.byref(mod),Path(cub).read_bytes()),'load')
hop=torch.cuda.get_device_capability()[0]==9; P2=torch.tensor([2.0**k for k in range(-300,301)],dtype=torch.float64,device=D)
ri=lambda lo,hi,s:torch.randint(lo,hi+1,s,generator=g,device=D)                     # inclusive
rb=lambda lo,hi:(lo+(torch.rand(torch.broadcast_shapes(lo.shape,hi.shape),generator=g,device=D,dtype=torch.float64)*(hi-lo+1)).long()).clamp(max=hi)
pick=lambda v,s:torch.tensor(v,device=D)[ri(0,len(v)-1,s)]
def fix(fm,e,m): return torch.where((e==fm['top'])&(m==2**fm['f']-1),m-1,m) if fm['ones'] else m
def val(fm,s,e,m): return (1-2*s)*(m+(e>0)*2**fm['f']).double()*P2[300+e.clamp(min=1)-fm['bias']-fm['f']]
def word(fm,s,e,m): return (s<<(fm['w']-1))|(e<<fm['f'])|m
def f32val(c):
    e=(c>>23)&255; m=c&0x7fffff; return (1-2*(c>>31))*(m+(e>0)*2**23).double()*P2[300+e.clamp(min=1)-150],e<255
def f32word(x): return x.float().view(torch.int32).long()&0xffffffff
def seeds(dot,top,n):
    """per tile: zero, minus the rounded dot (cancellation), near the largest product, dominant, or small."""
    k=ri(0,4,(n,1,1)); r=torch.rand(dot.shape,generator=g,device=D,dtype=torch.float64)+1; s=1-2*ri(0,1,dot.shape)
    v=torch.where(k==1,-dot,torch.where(k==2,top*r*s,torch.where(k==3,top*r*P2[300+ri(0,30,(n,1,1))]*s,top*r*P2[300-ri(1,40,(n,1,1))]*s)))
    return f32word(torch.where(k==0,torch.zeros_like(v),v))
def split(L,R,S):
    S=torch.minimum(S.clamp(min=2),torch.tensor(L['top']+R['top'],device=D)); ea=rb((S-R['top']).clamp(min=1),(S-1).clamp(max=L['top'])); return ea,S-ea
def lanes(L,R,n,M,K,ea,eb,ma=None,mb=None,sa=None,sb=None):
    """operands from per-tile lane exponents [n,1,K] (0 = subnormal); mantissas and signs per row and column"""
    ea,eb=ea.expand(n,M,K),eb.expand(n,8,K); ma=ri(0,2**L['f']-1,(n,M,K)) if ma is None else ma.expand(n,M,K); mb=ri(0,2**R['f']-1,(n,8,K)) if mb is None else mb.expand(n,8,K)
    ma=torch.where((ea==0)&(ma==0),1,ma); mb=torch.where((eb==0)&(mb==0),1,mb)
    sa=ri(0,1,(n,M,K)) if sa is None else sa.expand(n,M,K); sb=ri(0,1,(n,8,K)) if sb is None else sb.expand(n,8,K)
    return [sa,ea,fix(L,ea,ma),sb,eb,fix(R,eb,mb)]
def sumrange(L,R,K): # nominal biased exponent sums whose K-fold dot stays below the FP32 maximum
    return min(L['top']+R['top'],L['bias']+R['bias']+126-K.bit_length())
def small_side(L,R,n,K,S,sub):
    """lanes of nominal sum S; where sub, one side (per tile) is subnormal and its partner has exponent S-1"""
    ea,eb=split(L,R,S); side=ri(0,1,(n,1,1)).bool(); pa=(S-1).clamp(1,L['top']); pb=(S-1).clamp(1,R['top'])
    return torch.where(sub,torch.where(side,torch.zeros_like(ea),pa.expand_as(ea)),ea),torch.where(sub,torch.where(side,pb.expand_as(eb),torch.zeros_like(eb)),eb)
def mirror(L,R,n,M,K): # the #1026 TF32 probe: 60% subnormal and 40% tiny lanes times partners of 2^40 to 2^120
    tiny=lambda fm,s:torch.where(torch.rand(s,generator=g,device=D)<.6,0,ri(1,min(8,fm['top']//4),s)); big=lambda fm,s:ri(fm['top']*2//3,fm['top']-(7 if fm['top']>99 else 0),s)
    side=ri(0,1,(n,1,1)).bool(); ea=torch.where(side,tiny(L,(n,M,K)),big(L,(n,M,K))); eb=torch.where(side,big(R,(n,8,K)),tiny(R,(n,8,K)))
    x=lanes(L,R,n,M,K,ea,eb); c=(ri(0,1,(n,M,8))<<31)|(ri(1,100,(n,M,8))<<23)|ri(0,2**23-1,(n,M,8)); return x,torch.where(ri(0,1,(n,1,1))==1,c,0)
def one_term(L,R,n,M,K): # one subnormal lane times any partner, the other products zero
    z=torch.zeros((n,1,K),dtype=torch.long,device=D); k=ri(0,K-1,(n,1,1)); on=torch.zeros_like(z).scatter(2,k,1).bool(); side=ri(0,1,(n,1,1)).bool()
    x=lanes(L,R,n,M,K,torch.where(side,0,ri(1,L['top'],(n,M,K))),torch.where(side,ri(1,R['top'],(n,8,K)),0)); x[1]=torch.where(on,x[1],0); x[2]=torch.where(on,x[2],0); return x,torch.zeros((n,M,8),dtype=torch.long,device=D)
def mixed(L,R,n,M,K,cancel=False):
    hi=sumrange(L,R,K); d=pick([0,2,4,10,24],(n,1,1)); S=rb(torch.full((n,1,1),2,device=D),torch.tensor(hi,device=D))+rb(-d,torch.zeros_like(d)).expand(n,1,1)+rb(-d.expand(n,1,K),torch.zeros_like(d))
    sub=torch.rand((n,1,K),generator=g,device=D)<pick([.06,.25,.5,.9],(n,1,1)); ea,eb=small_side(L,R,n,K,S,sub); x=lanes(L,R,n,M,K,ea,eb)
    if cancel: # lanes 0..h-2 are repeated with the opposite sign; two independent lanes remain, up to 40 bits smaller
        h=K//2; S2=S.amax(2,keepdim=True)-ri(0,40,(n,1,K)); ea,eb=small_side(L,R,n,K,S2,torch.rand((n,1,K),generator=g,device=D)<.8); y=lanes(L,R,n,M,K,ea,eb)
        p=torch.randperm(K,generator=g,device=D)
        for i in range(6):
            t=x[i].clone(); t[...,h-1]=y[i][...,h-1]; t[...,K-1]=y[i][...,K-1]; t[...,h:K-1]=(1-t[...,:h-1]) if i==0 else t[...,:h-1]; x[i]=t[...,p]
    return x,None
def cancel(L,R,n,M,K): return mixed(L,R,n,M,K,True)
def pileup(L,R,n,M,K):
    """one lane of largest nominal exponent (often a subnormal of mantissa 1, so far below its nominal binade) and K-1
    lanes s bits lower, whose dropped bits add up"""
    hi=sumrange(L,R,K); S0=torch.where(ri(0,1,(n,1,1))==1,ri(max(2,hi*2//3),hi,(n,1,1)),ri(2,hi,(n,1,1))); s=ri(0,34,(n,1,1)); k=ri(0,K-1,(n,1,1))
    S0=torch.where(ri(0,1,(n,1,1))==1,S0.clamp(max=1+min(L['top'],R['top'])),S0)
    on=torch.zeros((n,1,K),dtype=torch.long,device=D).scatter(2,k,1).bool(); sub=on&(ri(0,3,(n,1,1))>0)&(S0<=1+min(L['top'],R['top']))
    S=torch.where(on,S0,S0-s-ri(0,1,(n,1,K))*ri(0,1,(n,1,1))); ea,eb=small_side(L,R,n,K,S,sub)
    q=ri(0,3,(n,1,1)); lo=lambda fm,t:torch.where(q==0,ri(0,2**fm['f']-1,t),torch.where(q==1,2**fm['f']-1,torch.where(q==2,ri(0,1,t),ri(2**fm['f']//2,2**fm['f']-1,t))))
    ma,mb=lo(L,(n,M,K)),lo(R,(n,8,K)); one=lambda m:torch.where(on,torch.where(ri(0,3,(n,1,1))>0,0,m),m); ma,mb=one(ma),one(mb)
    sg=ri(0,2,(n,1,1)); sa=torch.where(sg==0,ri(0,1,(n,M,K)),torch.where(sg==1,0,(~on).long())); sb=torch.where(sg==0,ri(0,1,(n,8,K)),ri(0,1,(n,8,1)))
    return lanes(L,R,n,M,K,ea,eb,ma,mb,sa,sb),None
def seed_pileup(L,R,n,M,K): # the seed is the largest term and all K products are s bits lower
    x,_=pileup(L,R,n,M,K); dot=val(L,*x[:3]).abs()@val(R,*x[3:]).abs().transpose(1,2)/K
    return x,f32word(dot*P2[300+ri(6,30,(n,1,1))]*(1-2*ri(0,1,(n,M,8)))*pick([1.0,1.0,1.5],(n,1,1)))
def edge(L,R,n,M,K): # smallest and largest nominal exponents in one dot, with extreme seeds
    hi=sumrange(L,R,K); S=pick([2,2,3,4,hi-1,hi,hi],(n,1,K)); S=torch.where(ri(0,1,(n,1,1))==1,S,hi+K.bit_length()-ri(0,6,(n,1,K))); ea,eb=small_side(L,R,n,K,S,(ri(0,2,(n,1,K))==0)&(ri(0,1,(n,1,1))==1))
    c=(ri(0,1,(n,M,8))<<31)|(pick([0,0,1,2,127,252,253,254],(n,M,8))<<23)|pick([0,1,2**22,2**23-1],(n,M,8)); return lanes(L,R,n,M,K,ea,eb),c
def words(L,R,n,M,K): # uniform finite words
    return lanes(L,R,n,M,K,ri(0,L['top'],(n,M,K)),ri(0,R['top'] if L['top']<99 else 127,(n,8,K))),None
def zeros(L,R,n,M,K):
    """normal products of any exponents; some lanes are zero times a partner of any exponent, zero on either side"""
    hi=sumrange(L,R,K); d=pick([0,4,24,60],(n,1,1)); S=rb(torch.full((n,1,1),2,device=D),torch.tensor(hi,device=D))-rb(torch.zeros((n,1,K),dtype=torch.long,device=D),d); ea,eb=split(L,R,S)
    z=torch.rand((n,1,K),generator=g,device=D)<pick([.06,.25,.5,.9],(n,1,1)); left=ri(0,1,(n,1,K)).bool()
    ea,eb=torch.where(z,rb(torch.tensor(L['top']//2,device=D),torch.full((n,1,K),L['top'],device=D)),ea),torch.where(z,rb(torch.tensor(R['top']//2,device=D),torch.full((n,1,K),R['top'],device=D)),eb)
    x=lanes(L,R,n,M,K,ea,eb)
    for i,w in ((1,z&left),(2,z&left),(4,z&~left),(5,z&~left)): x[i]=torch.where(w,0,x[i])
    return x,None
def nominal(fm,e): return e.clamp(min=1)-fm['bias']
FAM=dict(zeros=zeros,mirror_1026=mirror,one_subnormal_term=one_term,mixed=mixed,cancellation=cancel,pileup=pileup,seed_pileup=seed_pileup,edge_of_range=edge,uniform_words=words)
def exact(t,al,a,b,c,d):
    """mma_guardb and mma_output_check in integers: (guarded, error, budget) in units of 2^-unit; error None if not finite"""
    L,R,_,_,den,_,unit,_=T[t]; den=2**den; noise=2**(unit-126)
    def dec(fm,x):
        s,e,m=x>>(fm['w']-1),(x>>fm['f'])&(2**(fm['w']-1-fm['f'])-1),x&(2**fm['f']-1)
        return None if e>fm['top'] or (fm['ones'] and e==fm['top'] and m==2**fm['f']-1) else ((-1)**s*((m+(e>0)*2**fm['f'])<<max(e-1,0)),1-fm['bias']-fm['f'])
    f32=dict(f=23,top=254,bias=127,ones=0,w=32); sc=lambda v:v[0]<<(unit+v[1])
    A,B,C=[dec(F[L],x) for x in a],[dec(F[R],x) for x in b],dec(f32,c)
    if None in A or None in B or C is None: return False,None,None
    p=[(x[0]*y[0])<<(unit+x[1]+y[1]) for x,y in zip(A,B)]; norm=abs(sc(C))+sum(map(abs,p)); E=0
    for _ in range(al): E+=-(-(norm+E)//den)+noise
    r=dec(f32,d); return norm+E<=((2**24-1)<<(104+unit)),None if r is None else abs(sc(r)-sc(C)-sum(p)),E
def launch(t,n,M,A,B,c):
    f=V(); ck(cu.cuModuleGetFunction(ctypes.byref(f),mod,t.encode()),t); dt=torch.int32 if 'tf32' in t else torch.int16 if 'bf16' in t else torch.uint8
    to=lambda x,dt:((x+2**31)%2**32-2**31).to(dt) if dt==torch.int32 else ((x+2**15)%2**16-2**15).to(dt) if dt==torch.int16 else x.to(dt)
    a=[to(A<<13 if 'tf32' in t else A,dt).contiguous(),to(B<<13 if 'tf32' in t else B,dt).contiguous(),to(c,torch.int32).contiguous(),torch.full((n,M,8),-1,dtype=torch.int32,device=D)]
    torch.cuda.synchronize(); v=[ctypes.c_uint64(x.data_ptr()) for x in a]; arr=(V*4)(*[ctypes.cast(ctypes.byref(x),V) for x in v])
    ck(cu.cuLaunchKernel(f,*[ctypes.c_uint(x) for x in (n,1,1,2*M,1,1,0)],None,arr,None),'launch'); ck(cu.cuCtxSynchronize(),'run'); return a[3].long()&0xffffffff
def test(t,fam,al,batches,n):
    L,R,M,K,den,_,_,_=T[t]; L,R=F[L],F[R]; den=2.0**den; r=dict(model=dict(tested=0,bound_exceeded=0,max_bound_ratio=0.0,words=0,word_differs=0),option_c=dict(violations=0,max_ratio=0.0),guarded=0,excluded=0,violations=0,max_ratio=0.0,half_budget_violations=0,flush_detectable=0,no_subnormal=dict(guarded=0,violations=0,max_ratio=0.0),smallest_violating_partner=None,exact_checks=0,exact_disagreements=0)
    for _ in range(batches):
        x,c=FAM[fam](L,R,n,M,K); va,vb=val(L,*x[:3]),val(R,*x[3:]); dot=va@vb.transpose(1,2); nab=va.abs()@vb.abs().transpose(1,2)
        if c is None: c=seeds(dot,nab/4,n)
        A,B=word(L,*x[:3]),word(R,*x[3:]); d=launch(t,n,M,A,B,c); vc,okc=f32val(c); vd,okd=f32val(d)
        norm=nab+vc.abs()
        def bud(k):
            E=torch.zeros_like(norm)
            for _ in range(k): E=E+(norm+E)/den+2.0**-126
            return E
        E=bud(al); G=okc&(norm+E<=(2**24-1)*2.0**104); err=torch.where(okd,(vd-vc-dot).abs(),torch.inf); q=torch.where(G,err/E,-1.0)
        # cancellation in binary64 is safe: every partial sum is below the norm
        sa,sb=(x[1]>0)*va,(x[4]>0)*vb; fl=(dot-sa@sb.transpose(1,2)).abs(); bad=q>1
        r['guarded']+=int(G.sum()); r['excluded']+=int((~G).sum()); r['violations']+=int(bad.sum()); r['half_budget_violations']+=int((G&(err>bud(al//2))).sum()); r['flush_detectable']+=int((G&(fl>E)).sum())
        suba,subb=(x[1]==0)&(x[2]>0),(x[4]==0)&(x[5]>0); N=G&~(suba.any(2)[:,:,None]|subb.any(2)[:,None,:]); z=r['no_subnormal']
        z['guarded']+=int(N.sum()); z['violations']+=int((N&bad).sum()); z['max_ratio']=max(z['max_ratio'],float(torch.where(N,q,0.0).max()))
        if bad.any(): # over violating outputs, the least value of the largest partner of a subnormal operand, as log2
            pt=torch.maximum(suba[:,:,None]*vb.abs()[:,None],subb[:,None]*va.abs()[:,:,None]).amax(3)[bad]; m=float(pt[pt>0].min().log2()) if (pt>0).any() else None
            if m is not None: r['smallest_violating_partner']=m if r['smallest_violating_partner'] is None else min(m,r['smallest_violating_partner'])
        GB,PB=(13,14) if L['w']==8 else (25 if hop else 24,24); Z=r['model']; pe=nominal(L,x[1])[:,:,None]+nominal(R,x[4])[:,None]; pv=va[:,:,None]*vb[:,None]; nz=pv!=0; ce=((c>>23)&255).clamp(min=1)-127
        Em=torch.maximum(torch.where(nz,pe,-999).amax(3),torch.where(vc!=0,ce,-999)); some=Em>-999; Em=torch.where(some,Em,0); ok=G&some
        u=torch.ldexp(torch.ones_like(vc),Em-GB); cut=lambda v,u:torch.trunc(v/u)*u
        S=cut(pv,u[...,None]).sum(3)+cut(vc,u); mr=torch.where(ok,err/((K+1)*u+S.abs()*2.0**(1-PB)+2.0**-126),0.0); Z['tested']+=int(ok.sum()); Z['bound_exceeded']+=int((mr>1).sum()); Z['max_bound_ratio']=max(Z['max_bound_ratio'],float(mr.max()))
        if t in CAP:
            def budx(x,dn):
                e=torch.zeros_like(x)
                for _ in range(al): e=e+(x+e)/dn+2.0**-126
                return e
            Cb=torch.minimum(budx(torch.where(some,torch.maximum(norm,torch.ldexp(torch.ones_like(vc),Em)),norm),2.0**13),budx(norm,2.0**CAP[t]))
            qc=torch.where(G,err/Cb,-1.0); C_=r['option_c']; C_['violations']+=int((qc>1).sum()); C_['max_ratio']=max(C_['max_ratio'],float(qc.max()))
        W=cut(S,torch.ldexp(torch.ones_like(S),torch.frexp(S)[1]-PB)); w_=ok&((S==0)|(S.abs()>=2.0**-126)); Z['words']+=int(w_.sum()); df=w_&(W!=vd); Z['word_differs']+=int(df.sum())
        if df.any() and 'example' not in Z: i=int(df.flatten().nonzero()[0]); T_,m_,n_=i//(M*8),i//8%M,i%8; Z['example']=dict(a=[hex(v) for v in A[T_,m_].tolist()],b=[hex(v) for v in B[T_,n_].tolist()],seed=hex(int(c[T_,m_,n_])),result=hex(int(d[T_,m_,n_])),model=hex(int(f32word(W[T_,m_,n_]))))
        idx=q.flatten().topk(4).indices.tolist()+[rng.randrange(q.numel()) for _ in range(12)]
        for j,i in enumerate(idx):
            T_,m_,n_=i//(M*8),i//8%M,i%8; a,b=A[T_,m_].tolist(),B[T_,n_].tolist(); cw,dw=int(c[T_,m_,n_]),int(d[T_,m_,n_]); ok,e,bu=exact(t,al,a,b,cw,dw)
            qq=float(q[T_,m_,n_]); ratio=(float('inf') if e is None else e/bu) if ok else -1.0; r['exact_checks']+=1; r['exact_disagreements']+=(ok!=(qq>=0)) or (ok and abs(ratio-qq)>1e-6*max(1,ratio)) if not(ok and ratio==qq) else 0
            if ok and (ratio>r['max_ratio'] or 'worst' not in r): r['max_ratio']=ratio; r['worst']=dict(a=[hex(v) for v in a],b=[hex(v) for v in b],seed=hex(cw),result=hex(dw),ratio=ratio,subnormal_operand=any(0<(v&(2**(f['w']-1)-1))<2**f['f'] for f,z in ((L,a),(R,b)) for v in z))
    return r
RES=dict(device=torch.cuda.get_device_name(0),uuid=str(getattr(torch.cuda.get_device_properties(0),'uuid','unknown')),driver=None,seed=SEED,scale=SCALE,cubin_sha256=hashlib.sha256(Path(cub).read_bytes()).hexdigest(),runner_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),tests={})
try: RES['driver']=Path('/proc/driver/nvidia/version').read_text().splitlines()[0]
except OSError: pass
for t in T:
    al,role=T[t][5][hop],T[t][7][hop]
    if role is None or (ONLY and t not in ONLY): continue
    RES['tests'][t]=dict(role=role,allowances=al,families={}); M=T[t][2]
    for fam in opt('--families',','.join(k for k in FAM if k!='zeros')).split(','):
        r=test(t,fam,al,SCALE*(1 if t=='tf32_sync' else 4),8192 if M==16 else 1024); RES['tests'][t]['families'][fam]=r
        print(t,fam,{k:v for k,v in r.items() if k!='worst'},flush=True)
        if r['violations']: print('  worst:',json.dumps(r.get('worst')),flush=True)
        Path(out).write_text(json.dumps(RES,indent=1))
RES['seconds']=round(time.time()-t0,1); Path(out).write_text(json.dumps(RES,indent=1)); print('seconds',RES['seconds'])
