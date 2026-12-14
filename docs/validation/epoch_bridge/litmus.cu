// Negative litmus for the rejections of the epoch monitor (#1703, spec/machine/EpochStep.v, spec/target/PtxEpochBridge.v).
// Every test has two forms. bad=1 commits the hazard the monitor rejects; bad=0 is the same code with only the missing
// synchronisation added. err[0]: wrong words (threads that read one). err[1]: polls that ran out of budget. err[2]: thread-rounds.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;
#define BAR(id,n) asm volatile("bar.sync %0, %1;"::"r"(id),"r"(n):"memory")
#define ALL() asm volatile("bar.sync 0;":::"memory")
#define OP(s) asm volatile(s:::"memory")
static __device__ u32 mix(u32 x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
static __device__ void spin(u32 n){u64 t=clock64();while(clock64()-t<n);}
static __device__ void jit(u32 h){spin((h>>8)%((h&7)?300:6000));}  // warp-wide random delay
// Source chunk c: 512 floats, all equal to val(c). Slots are refilled with old(r) before every round.
static __device__ float val(u32 c){return 1.f+(c&1023);}
static __device__ float old(u32 r){return 1100.f+(r&255);}
static __device__ float fresh(u32 r){return 1400.f+(r&255);}
enum{ RAW,WAW,WAR,CP_READ,CP_WRITE,CP_CP,CP_WAR,CP_WAW,UNINIT,BAR_COUNT,BAR_REUSE,ROLE_STORE,ROLE_CP };
static __device__ void cp16(volatile float*d,const float*s){asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%0;cp.async.cg.shared.global [a],[%1],16;}"::"l"((u64)d),"l"(s):"memory");}
static __device__ void commit_cp(){OP("cp.async.commit_group;");}
static __device__ void wait_cp(){OP("cp.async.wait_group 0;");}

// 128 threads. Role 0: warps 0,1. Role 1: warps 2,3. D: one 4-word cell per role-0 thread.
extern "C" __global__ void sync_litmus(u32*err,const float*G,u32 chunks,u32 test,u32 bad,u32 rounds,u32 seed){
  extern __shared__ __align__(128) float S[]; volatile float*D=S; u32 t=threadIdx.x,w=t/32,r1=w>>1,i=(t&63),wrong=0,done=0;
  volatile float*c=D+4*i, *n=D+4*((i+32)&63); // own cell (role-relative), and the same cell of the role's other warp
  #define SYNC() do{ if(!bad) BAR(1,128); }while(0)
  for(u32 r=0;r<rounds;r++,done++){
    u32 h=mix(seed+r*977+blockIdx.x*7919), g=h%chunks, g2=mix(h)%chunks, hw=mix(h+w*131071); const float*s=G+512*g+4*i,*s2=G+512*g2+4*i;
    if(test!=UNINIT) for(int k=0;k<4;k++)c[k]=old(r);
    ALL();
    float want=0,got=0; bool chk=true;
    switch(test){
    case RAW: // role 1 reads what role 0 stores
      if(!r1){jit(hw);c[0]=fresh(r);} SYNC(); got=c[0]; want=fresh(r); chk=r1; break;
    case WAW: // both roles store
      if(!r1){jit(hw);c[0]=old(r)+.5f;} SYNC(); if(r1){jit(hw);c[0]=fresh(r);} ALL(); got=c[0]; want=fresh(r); break;
    case WAR: // role 0 overwrites what role 1 still reads
      if(r1){jit(hw);got=c[0];} SYNC(); if(!r1){jit(hw);c[0]=fresh(r);} want=old(r); chk=r1; break;
    case CP_READ: // read with the copy still in flight
      if(!r1){cp16(c,s);commit_cp(); if(!bad)wait_cp();} ALL(); got=c[0]; want=val(g); break;
    case CP_WRITE: // store into a slot with a copy in flight
      if(!r1){cp16(c,s);commit_cp(); if(!bad)wait_cp(); c[0]=fresh(r);wait_cp();} ALL(); got=c[0]; want=fresh(r); break;
    case CP_CP: // second copy into a slot with a copy in flight; the second source is warm
      if(!r1){got=*(volatile const float*)s2;cp16(c,s);commit_cp(); if(!bad)wait_cp(); cp16(c,s2);commit_cp();wait_cp();} ALL(); got=c[0]; want=val(g2); break;
    case CP_WAR: // ring overrun: the copy replaces what role 1 still reads
      if(r1){jit(hw);got=c[0];} SYNC(); if(!r1){cp16(c,s);commit_cp();wait_cp();} want=old(r); chk=r1; break;
    case CP_WAW: // copy into a slot role 1 still stores
      if(r1){jit(hw);c[0]=fresh(r);} SYNC(); if(!r1){cp16(c,s);commit_cp();wait_cp();} ALL(); got=c[0]; want=val(g); break;
    case UNINIT: // read a slot nobody stored; the missing step is the store
      if(!r1&&!bad)c[0]=fresh(r); ALL(); got=c[0]; want=fresh(r); chk=r1; break;
    case ROLE_STORE: // NOT rejected by the monitor, only by thread_settled: two warps of one role
      if(!r1){jit(hw);c[0]=fresh(r);} SYNC(); got=n[0]; want=fresh(r); chk=!r1; break;
    case ROLE_CP:    // the same, after each thread waited for its own copy
      if(!r1){jit(hw);cp16(c,s);commit_cp();wait_cp();} SYNC(); got=n[0]; want=val(g); chk=!r1; break;
    }
    wrong+=chk&&got!=want;
    ALL();
  }
  atomicAdd(&err[0],wrong); atomicAdd(&err[2],done);
}
// One barrier use per launch, because a wrong match over several uses can strand a warp for ever.
// BAR_COUNT: four warps meet with count 64 (bad) or 128. BAR_REUSE: warps {0,1} and {2,3}, count 64, on one id (bad) or two.
extern "C" __global__ void bar_litmus(u32*err,u32 test,u32 bad,u32 seed){
  extern __shared__ __align__(128) float S[]; volatile u32*F=(volatile u32*)S; u32 t=threadIdx.x,w=t/32,wrong=0;
  F[t]=0; ALL(); spin(mix(seed+blockIdx.x*7919+w*131071)%4000); F[t]=1;
  if(test==BAR_COUNT){ BAR(1,bad?64:128); for(u32 k=0;k<4;k++)wrong+=F[(t+32*k)&127]!=1; }
  else { BAR(bad?1:1+(w>>1),64); wrong+=F[t^32]!=1; }
  ALL(); atomicAdd(&err[0],wrong!=0); atomicAdd(&err[2],1);
}
#if __CUDA_ARCH__ >= 900
enum{ TMA_READ=32,TMA_WRITE,TMA_WAR,TMA_TMA,WG_WRITE,WG_TMA,WG_FENCE,WG_RACE,WG_TMA_READ,BULK_FENCE,BULK_RACE,BULK_WRITE,BULK_TMA_READ,
      OVER_ARRIVE,REINIT,ROLE_ELECT,WG_REG_FENCE,WG_REG_READ,DOUBLE_ARRIVE,OLD_PARITY_ALL,OLD_PARITY_ONE, FAULTY=64,MB_NOINIT=64,MB_RACE,TMA_NO_EXPECT,MB_ZERO };
static __device__ u32 sh(const volatile void*p){u32 a;asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%1;cvt.u32.u64 %0,a;}":"=r"(a):"l"((u64)p));return a;}
static __device__ void minit(u32 m,u32 n){asm volatile("mbarrier.init.shared::cta.b64 [%0],%1;"::"r"(m),"r"(n):"memory");}
static __device__ void arrive(u32 m){asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(m):"memory");}
static __device__ void expect(u32 m,u32 b){asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;"::"r"(m),"r"(b):"memory");}
static __device__ u32 mwait(u32 m,u32 parity){ // 0 when the budget ran out
  u64 t=clock64(); u32 ok=0;
  do asm volatile("{.reg .pred P;mbarrier.try_wait.parity.shared::cta.b64 P,[%1],%2;selp.b32 %0,1,0,P;}":"=r"(ok):"r"(m),"r"(parity):"memory"); while(!ok&&clock64()-t<20000000);
  return ok;
}
// The bulk copies are the 1-D forms: the same engine, async proxy and mbarrier completion as a tensor load, no tensor map.
static __device__ void load(u32 d,const float*s,u32 m){asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1],2048,[%2];"::"r"(d),"l"(s),"r"(m):"memory");}
static __device__ void store(float*d,u32 s){asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0],[%1],2048;"::"l"(d),"r"(s):"memory");OP("cp.async.bulk.commit_group;");}
#define PFENCE() OP("fence.proxy.async;")
struct acc{float a,b,c,d;};
#define WGMMA(x) asm volatile("{.reg .pred p;setp.ne.b32 p,%6,0;wgmma.mma_async.sync.aligned.m64n8k8.f32.tf32.tf32 {%0,%1,%2,%3},%4,%5,p,1,1;}" \
  :"+f"(x.a),"+f"(x.b),"+f"(x.c),"+f"(x.d):"l"(da),"l"(db),"r"(0):"memory")
#define WCOMMIT() OP("wgmma.commit_group.sync.aligned;")
#define WWAIT() OP("wgmma.wait_group.sync.aligned 0;")
#define WFENCE() OP("wgmma.fence.sync.aligned;")
// 256 threads. Role 0: threads 0..127, role 1: 128..255 (one warpgroup each). Slot A: 512 floats (64x8, no swizzle), all
// equal in every legal state, so a wgmma with B = 1 returns 8 times that word. out: 512 floats per block.
extern "C" __global__ void async_litmus(u32*err,const float*G,u32 chunks,float*out,u32 test,u32 bad,u32 rounds,u32 seed){
  extern __shared__ __align__(128) float S[]; u32 t=threadIdx.x,w=t/32,r1=t>>7,i=t&127,wrong=0,late=0,done=0;
  volatile float*ONE=S+32,*A=ONE+512; u32 mb=sh(S),m2=mb+8,a=sh(A); float*O=out+512*blockIdx.x;
  const u64 hi=((u64)(128>>4)<<16)|((u64)(256>>4)<<32), da=hi|(a>>4), db=hi|(sh(ONE)>>4);
  for(u32 k=i;k<512;k+=128)ONE[k]=1.f;
  #define FILL(x) for(u32 k=i;k<512;k+=128)A[k]=(x)
  #define SYNC2() do{ if(!bad) BAR(1,256); }while(0)
  volatile u32*stop=(volatile u32*)(S+16); if(t==0)*stop=0; ALL();
  for(u32 r=0;r<rounds&&!*stop;r++,done++){
    u32 h=mix(seed+r*977+blockIdx.x*7919),g=h%chunks,g2=mix(h)%chunks,hw=mix(h+w*131071); const float*s=G+512*g,*s2=G+512*g2;
    if(!r1)FILL(old(r)); PFENCE();
    if(t==0&&test<FAULTY){minit(mb,1);minit(m2,test==DOUBLE_ARRIVE||(test==ROLE_ELECT&&!bad)?128:test==OLD_PARITY_ALL?256:test==REINIT||test==OLD_PARITY_ONE?2:1);OP("fence.mbarrier_init.release.cluster;");}
    ALL();
    acc x={0,0,0,0}; float want=0,got=0; bool chk=true,wg=false;
    switch(test){
    case TMA_READ: if(t==0){expect(mb,2048);load(a,s,mb);} if(!bad)late+=!mwait(mb,0); got=A[i]; want=val(g); chk=r1; late+=!mwait(mb,0); break;
    case TMA_WRITE: if(t==0){expect(mb,2048);load(a,s,mb);} if(!bad)late+=!mwait(mb,0); if(!r1)FILL(fresh(r)); late+=!mwait(mb,0); ALL(); got=A[i]; want=fresh(r); break;
    case TMA_WAR: if(r1){jit(hw);got=A[i];} SYNC2(); if(t==0){expect(mb,2048);load(a,s,mb);} want=old(r); chk=r1; late+=!mwait(mb,0); break;
    case TMA_TMA: if(t==0){got=*(volatile const float*)s2;expect(mb,2048);load(a,s,mb);if(!bad)late+=!mwait(mb,0);expect(m2,2048);load(a,s2,m2);} ALL(); late+=!mwait(mb,0);late+=!mwait(m2,0); got=A[i]; want=val(g2); break;
    case WG_WRITE: if(r1){WFENCE();WGMMA(x);WCOMMIT(); if(!bad)WWAIT(); BAR(2,128); FILL(fresh(r)); WWAIT();} want=old(r); wg=true; break;
    case WG_TMA: if(r1){WFENCE();WGMMA(x);WCOMMIT(); if(!bad)WWAIT(); BAR(2,128); if(i==0){expect(mb,2048);load(a,s,mb);} WWAIT();} late+=!mwait(mb,0); want=old(r); wg=true; break;
    case WG_FENCE: if(r1){WFENCE();WGMMA(x);WCOMMIT();WWAIT();x={0,0,0,0};BAR(2,128);FILL(fresh(r)); if(!bad)PFENCE(); BAR(2,128);WFENCE();WGMMA(x);WCOMMIT();WWAIT();} want=fresh(r); wg=true; break;
    case WG_RACE: if(!r1){jit(hw);FILL(fresh(r));PFENCE();} SYNC2(); if(r1){WFENCE();WGMMA(x);WCOMMIT();WWAIT();} want=fresh(r); wg=true; break;
    case WG_TMA_READ: if(t==0){expect(mb,2048);load(a,s,mb);} if(!bad)late+=!mwait(mb,0); if(r1){WFENCE();WGMMA(x);WCOMMIT();WWAIT();} late+=!mwait(mb,0); want=val(g); wg=true; break;
    case BULK_FENCE: if(r1){FILL(fresh(r)); if(!bad)PFENCE(); BAR(2,128); if(i==0){store(O,a);OP("cp.async.bulk.wait_group 0;");}} ALL(); got=atomicAdd(&O[i],0.f); want=fresh(r); chk=r1; break;
    case BULK_RACE: if(!r1){jit(hw);FILL(fresh(r));PFENCE();} SYNC2(); if(t==128){store(O,a);OP("cp.async.bulk.wait_group 0;");} ALL(); got=atomicAdd(&O[i],0.f); want=fresh(r); chk=r1; break;
    case BULK_WRITE: if(t==128){store(O,a); if(!bad)OP("cp.async.bulk.wait_group.read 0;"); for(u32 k=0;k<512;k++)A[k]=fresh(r); OP("cp.async.bulk.wait_group 0;");} ALL(); got=atomicAdd(&O[i],0.f); want=old(r); chk=r1; break;
    case BULK_TMA_READ: if(t==0){expect(mb,2048);load(a,s,mb);if(!bad)late+=!mwait(mb,0);store(O,a);OP("cp.async.bulk.wait_group 0;");late+=!mwait(mb,0);} ALL(); got=atomicAdd(&O[i],0.f); want=val(g); break;
    case OVER_ARRIVE: // two arrivals in a phase of count 1: the second one completes the next phase before its data is stored
      if(t==0){arrive(mb); if(bad)arrive(mb); spin(2000); for(u32 k=0;k<128;k++)A[k]=fresh(r); if(!bad)arrive(mb);}
      if(r1){late+=!mwait(mb,0);late+=!mwait(mb,1);got=A[i];} want=fresh(r); chk=r1; break;
    case REINIT: // one of two arrivals, then (bad) a second init: the phase never completes, so err[1] counts
      if(t==0){arrive(m2); if(bad)minit(m2,2); arrive(m2); late+=!mwait(m2,0);} chk=false; break;
    case ROLE_ELECT: // NOT rejected by the monitor, only by thread_settled: one thread arrives for its whole role (bad), or every thread does
      if(r1){jit(hw);got=A[i]; if(!bad||i==0)arrive(m2);} else {late+=!mwait(m2,0);FILL(fresh(r));} want=old(r); chk=r1; break;
    // The next three are NOT rejected by the monitor, only by thread_settled: the phases of an mbarrier inside a role.
    case DOUBLE_ARRIVE: // count 128, one role: without the barrier its fast warps complete the first phase alone. Three arrivals, so a late poll cannot miss
      if(!r1){jit(hw);FILL(fresh(r)); for(int k=0;k<3;k++){arrive(m2); if(!bad)BAR(2,128);}} else {late+=!mwait(m2,0);got=A[i];} want=fresh(r); chk=r1; break;
    case OLD_PARITY_ALL: case OLD_PARITY_ONE:{ // phase 1 is complete and role 1 has arrived for phase 2; role 0 arrives, then waits for phase 3 with phase 1's parity
      const bool me=test==OLD_PARITY_ALL||i==0; if(me)arrive(m2); ALL(); if(r1&&me)arrive(m2); ALL();
      if(!r1){if(me){jit(hw);arrive(m2);} if(!bad)BAR(2,128); late+=!mwait(m2,0);got=A[i];}
      else {late+=!mwait(m2,1);FILL(fresh(r));BAR(3,128);if(me){arrive(m2);arrive(m2);}} want=fresh(r); chk=!r1; break;}
    // Expected to trap or hang; run only in their own process (run.py --faulting). One thread.
    case MB_NOINIT: if(t==0){*(volatile u64*)S=~0ull; if(!bad){minit(mb,1);OP("fence.mbarrier_init.release.cluster;");} arrive(mb);late+=!mwait(mb,0);} chk=false; break;
    case MB_RACE: if(t==0){*(volatile u64*)S=~0ull;} ALL(); if(t==0){jit(hw);minit(mb,1);OP("fence.mbarrier_init.release.cluster;");} SYNC2(); if(t==128){arrive(mb);} ALL(); if(t==0)late+=!mwait(mb,0); chk=false; break;
    case TMA_NO_EXPECT: if(t==0){minit(mb,1);OP("fence.mbarrier_init.release.cluster;"); if(!bad)expect(mb,2048); else arrive(mb); load(a,s,mb); late+=!mwait(mb,0);got=A[511];spin(100000);} want=val(g); chk=t==0; break;
    case MB_ZERO: if(t==0){minit(mb,bad?0:1);OP("fence.mbarrier_init.release.cluster;");arrive(mb);late+=!mwait(mb,0);} chk=false; break;
    }
    if(wg)wrong+=r1&&(x.a!=8*want||x.b!=8*want||x.c!=8*want||x.d!=8*want); else wrong+=chk&&got!=want;
    if(late)*stop=1; ALL(); // a poll that ran out of budget ends the block's run
  }
  atomicAdd(&err[0],wrong); atomicAdd(&err[1],late); atomicAdd(&err[2],done);
}
// The register rules, 128 threads. Each form is its own kernel, because ptxas sees these hazards and serialises every wgmma
// of a function that has one. The accumulator is set by opaque instructions: otherwise the compiler moves the writes past the
// fence, and the control has the hazard too.
template<int test,int bad> static __device__ void reg_body(u32*err,u32 rounds){
  extern __shared__ __align__(128) float SR[]; u32 i=threadIdx.x,wrong=0; volatile float*ONE=SR+32,*A=ONE+512;
  const u64 hi=((u64)(128>>4)<<16)|((u64)(256>>4)<<32), da=hi|(sh(A)>>4), db=hi|(sh(ONE)>>4);
  for(u32 k=i;k<512;k+=128){ONE[k]=1.f;A[k]=2.f;} PFENCE(); ALL();
  for(u32 r=0;r<rounds;r++){ acc x; float got,want;
    if(test==WG_REG_FENCE){ // accumulator set by ordinary instructions, then wgmma with no wgmma.fence
      asm volatile("cvt.rn.f32.u32 %0,%4;cvt.rn.f32.u32 %1,%4;cvt.rn.f32.u32 %2,%4;cvt.rn.f32.u32 %3,%4;":"=f"(x.a),"=f"(x.b),"=f"(x.c),"=f"(x.d):"r"(r&255):"memory");
      if(!bad)WFENCE();
      asm volatile("{.reg .pred p;setp.ne.b32 p,%6,0;wgmma.mma_async.sync.aligned.m64n8k8.f32.tf32.tf32 {%0,%1,%2,%3},%4,%5,p,1,1;}"
        :"+f"(x.a),"+f"(x.b),"+f"(x.c),"+f"(x.d):"l"(da),"l"(db),"r"(1):"memory");
      WCOMMIT();WWAIT(); asm volatile("mov.b32 %0,%1;":"=f"(got):"f"(x.d):"memory"); want=(float)((r&255)+16);
    } else { // accumulator read before wgmma.wait_group
      x={0,0,0,0}; WFENCE(); WGMMA(x); WCOMMIT(); if(!bad)WWAIT();
      asm volatile("mov.b32 %0,%1;":"=f"(got):"f"(x.a):"memory"); WWAIT(); want=16.f; }
    wrong+=got!=want; }
  atomicAdd(&err[0],wrong); atomicAdd(&err[2],rounds);
}
#define REG(n,test,bad) extern "C" __global__ void n(u32*err,u32 rounds){reg_body<test,bad>(err,rounds);}
REG(WG_REG_FENCE_0,WG_REG_FENCE,0) REG(WG_REG_FENCE_1,WG_REG_FENCE,1) REG(WG_REG_READ_0,WG_REG_READ,0) REG(WG_REG_READ_1,WG_REG_READ,1)
#endif
