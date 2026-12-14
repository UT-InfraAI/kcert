// Litmus for the PROPOSED ldmatrix bridge amendment (#1697, review 014 Q3): ldmatrix.x4 (and .x4.trans) of a slot
// is a generic read in the sense of ptx_epoch_bridge (spec/target/PtxEpochBridge.v), for words a generic store left
// (SrcStore) and words a retired cp.async group copied (SrcCpAsync). Each lane must receive exactly the words the
// ownership state assigns, provided the synchronisation the epoch monitor and thread_settled require is present.
//
// Every test has two forms. bad=1 drops one required synchronisation (a positive hazard control: it must be observed);
// bad=0 is the same code with it (a clean control: it must have 0 wrong words).
// err[0]: thread-rounds with a wrong word. err[2]: thread-rounds checked.
//
// 128 threads. Role 0: warps 0,1 (writers). Role 1: warps 2,3 (readers). Tile k (k = 0,1): 512 bytes = 4 8x8 b16
// matrices = 32 rows of 16 bytes; writer warp k fills row l of tile k from lane l (one 16-byte cp.async, or four
// 32-bit stores). The reader warp 2+k loads tile k with one ldmatrix.sync.aligned.m8n8.x4[.trans].shared.b16: lane l
// gives the address of row l. Ring-shaped tests use the same layout.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;
#define BAR(id,n) asm volatile("bar.sync %0, %1;"::"r"(id),"r"(n):"memory")
#define ALL() asm volatile("bar.sync 0;":::"memory")
#define OP(s) asm volatile(s:::"memory")
static __device__ __host__ u32 mix(u32 x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
static __device__ void spin(u32 n){u64 t=clock64();while(clock64()-t<n);}
static __device__ void jit(u32 h){spin((h>>8)%((h&7)?300:6000));}
// Word q (0..127) of: source chunk g, the old fill of round r, the fresh stores of round r.
static __device__ u32 srcw(u32 g,u32 q){return mix(g*128u+q);}
static __device__ u32 oldw(u32 r,u32 q){return mix(0x80000000u+(r&0xffffu)*128u+q);}
static __device__ u32 frsw(u32 r,u32 q){return mix(0x40000000u+(r&0xffffu)*128u+q);}
enum{ LDM_CP_WAIT, LDM_CP_BAR, LDM_ST_BAR, LDM_CP_WAR, LDM_ROLE_CP, LDM_ROLE_ST, NTEST };
static __device__ u32 shaddr(const volatile void*p){u32 a;asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%1;cvt.u32.u64 %0,a;}":"=r"(a):"l"((u64)p));return a;}
static __device__ void cp16(volatile u32*d,const u32*s){asm volatile("cp.async.cg.shared.global [%0],[%1],16;"::"r"(shaddr(d)),"l"(s):"memory");}
static __device__ void commit_cp(){OP("cp.async.commit_group;");}
static __device__ void wait_cp(){OP("cp.async.wait_group 0;");}
static __device__ void ldm(u32 v[4],const volatile u32*row,u32 tr){
  if(tr) asm volatile("ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%0,%1,%2,%3},[%4];":"=r"(v[0]),"=r"(v[1]),"=r"(v[2]),"=r"(v[3]):"r"(shaddr(row)):"memory");
  else   asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0,%1,%2,%3},[%4];":"=r"(v[0]),"=r"(v[1]),"=r"(v[2]),"=r"(v[3]):"r"(shaddr(row)):"memory");
}
// The b16 element (row rho, column c) of matrix j, for the tile whose word q is W(q).
template<class F> static __device__ u32 half(F W,u32 j,u32 rho,u32 c){return (W(j*32u+rho*4u+c/2u)>>(16u*(c&1u)))&0xffffu;}
// What lane l must receive in register j: rows l/4, columns 2(l%4), 2(l%4)+1 (no .trans); the transpose otherwise.
template<class F> static __device__ u32 expect(F W,u32 j,u32 l,u32 tr){
  if(!tr) return W(j*32u+l);
  return half(W,j,2u*(l&3u),l>>2)|(half(W,j,2u*(l&3u)+1u,l>>2)<<16);
}
template<class F> static __device__ bool check(F W,const u32 v[4],u32 l,u32 tr){
  bool bad=false; for(u32 j=0;j<4;j++) bad|=v[j]!=expect(W,j,l,tr); return bad;
}

extern "C" __global__ void fill_src(u32*G,u32 words){u32 i=blockIdx.x*blockDim.x+threadIdx.x; if(i<words) G[i]=mix(i);}

extern "C" __global__ void ldm_litmus(u32*err,const u32*G,u32 chunks,u32 test,u32 tr,u32 bad,u32 rounds,u32 seed){
  extern __shared__ __align__(128) u32 S[]; volatile u32*T=S; u32 t=threadIdx.x,w=t/32,l=t&31,r1=w>>1,k=w&1,wrong=0,checked=0;
  volatile u32*mine=T+128*k+4*l;          // the row this lane writes (writer warps) of tile k
  volatile u32*rd=T+128*k+4*l;            // the row address this lane gives to ldmatrix of tile k
  volatile u32*other=T+128*(k^1)+4*l;     // the same row of the role's other warp's tile (ROLE tests)
  #define SYNC() do{ if(!bad) BAR(1,128); }while(0)
  for(u32 r=0;r<rounds;r++){
    u32 h=mix(seed+r*977u+blockIdx.x*7919u), g=h%chunks, hw=mix(h+w*131071u);
    const u32*s=G+128u*g+4u*l;
    for(u32 q=0;q<4;q++){ mine[q]=oldw(r,(128u*k+4u*l+q)&127u); }   // both roles: tile k fully old (rows of warp w)
    ALL();
    u32 v[4]={0,0,0,0}; bool chk=false, wr=false;
    auto Wsrc=[&](u32 q){return srcw(g,q);}; auto Wold=[&](u32 q){return oldw(r,q);}; auto Wfrs=[&](u32 q){return frsw(r,q);};
    switch(test){
    case LDM_CP_WAIT: // (SrcCpAsync, ldmatrix): the copy is not retired before the barrier
      if(!r1){cp16(mine,s);commit_cp(); if(!bad)wait_cp();}
      BAR(1,128);
      if(r1){ldm(v,rd,tr); wr=check(Wsrc,v,l,tr); chk=true;}
      if(!r1) wait_cp();
      break;
    case LDM_CP_BAR: // (SrcCpAsync, ldmatrix): retired copy, no barrier before the other role's ldmatrix
      if(!r1){jit(hw);cp16(mine,s);commit_cp();wait_cp();}
      SYNC();
      if(r1){ldm(v,rd,tr); wr=check(Wsrc,v,l,tr); chk=true;}
      break;
    case LDM_ST_BAR: // (SrcStore, ldmatrix): generic stores, no barrier before the other role's ldmatrix
      if(!r1){jit(hw); for(u32 q=0;q<4;q++) mine[q]=frsw(r,4u*l+q);}
      SYNC();
      if(r1){ldm(v,rd,tr); wr=check(Wfrs,v,l,tr); chk=true;}
      break;
    case LDM_CP_WAR: // ring overrun: the copy into the slot is issued before the other role's ldmatrix is ordered
      if(r1){jit(hw); ldm(v,rd,tr); wr=check(Wold,v,l,tr); chk=true;}
      SYNC();
      if(!r1){cp16(mine,s);commit_cp();wait_cp();}
      break;
    case LDM_ROLE_CP: // accepted by the monitor, excluded by thread_settled: warp k of role 0 copies and waits, warp k^1 reads
      if(!r1){jit(hw);cp16(mine,s);commit_cp();wait_cp();}
      SYNC();
      if(!r1){ldm(v,other,tr); wr=check(Wsrc,v,l,tr); chk=true;}
      break;
    case LDM_ROLE_ST: // the same with generic stores
      if(!r1){jit(hw); for(u32 q=0;q<4;q++) mine[q]=frsw(r,4u*l+q);}
      SYNC();
      if(!r1){ldm(v,other,tr); wr=check(Wfrs,v,l,tr); chk=true;}
      break;
    }
    wrong+=chk&&wr; checked+=chk;
    ALL();
  }
  atomicAdd(&err[0],wrong); atomicAdd(&err[2],checked);
}
