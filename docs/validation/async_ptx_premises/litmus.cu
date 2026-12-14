// Device litmus for the PTX premises of #1649 PR C: P1 (bar.sync), P2 (bar.sync 0 without a count),
// P5 (%tid.x), and on sm_90a P4 (TMA box bytes) and P3b (wgmma descriptor start address).
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;
#define BAR(id,n) asm volatile("bar.sync %0, %1;"::"r"(id),"r"(n):"memory")
static __device__ u32 mix(u32 x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
static __device__ void spin(u32 n){u64 t=clock64();while(clock64()-t<n);}
// Warp-wide delay, long for about one warp in 16.
static __device__ void jitter(u32 h){spin((h&15)?(h>>8)%600:20000);}
static __device__ u32 nth(u32 m,u32 k){while(k--)m&=m-1;return __ffs(m)-1;}
// P1/P2. Warps of mask[g] (disjoint sets, any warps) use barrier id[g] with count 32*popc(mask[g]); form 1 uses
// "bar.sync 0" for the whole block; form 2 is the control: the first warp of the set skips every barrier and its
// count is left out, so its data is unordered. err[0]: a pre-barrier read saw a post-barrier write or a post-barrier
// read missed a pre-barrier write. err[1]: generations checked.
extern "C" __global__ void bar_order(u32*err,u32 m0,u32 m1,u32 id0,u32 id1,u32 rounds,u32 seed,u32 form){
  extern __shared__ u32 D[]; u32 t=threadIdx.x,w=t/32,l=t&31,bad=0;
  u32 m=(m0>>w&1)?m0:m1,id=(m0>>w&1)?id0:id1; if(!(m>>w&1))return;
  D[t]=t; u32 n=__popc(m)*32; bool skip=form==2&&w==__ffs(m)-1u; if(form==2)n-=32;
  asm volatile("":::"memory");
  #define SYNC() do{ if(form==1) asm volatile("bar.sync 0;":::"memory"); else if(!skip) BAR(id,n); }while(0)
  SYNC();
  for(u32 r=1;r<=rounds;r++){
    u32 hw=mix(seed+r*977+w*131071+blockIdx.x*7919);
    u32 p=nth(m,mix(hw+1)%__popc(m))*32+((l+hw)&31), q=nth(m,mix(hw+2)%__popc(m))*32+((l+(hw>>5))&31);
    jitter(hw); bad+=(D[p]!=(r-1)*4096+p);
    SYNC();
    D[t]=r*4096+t; jitter(mix(hw+3));
    SYNC();
    bad+=(D[q]!=r*4096+q);
  }
  atomicAdd(&err[0],bad); if(l==0)atomicAdd(&err[1],2*rounds);
}
// P1 release count: all W warps of the block arrive once per round at barrier 1 with count 32*k, k | W, so W/k
// generations release. err[0]: a warp was released with fewer than k warps arrived. err[1]: releases that saw exactly
// k arrived (the count, not the block, released it). err[2]: releases.
extern "C" __global__ void bar_count(u32*err,u32 k,u32 rounds,u32 seed){
  extern __shared__ u32 F[]; u32 w=threadIdx.x/32,l=threadIdx.x&31,bad=0,exact=0,n=k*32;
  for(u32 i=0;i<32;i++)if(threadIdx.x==0)F[i]=0; asm volatile("bar.sync 0;":::"memory");
  for(u32 r=1;r<=rounds;r++){
    jitter(mix(seed+r*977+w*131071+blockIdx.x*7919)*(1+w));
    if(l==0)F[w]=r; asm volatile("":::"memory");
    BAR(1,n);
    u32 c=0; for(u32 i=0;i<blockDim.x/32;i++)c+=((volatile u32*)F)[i]==r;
    bad+=c<k; exact+=c==k;
    asm volatile("bar.sync 0;":::"memory");
  }
  atomicAdd(&err[0],bad); atomicAdd(&err[1],exact); atomicAdd(&err[2],rounds);
}
// P5: one increment per (%tid.x); err[0]: wrong ntid or tid out of range.
extern "C" __global__ void tids(u32*err,u32*hist,u32 expect){
  if(blockDim.x!=expect||blockDim.y!=1||blockDim.z!=1||threadIdx.x>=expect)atomicAdd(&err[0],1);
  else atomicAdd(&hist[threadIdx.x],1);
}
#if __CUDA_ARCH__ >= 900
static __device__ bool wait(u32 mb,u32 parity,u64 budget){
  u64 t=clock64(); u32 ok=0;
  do{asm volatile("{.reg .pred P;mbarrier.try_wait.parity.shared::cta.b64 P,[%1],%2;selp.b32 %0,1,0,P;}":"=r"(ok):"r"(mb),"r"(parity):"memory");}while(!ok&&clock64()-t<budget);
  return ok;
}
#define TMA(R,C) "cp.async.bulk.tensor." R ".shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0],[%1," C "],[%2];"
static __device__ void load(u32 rank,u32 dst,u64 map,u32 mb,const int*c){
  switch(rank){
  case 1:asm volatile(TMA("1d","{%3}")::"r"(dst),"l"(map),"r"(mb),"r"(c[0]):"memory");break;
  case 2:asm volatile(TMA("2d","{%3,%4}")::"r"(dst),"l"(map),"r"(mb),"r"(c[0]),"r"(c[1]):"memory");break;
  case 3:asm volatile(TMA("3d","{%3,%4,%5}")::"r"(dst),"l"(map),"r"(mb),"r"(c[0]),"r"(c[1]),"r"(c[2]):"memory");break;
  case 4:asm volatile(TMA("4d","{%3,%4,%5,%6}")::"r"(dst),"l"(map),"r"(mb),"r"(c[0]),"r"(c[1]),"r"(c[2]),"r"(c[3]):"memory");break;
  default:asm volatile(TMA("5d","{%3,%4,%5,%6,%7}")::"r"(dst),"l"(map),"r"(mb),"r"(c[0]),"r"(c[1]),"r"(c[2]),"r"(c[3]),"r"(c[4]):"memory");
  }
}
// P4, one thread. out[0]: expect_tx(bytes) completed. out[1]: the next phase, with no expect_tx, also completes (no
// transaction bytes left over). out[2] control: expect_tx(bytes+16) completed within the budget (must be 0).
// out[3] control: expect_tx(bytes-16) leaves the mbarrier usable with no bytes left over (must be 0; on GH200 the
// launch traps instead, so the runner does it last). phases selects the three mbarrier phases by bit.
// The first box is copied to img.
extern "C" __global__ void tma(u32*out,u32*img,u64 map,u32 rank,u32 bytes,int c0,int c1,int c2,int c3,int c4,u32 phases){
  extern __shared__ __align__(128) unsigned char S[]; int c[5]={c0,c1,c2,c3,c4};
  u32 base; asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%1;cvt.u32.u64 %0,a;}":"=r"(base):"l"((u64)S));
  u32 dst=base+128;
  for(u32 k=0;k<3;k++)if(phases>>k&1){
    u32 mb=base+8*k, want=bytes+(k==1?16:0)-(k==2?16:0);
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;"::"r"(mb):"memory");
    asm volatile("fence.mbarrier_init.release.cluster;":::"memory");
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;"::"r"(mb),"r"(want):"memory");
    load(rank,dst,map,mb,c);
    if(k==0){
      out[0]=wait(mb,0,200000000); for(u32 i=0;i<bytes/4;i++)img[i]=((u32*)(S+128))[i];
      spin(100000); asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(mb):"memory"); out[1]=wait(mb,1,1000000);
    } else if(k==1) out[2]=wait(mb,0,1000000);
    else { bool first=wait(mb,0,1000000); spin(100000);
      asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(mb):"memory"); out[3]=first&&wait(mb,1,1000000); }
  }
}
// P3b, 128 threads. Slot s is at base+off+s*slot (TF32 tiles of 64 rows x 8, no swizzle); its descriptor is
// desc(base+off)+s*(slot>>4), as the staged printer computes it. Value 1+64*s+row (at most 2048, so exact in TF32). which=0: the slot
// is operand A and B is all ones; which=1: the reverse. shift (0 in the test) is the control: it moves the
// descriptor by shift*16 bytes, so the result must be wrong. out: 64x8 results.
extern "C" __global__ void wdesc(float*out,u32 off,u32 slot,u32 slots,u32 s,u32 which,u32 shift){
  extern __shared__ __align__(128) unsigned char S[]; u32 t=threadIdx.x;
  u32 base; asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%1;cvt.u32.u64 %0,a;}":"=r"(base):"l"((u64)S));
  float*ones=(float*)S; u32 area=2048+off; // ones in [0,2048)
  for(u32 i=t;i<512;i+=128)ones[i]=1.f;
  for(u32 i=t;i<(off+slots*slot)/4;i+=128)((float*)(S+2048))[i]=-777.f;
  asm volatile("bar.sync 0;":::"memory");
  for(u32 k=0;k<slots;k++)for(u32 i=t;i<512;i+=128){ // cell (row block, half) of 8 rows x 16 bytes
    u32 rb=i/64,row=rb*8+((i%32)/4); ((float*)(S+area+k*slot))[i]=1.f+64*k+row; }
  asm volatile("bar.sync 0;":::"memory");
  asm volatile("fence.proxy.async;":::"memory");
  const u64 hi=((u64)(128>>4)<<16)|((u64)(256>>4)<<32);
  u64 dbase=hi|((base+area)>>4), d=dbase+(u64)s*(slot>>4)+shift, o=hi|(base>>4), a=which?o:d,b=which?d:o;
  float r[4]={0,0,0,0};
  asm volatile("wgmma.fence.sync.aligned;":::"memory");
  asm volatile("{.reg .pred p;setp.ne.b32 p,%6,0;wgmma.mma_async.sync.aligned.m64n8k8.f32.tf32.tf32 {%0,%1,%2,%3},%4,%5,p,1,1;}"
    :"+f"(r[0]),"+f"(r[1]),"+f"(r[2]),"+f"(r[3]):"l"(a),"l"(b),"r"(0):"memory");
  asm volatile("wgmma.commit_group.sync.aligned;":::"memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;":::"memory");
  for(int i=0;i<4;i++)out[t*4+i]=r[i];
}
#endif
