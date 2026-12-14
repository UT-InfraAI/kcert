// TMA im2col litmus (#1648) for tma_im2col_conformance and tma_im2col5_conformance. sm_90a. One block per load.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;
static __device__ bool wait(u32 mb,u32 par,u32 budget){
  for(u32 i=0;i<budget;i++){u32 d; asm volatile("{.reg .pred p;mbarrier.try_wait.parity.shared::cta.b64 p,[%1],%2;selp.u32 %0,1,0,p;}":"=r"(d):"r"(mb),"r"(par):"memory"); if(d)return true;}
  return false;
}
static __device__ void spin(u32 n){for(u32 i=0;i<n;i++)asm volatile("":::"memory");}
#define LD "cp.async.bulk.tensor."
#define MODE ".shared::cluster.global.im2col.mbarrier::complete_tx::bytes "
static __device__ void load(u32 rank,u32 dst,u64 map,u32 mb,const int*c){ // c: c,w,h,d,n,ow,oh,od
  uint16_t ow=c[5],oh=c[6],od=c[7];
  if(rank==4)asm volatile(LD "4d" MODE "[%0],[%1,{%2,%3,%4,%5}],[%6],{%7,%8};"::"r"(dst),"l"(map),"r"(c[0]),"r"(c[1]),"r"(c[2]),"r"(c[4]),"r"(mb),"h"(ow),"h"(oh):"memory");
  else asm volatile(LD "5d" MODE "[%0],[%1,{%2,%3,%4,%5,%6}],[%7],{%8,%9,%10};"::"r"(dst),"l"(map),"r"(c[0]),"r"(c[1]),"r"(c[2]),"r"(c[3]),"r"(c[4]),"r"(mb),"h"(ow),"h"(oh),"h"(od):"memory");
}
// L: 9 ints per block (c,w,h,d,n,ow,oh,od,page). The box goes to the 1024-byte page `page` of shared memory.
// out[4*block]: 0: expect_tx(128*pixels) completed. 1: the next phase, with no expect_tx, also completes (no bytes left
// over). 2 (mode 1, control): expect_tx(128*pixels+16) completed; must be 0. 3: words outside the box that changed.
// mode 2 (control, may trap): expect_tx(128*pixels-16) leaves a usable mbarrier in out[0]; must not be 1.
extern "C" __global__ void im2col(u32*out,u32*img,u64 map,const int*L,u32 rank,u32 pixels,u32 pages,u32 mode){
  extern __shared__ __align__(1024) unsigned char S[]; L+=9*blockIdx.x; out+=4*blockIdx.x; img+=(size_t)blockIdx.x*8192;
  u32 base=(u32)__cvta_generic_to_shared(S),t=threadIdx.x; u32 al=(1024-base%1024)%1024; u32*W=(u32*)(S+al); base+=al;
  u32 bytes=128*pixels,dst=base+1024*L[8],mb=base+1024*pages,words=256*pages,lo=256*L[8],hi=lo+32*pixels;
  for(u32 i=t;i<words;i+=blockDim.x)W[i]=0xffffffffu;
  if(t==0){asm volatile("mbarrier.init.shared::cta.b64 [%0],1;"::"r"(mb):"memory");asm volatile("mbarrier.init.shared::cta.b64 [%0],1;"::"r"(mb+8):"memory");
    asm volatile("fence.mbarrier_init.release.cluster;":::"memory");}
  __syncthreads(); asm volatile("fence.proxy.async.shared::cta;":::"memory"); __syncthreads();
  if(t==0){asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;"::"r"(mb),"r"(bytes-(mode==2?16:0)):"memory"); load(rank,dst,map,mb,L);}
  bool ok=wait(mb,0,mode==2?1000000u:100000000u);
  if(mode==2){ if(t==0){spin(100000);asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(mb):"memory");out[0]=ok&&wait(mb,1,1000000);} return; }
  if(ok){ u32 bad=0; for(u32 i=t;i<words;i+=blockDim.x){ if(i>=lo&&i<hi)img[i-lo]=W[i]; else bad+=W[i]!=0xffffffffu; } if(bad)atomicAdd(out+3,bad); }
  __syncthreads();
  if(t==0){ out[0]=ok; asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(mb):"memory"); out[1]=wait(mb,1,1000000);
    if(mode==1){ asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;"::"r"(mb+8),"r"(bytes+16):"memory"); load(rank,dst,map,mb+8,L); out[2]=wait(mb+8,0,200000); } }
}
