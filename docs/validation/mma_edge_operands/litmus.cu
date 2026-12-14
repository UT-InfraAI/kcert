// Edge-operand litmus for the MMA envelope premises (#1648). One instruction per tile on caller-supplied words.
// A is [m][K], B is [n][K] (K-major), C and D are [m][n] FP32 words. Built for sm_80 (mma.sync only) and sm_90a.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64; typedef uint16_t u16; typedef uint8_t u8;
#define SEEDS(M) unsigned l=threadIdx.x%32,row=(threadIdx.x/32)*16+l/4,col=(l%4)*2; \
  a+=(size_t)blockIdx.x*M*K; b+=(size_t)blockIdx.x*8*K; c+=(size_t)blockIdx.x*M*8; out+=(size_t)blockIdx.x*M*8; \
  unsigned lo=row*8+col,hi=lo+64; float d0=__uint_as_float(c[lo]),d1=__uint_as_float(c[lo+1]),d2=__uint_as_float(c[hi]),d3=__uint_as_float(c[hi+1]);
#define STORE out[lo]=__float_as_uint(d0);out[lo+1]=__float_as_uint(d1);out[hi]=__float_as_uint(d2);out[hi+1]=__float_as_uint(d3);
__device__ u32 pair(const u16*w){return (u32)w[0]|((u32)w[1]<<16);}
extern "C" __global__ void bf16_sync(const u16*a,const u16*b,const u32*c,u32*out){
  const unsigned K=16; SEEDS(16)
  u32 a0=pair(a+row*K+col),a1=pair(a+(row+8)*K+col),a2=pair(a+row*K+col+8),a3=pair(a+(row+8)*K+col+8),b0=pair(b+row*K+col),b1=pair(b+row*K+col+8);
  asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%0,%1,%2,%3},{%4,%5,%6,%7},{%8,%9},{%0,%1,%2,%3};"
    :"+f"(d0),"+f"(d1),"+f"(d2),"+f"(d3):"r"(a0),"r"(a1),"r"(a2),"r"(a3),"r"(b0),"r"(b1));
  STORE
}
// Positive control: the instruction that #1026 found to violate its envelope on subnormal operands.
extern "C" __global__ void tf32_sync(const u32*a,const u32*b,const u32*c,u32*out){
  const unsigned K=8; SEEDS(16) unsigned t=l%4;
  u32 a0=a[row*K+t],a1=a[(row+8)*K+t],a2=a[row*K+t+4],a3=a[(row+8)*K+t+4],b0=b[row*K+t],b1=b[row*K+t+4];
  asm volatile("mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 {%0,%1,%2,%3},{%4,%5,%6,%7},{%8,%9},{%0,%1,%2,%3};"
    :"+f"(d0),"+f"(d1),"+f"(d2),"+f"(d3):"r"(a0),"r"(a1),"r"(a2),"r"(a3),"r"(b0),"r"(b1));
  STORE
}
#if __CUDA_ARCH__>=900 || !defined(__CUDA_ARCH__)
#ifdef HOPPER
__device__ u64 desc(const void*p){u32 s=(u32)__cvta_generic_to_shared(p);return (u64)((s&0x3ffff)>>4)|((u64)1<<16)|((u64)64<<32)|((u64)1<<62);}
// 32 bytes of K per row, 128-byte rows, 128-byte swizzle, as the printed BF16 and FP8 kernels stage them.
#define WG(NAME,T,KK,INSN) extern "C" __global__ void NAME(const T*a,const T*b,const u32*c,u32*out){ \
  const unsigned K=KK; SEEDS(64) __shared__ __align__(1024) u8 S[72*128]; \
  for(unsigned i=threadIdx.x;i<64*K;i+=128){unsigned r=i/K,y=(i%K)*sizeof(T);*(T*)(S+r*128+(y^((r%8)*16)))=a[i];} \
  for(unsigned i=threadIdx.x;i<8*K;i+=128){unsigned r=i/K,y=(i%K)*sizeof(T);*(T*)(S+(64+r)*128+(y^((r%8)*16)))=b[i];} \
  __syncthreads(); asm volatile("fence.proxy.async.shared::cta;":::"memory"); __syncthreads(); u64 da=desc(S),db=desc(S+64*128); \
  asm volatile("wgmma.fence.sync.aligned;":::"memory"); \
  asm volatile("{.reg .pred p;setp.ne.u32 p,1,0;wgmma.mma_async.sync.aligned." INSN ";}":"+f"(d0),"+f"(d1),"+f"(d2),"+f"(d3):"l"(da),"l"(db):"memory"); \
  asm volatile("wgmma.commit_group.sync.aligned;wgmma.wait_group.sync.aligned 0;":::"memory"); STORE }
#define R "{%0,%1,%2,%3},%4,%5,p,1,1"
WG(bf16_wgmma,u16,16,"m64n8k16.f32.bf16.bf16 " R ",0,0")
WG(e4m3,u8,32,"m64n8k32.f32.e4m3.e4m3 " R)
WG(e5m2,u8,32,"m64n8k32.f32.e5m2.e5m2 " R)
WG(e4m3xe5m2,u8,32,"m64n8k32.f32.e4m3.e5m2 " R)
WG(e5m2xe4m3,u8,32,"m64n8k32.f32.e5m2.e4m3 " R)
#endif
#endif
