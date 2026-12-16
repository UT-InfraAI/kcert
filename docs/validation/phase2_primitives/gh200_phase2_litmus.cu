// Reproducible Hopper GH200 (sm_90a) litmus suite for Phase 2 hardware primitives:
//   1. stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16 (+ ldmatrix round-trip & negative controls)
//   2. mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 (h100_mma_half_envelope_parameters, 19 allowances)
//   3. wgmma.mma_async.sync.aligned.m64n64k16.f32.f16.f16 (h100_wgmma_fp16_parameters + subnormal negative control)
//   4. wgmma.mma_async.sync.aligned.{m64n64k32,m64n8k32}.f32.{e5m2.e5m2,e4m3.e5m2,e5m2.e4m3}
//      (fp8_mma_error with adversarial subnormal & truncation-pileup tiles)
//   5. redux.sync.{add,min,max}.{u32,s32} (+ s32 vs u32 negative controls on INT_MIN/0xffffffff)
//
// Build & run on GH200/H100 (sm_90a):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false gh200_phase2_litmus.cu -o gh200_phase2_litmus
//   ./gh200_phase2_litmus
//
// Compile-verify locally (without Hopper hardware):
//   nvcc -arch=compute_90a -O3 -ptx gh200_phase2_litmus.cu -o gh200_phase2_litmus.ptx
//   ptxas -arch=sm_90a -O3 --fmad=false gh200_phase2_litmus.ptx -o gh200_phase2_litmus.cubin
#include <cuda_runtime.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>

using u8  = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i32 = int32_t;
using i128 = __int128_t;

#define CUDA_CHECK(call) do {                                             \
  cudaError_t err__ = (call);                                             \
  if (err__ != cudaSuccess) {                                             \
    std::fprintf(stderr, "CUDA error %s at line %d\n",                    \
                 cudaGetErrorString(err__), __LINE__);                    \
    std::exit(1);                                                         \
  }                                                                       \
} while (0)

static u32 splitmix32(u64& state) {
  u64 z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return static_cast<u32>(z ^ (z >> 31));
}

// ============================================================================
// 1. stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16
//    Matches src/spec/target/PtxStMatrix.v (128B swizzle: addr ^ (((addr/128)%8)*16)).
// ============================================================================

static __device__ __host__ inline u32 swizzle128_row_off(u32 row) {
  return (row * 128u) ^ ((row & 7u) * 16u);
}

static __device__ inline u32 smem_u32_addr(const void* p) {
  return static_cast<u32>(__cvta_generic_to_shared(p));
}

template <int NUM, bool TRANS, bool BAD_TRANS, bool BAD_SWIZZLE>
__global__ void stmatrix_litmus_kernel(
    const u32* __restrict__ in_regs,
    u16* __restrict__ out_smem,
    u32* __restrict__ out_regs) {
  __shared__ __align__(1024) u8 smem[32 * 128];
  u32 lane = threadIdx.x & 31u;

  for (u32 i = lane; i < 32u * 64u; i += 32u) {
    reinterpret_cast<u16*>(smem)[i] = 0xdead;
  }
  __syncwarp();

  u32 r[4] = {0, 0, 0, 0};
  for (int m = 0; m < NUM; ++m) r[m] = in_regs[lane * 4 + m];

  // Row pointer for stmatrix: valid lanes 0..(8*NUM-1) get 128B-swizzled row addresses.
  u32 eff_row = lane < static_cast<u32>(8 * NUM) ? lane : 0u;
  u32 st_addr = smem_u32_addr(smem + swizzle128_row_off(eff_row));
  u32 ld_off = BAD_SWIZZLE ? (eff_row * 128u) : swizzle128_row_off(eff_row);
  u32 ld_addr = smem_u32_addr(smem + ld_off);

#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900
  if constexpr (NUM == 1 && !TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x1.shared.b16 [%0], {%1};" :: "r"(st_addr), "r"(r[0]) : "memory");
  } else if constexpr (NUM == 1 && TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x1.trans.shared.b16 [%0], {%1};" :: "r"(st_addr), "r"(r[0]) : "memory");
  } else if constexpr (NUM == 2 && !TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x2.shared.b16 [%0], {%1, %2};" :: "r"(st_addr), "r"(r[0]), "r"(r[1]) : "memory");
  } else if constexpr (NUM == 2 && TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x2.trans.shared.b16 [%0], {%1, %2};" :: "r"(st_addr), "r"(r[0]), "r"(r[1]) : "memory");
  } else if constexpr (NUM == 4 && !TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x4.shared.b16 [%0], {%1, %2, %3, %4};"
                 :: "r"(st_addr), "r"(r[0]), "r"(r[1]), "r"(r[2]), "r"(r[3]) : "memory");
  } else if constexpr (NUM == 4 && TRANS) {
    asm volatile("stmatrix.sync.aligned.m8n8.x4.trans.shared.b16 [%0], {%1, %2, %3, %4};"
                 :: "r"(st_addr), "r"(r[0]), "r"(r[1]), "r"(r[2]), "r"(r[3]) : "memory");
  }
#endif
  __syncwarp();

  // Dump raw SMEM halfwords for host verification against PtxStMatrix.v spec.
  for (u32 i = lane; i < 32u * 64u; i += 32u) {
    out_smem[i] = reinterpret_cast<const u16*>(smem)[i];
  }

  // Round-trip via ldmatrix (optionally flipping .trans or dropping swizzle for negative controls).
  constexpr bool LD_TRANS = BAD_TRANS ? !TRANS : TRANS;
  u32 d[4] = {0, 0, 0, 0};
  if constexpr (NUM == 1 && !LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%0}, [%1];" : "=r"(d[0]) : "r"(ld_addr) : "memory");
  } else if constexpr (NUM == 1 && LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x1.trans.shared.b16 {%0}, [%1];" : "=r"(d[0]) : "r"(ld_addr) : "memory");
  } else if constexpr (NUM == 2 && !LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%0, %1}, [%2];" : "=r"(d[0]), "=r"(d[1]) : "r"(ld_addr) : "memory");
  } else if constexpr (NUM == 2 && LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16 {%0, %1}, [%2];" : "=r"(d[0]), "=r"(d[1]) : "r"(ld_addr) : "memory");
  } else if constexpr (NUM == 4 && !LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0, %1, %2, %3}, [%4];"
                 : "=r"(d[0]), "=r"(d[1]), "=r"(d[2]), "=r"(d[3]) : "r"(ld_addr) : "memory");
  } else if constexpr (NUM == 4 && LD_TRANS) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%0, %1, %2, %3}, [%4];"
                 : "=r"(d[0]), "=r"(d[1]), "=r"(d[2]), "=r"(d[3]) : "r"(ld_addr) : "memory");
  }

  for (int m = 0; m < NUM; ++m) out_regs[lane * 4 + m] = d[m];
}

struct StMatrixResult {
  u64 smem_mm;
  u64 roundtrip_mm;
};

template <int NUM, bool TRANS, bool BAD_TRANS, bool BAD_SWIZZLE>
static StMatrixResult run_stmatrix_case(const std::vector<u32>& h_in, u32* d_in, u16* d_smem, u32* d_out) {
  CUDA_CHECK(cudaMemcpy(d_in, h_in.data(), 32 * 4 * sizeof(u32), cudaMemcpyHostToDevice));
  stmatrix_litmus_kernel<NUM, TRANS, BAD_TRANS, BAD_SWIZZLE><<<1, 32>>>(d_in, d_smem, d_out);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());

  std::vector<u16> h_smem(32 * 64);
  std::vector<u32> h_out(32 * 4);
  CUDA_CHECK(cudaMemcpy(h_smem.data(), d_smem, h_smem.size() * sizeof(u16), cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_out.data(), d_out, h_out.size() * sizeof(u32), cudaMemcpyDeviceToHost));

  // Verify exact SMEM byte placement against PtxStMatrix.v (stmatrix_lane_to_mrc + stmatrix_smem_addr).
  u64 smem_mm = 0;
  for (u32 lane = 0; lane < 32; ++lane) {
    for (int m = 0; m < NUM; ++m) {
      u32 word = h_in[lane * 4 + m];
      for (u32 half = 0; half < 2; ++half) {
        u16 expected = static_cast<u16>((word >> (16u * half)) & 0xffffu);
        u32 r = TRANS ? (2u * (lane & 3u) + half) : (lane >> 2);
        u32 c = TRANS ? (lane >> 2) : (2u * (lane & 3u) + half);
        u32 t = static_cast<u32>(8 * m) + r;
        u32 byte_off = (BAD_SWIZZLE ? (t * 128u) : swizzle128_row_off(t)) + 2u * c;
        if (h_smem[byte_off / 2u] != expected) ++smem_mm;
      }
    }
  }

  u64 rt_mm = 0;
  for (u32 lane = 0; lane < 32; ++lane) {
    for (int m = 0; m < NUM; ++m) {
      if (h_out[lane * 4 + m] != h_in[lane * 4 + m]) ++rt_mm;
    }
  }
  return {smem_mm, rt_mm};
}

// ============================================================================
// 2. Hopper FP16 MMA 19-allowance envelope (mma.sync.aligned.m16n8k16.f16)
//    Exact integer lattice of 2^-48 matching h100_mma_half_envelope_parameters.
// ============================================================================

static __device__ inline u32 pair_u16(u16 lo, u16 hi) {
  return static_cast<u32>(lo) | (static_cast<u32>(hi) << 16);
}

__global__ void mma_fp16_kernel(
    const u16* __restrict__ a,
    const u16* __restrict__ b,
    const u16* __restrict__ c,
    u16* __restrict__ d) {
  u32 tile = blockIdx.x;
  u32 group = threadIdx.x >> 2;
  u32 th = threadIdx.x & 3u;
  a += static_cast<size_t>(tile) * 256;
  b += static_cast<size_t>(tile) * 128;
  c += static_cast<size_t>(tile) * 128;
  d += static_cast<size_t>(tile) * 128;

  u32 a0 = pair_u16(a[group * 16 + th * 2], a[group * 16 + th * 2 + 1]);
  u32 a1 = pair_u16(a[(group + 8) * 16 + th * 2], a[(group + 8) * 16 + th * 2 + 1]);
  u32 a2 = pair_u16(a[group * 16 + th * 2 + 8], a[group * 16 + th * 2 + 9]);
  u32 a3 = pair_u16(a[(group + 8) * 16 + th * 2 + 8], a[(group + 8) * 16 + th * 2 + 9]);
  u32 b0 = pair_u16(b[(th * 2) * 8 + group], b[(th * 2 + 1) * 8 + group]);
  u32 b1 = pair_u16(b[(th * 2 + 8) * 8 + group], b[(th * 2 + 9) * 8 + group]);
  u32 c0 = pair_u16(c[group * 8 + th * 2], c[group * 8 + th * 2 + 1]);
  u32 c1 = pair_u16(c[(group + 8) * 8 + th * 2], c[(group + 8) * 8 + th * 2 + 1]);
  u32 d0 = 0, d1 = 0;
  asm volatile(
      "mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 "
      "{%0, %1}, {%2, %3, %4, %5}, {%6, %7}, {%8, %9};"
      : "=r"(d0), "=r"(d1)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1), "r"(c0), "r"(c1));
  d[group * 8 + th * 2] = static_cast<u16>(d0);
  d[group * 8 + th * 2 + 1] = static_cast<u16>(d0 >> 16);
  d[(group + 8) * 8 + th * 2] = static_cast<u16>(d1);
  d[(group + 8) * 8 + th * 2 + 1] = static_cast<u16>(d1 >> 16);
}

static bool fp16_is_zero_or_normal(u16 raw) {
  u32 exp = (raw >> 10) & 31u;
  u32 frac = raw & 1023u;
  if (exp == 31u) return false;
  if (exp == 0u && frac != 0u) return false;
  return true;
}

static bool fp16_is_finite(u16 raw) {
  return ((raw >> 10) & 31u) != 31u;
}

// Exact integer units of 2^-24 for finite Binary16.
static int64_t fp16_units_2m24(u16 raw) {
  u32 sign = (raw >> 15) & 1u;
  u32 exp = (raw >> 10) & 31u;
  u32 frac = raw & 1023u;
  int64_t mag = (exp == 0u) ? static_cast<int64_t>(frac)
                            : (static_cast<int64_t>(1024 + frac) << (exp - 1));
  return sign ? -mag : mag;
}

static double fp16_to_double(u16 raw) {
  return std::ldexp(static_cast<double>(fp16_units_2m24(raw)), -24);
}

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

// Exact integer accumulation_error_budget (AccumulationBudget.v) in i128.
static i128 acc_budget_i128(int steps, i128 denom, i128 noise, i128 norm) {
  i128 prev = 0;
  for (int s = 0; s < steps; ++s) {
    i128 num = norm + prev;
    i128 ceil_div = (num + denom - 1) / denom;
    prev = prev + ceil_div + noise;
  }
  return prev;
}

// Double-precision accumulation_error_budget (exact enough for ratio / check; exact i128 used for FP16 MMA).
static double acc_budget_f64(int steps, double denom, double flush_noise, double norm) {
  double prev = 0.0;
  for (int s = 0; s < steps; ++s) {
    prev = prev + (norm + prev) / denom + flush_noise;
  }
  return prev;
}

// ============================================================================
// 3 & 4. Hopper wgmma.mma_async (FP16 m64n64k16, FP8 m64n64k32 & m64n8k32)
//    128B-swizzled K-major SMEM layout (32B per row inside 128B-strided rows).
// ============================================================================

static __device__ inline u64 wgmma_desc_sw128(const void* ptr) {
  u32 s = static_cast<u32>(__cvta_generic_to_shared(ptr));
  return static_cast<u64>((s & 0x3ffffu) >> 4) | (1ULL << 16) | (64ULL << 32) | (1ULL << 62);
}

#define WGMMA_OUT_64_REGS \
  "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15," \
  "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}"

#define WGMMA_OUT_64_BIND \
  "+f"(d[0]),"+f"(d[1]),"+f"(d[2]),"+f"(d[3]),"+f"(d[4]),"+f"(d[5]),"+f"(d[6]),"+f"(d[7]), \
  "+f"(d[8]),"+f"(d[9]),"+f"(d[10]),"+f"(d[11]),"+f"(d[12]),"+f"(d[13]),"+f"(d[14]),"+f"(d[15]), \
  "+f"(d[16]),"+f"(d[17]),"+f"(d[18]),"+f"(d[19]),"+f"(d[20]),"+f"(d[21]),"+f"(d[22]),"+f"(d[23]), \
  "+f"(d[24]),"+f"(d[25]),"+f"(d[26]),"+f"(d[27]),"+f"(d[28]),"+f"(d[29]),"+f"(d[30]),"+f"(d[31])

#define DEFINE_WGMMA_M64N64(NAME, T, KK, INSN_SUFFIX) \
__global__ void NAME(const T* __restrict__ a, const T* __restrict__ b, \
                     const u32* __restrict__ c, u32* __restrict__ out) { \
  constexpr u32 K = KK; \
  a += static_cast<size_t>(blockIdx.x) * 64 * K; \
  b += static_cast<size_t>(blockIdx.x) * 64 * K; \
  c += static_cast<size_t>(blockIdx.x) * 64 * 64; \
  out += static_cast<size_t>(blockIdx.x) * 64 * 64; \
  __shared__ __align__(1024) u8 S[128 * 128]; \
  for (u32 i = threadIdx.x; i < 64u * K; i += 128u) { \
    u32 r = i / K, y = (i % K) * static_cast<u32>(sizeof(T)); \
    *reinterpret_cast<T*>(S + r * 128u + (y ^ ((r & 7u) * 16u))) = a[i]; \
  } \
  for (u32 i = threadIdx.x; i < 64u * K; i += 128u) { \
    u32 r = i / K, y = (i % K) * static_cast<u32>(sizeof(T)); \
    *reinterpret_cast<T*>(S + (64u + r) * 128u + (y ^ ((r & 7u) * 16u))) = b[i]; \
  } \
  __syncthreads(); \
  u32 lane = threadIdx.x & 31u; \
  u32 row0 = (threadIdx.x >> 5) * 16u + (lane >> 2); \
  u32 col0 = (lane & 3u) * 2u; \
  float d[32]; \
  for (u32 g = 0; g < 8u; ++g) { \
    u32 lo = row0 * 64u + g * 8u + col0; \
    u32 hi = (row0 + 8u) * 64u + g * 8u + col0; \
    d[4 * g + 0] = __uint_as_float(c[lo]); \
    d[4 * g + 1] = __uint_as_float(c[lo + 1]); \
    d[4 * g + 2] = __uint_as_float(c[hi]); \
    d[4 * g + 3] = __uint_as_float(c[hi + 1]); \
  } \
  u64 da = wgmma_desc_sw128(S); \
  u64 db = wgmma_desc_sw128(S + 64u * 128u); \
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory"); \
  __syncthreads(); \
  asm volatile("wgmma.fence.sync.aligned;" ::: "memory"); \
  asm volatile("{.reg .pred p; setp.ne.u32 p, 1, 0; " \
               "wgmma.mma_async.sync.aligned." INSN_SUFFIX ";}" \
               : WGMMA_OUT_64_BIND : "l"(da), "l"(db) : "memory"); \
  asm volatile("wgmma.commit_group.sync.aligned; wgmma.wait_group.sync.aligned 0;" ::: "memory"); \
  for (u32 g = 0; g < 8u; ++g) { \
    u32 lo = row0 * 64u + g * 8u + col0; \
    u32 hi = (row0 + 8u) * 64u + g * 8u + col0; \
    out[lo] = __float_as_uint(d[4 * g + 0]); \
    out[lo + 1] = __float_as_uint(d[4 * g + 1]); \
    out[hi] = __float_as_uint(d[4 * g + 2]); \
    out[hi + 1] = __float_as_uint(d[4 * g + 3]); \
  } \
}

#define DEFINE_WGMMA_M64N8(NAME, T, KK, INSN_SUFFIX) \
__global__ void NAME(const T* __restrict__ a, const T* __restrict__ b, \
                     const u32* __restrict__ c, u32* __restrict__ out) { \
  constexpr u32 K = KK; \
  a += static_cast<size_t>(blockIdx.x) * 64 * K; \
  b += static_cast<size_t>(blockIdx.x) * 8 * K; \
  c += static_cast<size_t>(blockIdx.x) * 64 * 8; \
  out += static_cast<size_t>(blockIdx.x) * 64 * 8; \
  __shared__ __align__(1024) u8 S[72 * 128]; \
  for (u32 i = threadIdx.x; i < 64u * K; i += 128u) { \
    u32 r = i / K, y = (i % K) * static_cast<u32>(sizeof(T)); \
    *reinterpret_cast<T*>(S + r * 128u + (y ^ ((r & 7u) * 16u))) = a[i]; \
  } \
  for (u32 i = threadIdx.x; i < 8u * K; i += 128u) { \
    u32 r = i / K, y = (i % K) * static_cast<u32>(sizeof(T)); \
    *reinterpret_cast<T*>(S + (64u + r) * 128u + (y ^ ((r & 7u) * 16u))) = b[i]; \
  } \
  __syncthreads(); \
  u32 lane = threadIdx.x & 31u; \
  u32 row0 = (threadIdx.x >> 5) * 16u + (lane >> 2); \
  u32 col0 = (lane & 3u) * 2u; \
  u32 lo = row0 * 8u + col0; \
  u32 hi = (row0 + 8u) * 8u + col0; \
  float d0 = __uint_as_float(c[lo]); \
  float d1 = __uint_as_float(c[lo + 1]); \
  float d2 = __uint_as_float(c[hi]); \
  float d3 = __uint_as_float(c[hi + 1]); \
  u64 da = wgmma_desc_sw128(S); \
  u64 db = wgmma_desc_sw128(S + 64u * 128u); \
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory"); \
  __syncthreads(); \
  asm volatile("wgmma.fence.sync.aligned;" ::: "memory"); \
  asm volatile("{.reg .pred p; setp.ne.u32 p, 1, 0; " \
               "wgmma.mma_async.sync.aligned." INSN_SUFFIX ";}" \
               : "+f"(d0), "+f"(d1), "+f"(d2), "+f"(d3) : "l"(da), "l"(db) : "memory"); \
  asm volatile("wgmma.commit_group.sync.aligned; wgmma.wait_group.sync.aligned 0;" ::: "memory"); \
  out[lo] = __float_as_uint(d0); \
  out[lo + 1] = __float_as_uint(d1); \
  out[hi] = __float_as_uint(d2); \
  out[hi + 1] = __float_as_uint(d3); \
}

#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 900 || !defined(__CUDA_ARCH__)
DEFINE_WGMMA_M64N64(wgmma_fp16_m64n64k16, u16, 16,
                    "m64n64k16.f32.f16.f16 " WGMMA_OUT_64_REGS ", %32, %33, p, 1, 1, 0, 0")
DEFINE_WGMMA_M64N64(wgmma_e5m2_e5m2_m64n64k32, u8, 32,
                    "m64n64k32.f32.e5m2.e5m2 " WGMMA_OUT_64_REGS ", %32, %33, p, 1, 1")
DEFINE_WGMMA_M64N64(wgmma_e4m3_e5m2_m64n64k32, u8, 32,
                    "m64n64k32.f32.e4m3.e5m2 " WGMMA_OUT_64_REGS ", %32, %33, p, 1, 1")
DEFINE_WGMMA_M64N64(wgmma_e5m2_e4m3_m64n64k32, u8, 32,
                    "m64n64k32.f32.e5m2.e4m3 " WGMMA_OUT_64_REGS ", %32, %33, p, 1, 1")
DEFINE_WGMMA_M64N8(wgmma_e5m2_e5m2_m64n8k32, u8, 32,
                   "m64n8k32.f32.e5m2.e5m2 {%0,%1,%2,%3}, %4, %5, p, 1, 1")
DEFINE_WGMMA_M64N8(wgmma_e4m3_e5m2_m64n8k32, u8, 32,
                   "m64n8k32.f32.e4m3.e5m2 {%0,%1,%2,%3}, %4, %5, p, 1, 1")
DEFINE_WGMMA_M64N8(wgmma_e5m2_e4m3_m64n8k32, u8, 32,
                   "m64n8k32.f32.e5m2.e4m3 {%0,%1,%2,%3}, %4, %5, p, 1, 1")
#endif

// ============================================================================
// 5. redux.sync.{add,min,max}.{u32,s32}
// ============================================================================

__global__ void redux_kernel(
    const u32* __restrict__ in,
    u32* __restrict__ out_au,
    u32* __restrict__ out_minu,
    u32* __restrict__ out_maxu,
    u32* __restrict__ out_as,
    u32* __restrict__ out_mins,
    u32* __restrict__ out_maxs,
    int num_warps) {
  int idx = blockIdx.x * blockDim.x + threadIdx.x;
  if (idx / 32 >= num_warps) return;
  u32 v = in[idx];
  i32 sv = static_cast<i32>(v);
  u32 r_au, r_minu, r_maxu;
  i32 r_as, r_mins, r_maxs;
  asm volatile("redux.sync.add.u32 %0, %1, 0xffffffff;" : "=r"(r_au) : "r"(v));
  asm volatile("redux.sync.min.u32 %0, %1, 0xffffffff;" : "=r"(r_minu) : "r"(v));
  asm volatile("redux.sync.max.u32 %0, %1, 0xffffffff;" : "=r"(r_maxu) : "r"(v));
  asm volatile("redux.sync.add.s32 %0, %1, 0xffffffff;" : "=r"(r_as) : "r"(sv));
  asm volatile("redux.sync.min.s32 %0, %1, 0xffffffff;" : "=r"(r_mins) : "r"(sv));
  asm volatile("redux.sync.max.s32 %0, %1, 0xffffffff;" : "=r"(r_maxs) : "r"(sv));
  out_au[idx] = r_au;
  out_minu[idx] = r_minu;
  out_maxu[idx] = r_maxu;
  out_as[idx] = static_cast<u32>(r_as);
  out_mins[idx] = static_cast<u32>(r_mins);
  out_maxs[idx] = static_cast<u32>(r_maxs);
}

// ============================================================================
// FP8 & FP32 host codecs matching MmaFp8Numerics.v
// ============================================================================

enum class Fp8Fmt { E4M3, E5M2 };

static double fp8_decode(Fp8Fmt fmt, u8 raw) {
  int sign = (raw >> 7) & 1;
  double mag = 0.0;
  if (fmt == Fp8Fmt::E4M3) {
    int exp = (raw >> 3) & 15;
    int mant = raw & 7;
    mag = (exp == 0) ? std::ldexp(static_cast<double>(mant), -9)
                     : std::ldexp(static_cast<double>(8 + mant), exp - 10);
  } else {
    int exp = (raw >> 2) & 31;
    int mant = raw & 3;
    mag = (exp == 0) ? std::ldexp(static_cast<double>(mant), -16)
                     : std::ldexp(static_cast<double>(4 + mant), exp - 17);
  }
  return sign ? -mag : mag;
}

// Nominal binade 2^e matching fp8_word_binade in MmaFp8Numerics.v.
static double fp8_binade(Fp8Fmt fmt, u8 raw) {
  if (fmt == Fp8Fmt::E4M3) {
    int exp = (raw >> 3) & 15;
    int eff = exp < 1 ? 1 : exp;
    return std::ldexp(1.0, eff - 7);
  } else {
    int exp = (raw >> 2) & 31;
    int eff = exp < 1 ? 1 : exp;
    return std::ldexp(1.0, eff - 15);
  }
}

static double f32_binade(u32 bits) {
  int exp = static_cast<int>((bits >> 23) & 0xffu);
  int eff = exp < 1 ? 1 : exp;
  return std::ldexp(1.0, eff - 127);
}

static u8 fp8_random_finite(Fp8Fmt fmt, u64& rng, int mode) {
  u32 r = splitmix32(rng);
  u8 sign = static_cast<u8>((r & 1u) << 7);
  if (fmt == Fp8Fmt::E4M3) {
    int exp = 0, mant = 0;
    if (mode == 0) { exp = 7; mant = 0; }                              // +/- 1.0
    else if (mode == 1) { exp = 0; mant = static_cast<int>(1 + (r >> 1) % 7); }  // subnormal
    else if (mode == 2) { exp = static_cast<int>((r >> 1) % 16); mant = static_cast<int>((r >> 5) & 7); if (exp == 15 && mant == 7) mant = 6; }
    else { exp = static_cast<int>(4 + (r >> 1) % 8); mant = static_cast<int>((r >> 5) & 7); }
    return static_cast<u8>(sign | (exp << 3) | mant);
  } else {
    int exp = 0, mant = 0;
    if (mode == 0) { exp = 15; mant = 0; }                             // +/- 1.0
    else if (mode == 1) { exp = 0; mant = static_cast<int>(1 + (r >> 1) % 3); }  // subnormal
    else if (mode == 2) { exp = static_cast<int>((r >> 1) % 31); mant = static_cast<int>((r >> 6) & 3); }
    else { exp = static_cast<int>(10 + (r >> 1) % 12); mant = static_cast<int>((r >> 6) & 3); }
    return static_cast<u8>(sign | (exp << 2) | mant);
  }
}

static u32 f32_to_bits(float x) {
  u32 b;
  std::memcpy(&b, &x, sizeof(b));
  return b;
}

static float bits_to_f32(u32 b) {
  float x;
  std::memcpy(&x, &b, sizeof(x));
  return x;
}

// ============================================================================
// Host evaluators for each primitive family
// ============================================================================

struct WgmmaFp8Summary {
  u64 total_outputs = 0;
  u64 guarded_outputs = 0;
  u64 violations = 0;
  double worst_rel_vs_norm = 0.0;
  double worst_err_to_budget = 0.0;
  bool passed = false;
};

template <int N_DIM, typename KernelFn>
static WgmmaFp8Summary run_wgmma_fp8_suite(
    Fp8Fmt fa, Fp8Fmt fb, int num_tiles, u64 seed, KernelFn kernel) {
  constexpr int M = 64, K = 32;
  const size_t a_n = static_cast<size_t>(num_tiles) * M * K;
  const size_t b_n = static_cast<size_t>(num_tiles) * N_DIM * K;
  const size_t c_n = static_cast<size_t>(num_tiles) * M * N_DIM;
  std::vector<u8> h_a(a_n), h_b(b_n);
  std::vector<u32> h_c(c_n, 0), h_out(c_n, 0);

  u64 rng = seed;
  for (int t = 0; t < num_tiles; ++t) {
    int family = t % 6;
    u8* ta = h_a.data() + static_cast<size_t>(t) * M * K;
    u8* tb = h_b.data() + static_cast<size_t>(t) * N_DIM * K;
    u32* tc = h_c.data() + static_cast<size_t>(t) * M * N_DIM;
    if (family == 0) {
      // Unit & signed-one tiles
      for (int i = 0; i < M * K; ++i) ta[i] = fp8_random_finite(fa, rng, 0);
      for (int i = 0; i < N_DIM * K; ++i) tb[i] = fp8_random_finite(fb, rng, 0);
      for (int i = 0; i < M * N_DIM; ++i) tc[i] = f32_to_bits(0.0f);
    } else if (family == 1) {
      // Adversarial subnormal-dominant tiles (triggers binade alignment clause of fp8_mma_error)
      for (int i = 0; i < M * K; ++i) ta[i] = fp8_random_finite(fa, rng, 1);
      for (int i = 0; i < N_DIM * K; ++i) tb[i] = fp8_random_finite(fb, rng, (i & 3) == 0 ? 1 : 2);
      for (int i = 0; i < M * N_DIM; ++i) tc[i] = f32_to_bits(0.0f);
    } else if (family == 2) {
      // Truncation pileup: one large product + 31 smaller same-sign products
      u8 a_hi = (fa == Fp8Fmt::E4M3) ? static_cast<u8>((14 << 3) | 0) : static_cast<u8>((24 << 2) | 0);
      u8 a_lo = (fa == Fp8Fmt::E4M3) ? static_cast<u8>((4 << 3) | 7)  : static_cast<u8>((14 << 2) | 3);
      u8 b_one = (fb == Fp8Fmt::E4M3) ? static_cast<u8>(7 << 3) : static_cast<u8>(15 << 2);
      for (int r = 0; r < M; ++r) {
        ta[r * K + 0] = a_hi;
        for (int k = 1; k < K; ++k) ta[r * K + k] = a_lo;
      }
      for (int c = 0; c < N_DIM; ++c) {
        tb[c * K + 0] = b_one;
        for (int k = 1; k < K; ++k) tb[c * K + k] = static_cast<u8>(b_one ^ ((c & 1) ? 0x80u : 0u));
      }
      for (int i = 0; i < M * N_DIM; ++i) tc[i] = f32_to_bits(0.0f);
    } else if (family == 3) {
      // Cancellation stress: equal & opposite large products + tiny residue
      for (int r = 0; r < M; ++r) {
        for (int k = 0; k < 15; ++k) {
          u8 big = fp8_random_finite(fa, rng, 3);
          ta[r * K + k] = big;
          ta[r * K + 16 + k] = static_cast<u8>(big ^ 0x80u);
        }
        ta[r * K + 15] = fp8_random_finite(fa, rng, 1);
        ta[r * K + 31] = fp8_random_finite(fa, rng, 1);
      }
      for (int c = 0; c < N_DIM; ++c) {
        for (int k = 0; k < 16; ++k) {
          u8 v = fp8_random_finite(fb, rng, 3);
          tb[c * K + k] = v;
          tb[c * K + 16 + k] = v;
        }
      }
      for (int i = 0; i < M * N_DIM; ++i) tc[i] = f32_to_bits(0.0f);
    } else if (family == 4) {
      // Full dynamic range mixed exponents with non-zero finite FP32 seeds
      for (int i = 0; i < M * K; ++i) ta[i] = fp8_random_finite(fa, rng, 2);
      for (int i = 0; i < N_DIM * K; ++i) tb[i] = fp8_random_finite(fb, rng, 2);
      for (int i = 0; i < M * N_DIM; ++i) {
        int e = static_cast<int>(115 + (splitmix32(rng) % 24));
        u32 s = (splitmix32(rng) & 1u) << 31;
        u32 m = splitmix32(rng) & 0x7fffffu;
        tc[i] = s | (static_cast<u32>(e) << 23) | m;
      }
    } else {
      // General random normal/subnormal mix
      for (int i = 0; i < M * K; ++i) ta[i] = fp8_random_finite(fa, rng, 3);
      for (int i = 0; i < N_DIM * K; ++i) tb[i] = fp8_random_finite(fb, rng, 3);
      for (int i = 0; i < M * N_DIM; ++i) tc[i] = f32_to_bits(0.0f);
    }
  }

  u8 *d_a = nullptr, *d_b = nullptr;
  u32 *d_c = nullptr, *d_out = nullptr;
  CUDA_CHECK(cudaMalloc(&d_a, a_n));
  CUDA_CHECK(cudaMalloc(&d_b, b_n));
  CUDA_CHECK(cudaMalloc(&d_c, c_n * sizeof(u32)));
  CUDA_CHECK(cudaMalloc(&d_out, c_n * sizeof(u32)));
  CUDA_CHECK(cudaMemcpy(d_a, h_a.data(), a_n, cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_b, h_b.data(), b_n, cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_c, h_c.data(), c_n * sizeof(u32), cudaMemcpyHostToDevice));

  kernel<<<num_tiles, 128>>>(d_a, d_b, d_c, d_out);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(h_out.data(), d_out, c_n * sizeof(u32), cudaMemcpyDeviceToHost));
  cudaFree(d_a); cudaFree(d_b); cudaFree(d_c); cudaFree(d_out);

  const double cap_denom = (fa == Fp8Fmt::E5M2 && fb == Fp8Fmt::E5M2) ? 2048.0 : 1024.0;
  const double flush_f64 = std::ldexp(1.0, -126);
  const double f32_max = std::ldexp(static_cast<double>((1u << 24) - 1u), 104);

  WgmmaFp8Summary sum;
  sum.total_outputs = c_n;
  for (int t = 0; t < num_tiles; ++t) {
    const u8* ta = h_a.data() + static_cast<size_t>(t) * M * K;
    const u8* tb = h_b.data() + static_cast<size_t>(t) * N_DIM * K;
    const u32* tc = h_c.data() + static_cast<size_t>(t) * M * N_DIM;
    const u32* to = h_out.data() + static_cast<size_t>(t) * M * N_DIM;
    for (int r = 0; r < M; ++r) {
      for (int c = 0; c < N_DIM; ++c) {
        double cval = static_cast<double>(bits_to_f32(tc[r * N_DIM + c]));
        double ideal = cval;
        double norm = std::fabs(cval);
        double binade = (cval == 0.0) ? 0.0 : f32_binade(tc[r * N_DIM + c]);
        for (int k = 0; k < K; ++k) {
          u8 ar = ta[r * K + k], br = tb[c * K + k];
          double p = fp8_decode(fa, ar) * fp8_decode(fb, br);
          ideal += p;
          norm += std::fabs(p);
          if (p != 0.0) binade = std::max(binade, fp8_binade(fa, ar) * fp8_binade(fb, br));
        }
        double b_norm = acc_budget_f64(34, 8192.0, flush_f64, std::max(norm, binade));
        double b_cap = acc_budget_f64(34, cap_denom, flush_f64, norm);
        double budget = std::min(b_norm, b_cap);
        if (std::fabs(ideal) + budget > f32_max) continue;
        ++sum.guarded_outputs;

        float actual = bits_to_f32(to[r * N_DIM + c]);
        if (!std::isfinite(actual)) {
          ++sum.violations;
          continue;
        }
        double err = std::fabs(static_cast<double>(actual) - ideal);
        if (err > budget) ++sum.violations;
        if (budget > 0.0) sum.worst_err_to_budget = std::max(sum.worst_err_to_budget, err / budget);
        if (norm > 0.0) sum.worst_rel_vs_norm = std::max(sum.worst_rel_vs_norm, err / norm);
      }
    }
  }
  sum.passed = (sum.violations == 0 && sum.guarded_outputs > 0);
  return sum;
}

int main() {
  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  // --------------------------------------------------------------------------
  // 1. stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans} + negative controls
  // --------------------------------------------------------------------------
  std::vector<u32> st_in(32 * 4);
  for (u32 l = 0; l < 32; ++l) {
    for (u32 m = 0; m < 4; ++m) {
      u16 lo = static_cast<u16>((m << 10) | (l << 3) | 1u);
      u16 hi = static_cast<u16>((m << 10) | (l << 3) | 5u);
      st_in[l * 4 + m] = static_cast<u32>(lo) | (static_cast<u32>(hi) << 16);
    }
  }
  u32 *d_st_in = nullptr, *d_st_out = nullptr;
  u16 *d_st_smem = nullptr;
  CUDA_CHECK(cudaMalloc(&d_st_in, 32 * 4 * sizeof(u32)));
  CUDA_CHECK(cudaMalloc(&d_st_out, 32 * 4 * sizeof(u32)));
  CUDA_CHECK(cudaMalloc(&d_st_smem, 32 * 64 * sizeof(u16)));

  auto st_x1      = run_stmatrix_case<1, false, false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_x1_tr   = run_stmatrix_case<1, true,  false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_x2      = run_stmatrix_case<2, false, false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_x2_tr   = run_stmatrix_case<2, true,  false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_x4      = run_stmatrix_case<4, false, false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_x4_tr   = run_stmatrix_case<4, true,  false, false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_bad_tr  = run_stmatrix_case<4, false, true,  false>(st_in, d_st_in, d_st_smem, d_st_out);
  auto st_bad_sw  = run_stmatrix_case<4, false, false, true >(st_in, d_st_in, d_st_smem, d_st_out);
  cudaFree(d_st_in); cudaFree(d_st_out); cudaFree(d_st_smem);

  bool st_pass = (st_x1.smem_mm == 0 && st_x1.roundtrip_mm == 0 &&
                  st_x1_tr.smem_mm == 0 && st_x1_tr.roundtrip_mm == 0 &&
                  st_x2.smem_mm == 0 && st_x2.roundtrip_mm == 0 &&
                  st_x2_tr.smem_mm == 0 && st_x2_tr.roundtrip_mm == 0 &&
                  st_x4.smem_mm == 0 && st_x4.roundtrip_mm == 0 &&
                  st_x4_tr.smem_mm == 0 && st_x4_tr.roundtrip_mm == 0 &&
                  st_bad_tr.roundtrip_mm > 0 && st_bad_sw.smem_mm > 0 && st_bad_sw.roundtrip_mm > 0);

  // --------------------------------------------------------------------------
  // 2. Hopper FP16 MMA 19-allowance (mma.sync.aligned.m16n8k16.f16)
  // --------------------------------------------------------------------------
  constexpr int kMmaTiles = 2048;
  std::vector<u16> ma(kMmaTiles * 256), mb(kMmaTiles * 128), mc(kMmaTiles * 128), md(kMmaTiles * 128);
  u64 rng = 0x202612160001ULL;
  auto rand_fp16_zn = [&](int lo_e, int hi_e) -> u16 {
    u32 r = splitmix32(rng);
    if ((r & 7u) == 0u) return static_cast<u16>((r & 8u) ? 0x8000u : 0x0000u);
    int e = lo_e + static_cast<int>((r >> 4) % static_cast<u32>(hi_e - lo_e + 1));
    u32 frac = (r >> 12) & 1023u;
    u32 sign = (r & 1u) << 15;
    return static_cast<u16>(sign | (static_cast<u32>(e) << 10) | frac);
  };
  for (int t = 0; t < kMmaTiles; ++t) {
    int fam = t % 6;
    u16* ta = ma.data() + t * 256;
    u16* tb = mb.data() + t * 128;
    u16* tc = mc.data() + t * 128;
    if (fam == 0) {
      for (int i = 0; i < 256; ++i) ta[i] = (splitmix32(rng) & 1u) ? 0x3c00u : 0xbc00u;
      for (int i = 0; i < 128; ++i) tb[i] = (splitmix32(rng) & 1u) ? 0x3c00u : 0xbc00u;
      for (int i = 0; i < 128; ++i) tc[i] = 0x0000u;
    } else if (fam == 1) {
      for (int i = 0; i < 256; ++i) ta[i] = (splitmix32(rng) & 1u) ? 0x0400u : 0x8400u;
      for (int i = 0; i < 128; ++i) tb[i] = rand_fp16_zn(1, 20);
      for (int i = 0; i < 128; ++i) tc[i] = rand_fp16_zn(1, 15);
    } else if (fam == 2) {
      for (int r = 0; r < 16; ++r) {
        for (int k = 0; k < 7; ++k) {
          u16 v = rand_fp16_zn(14, 21);
          ta[r * 16 + k] = v;
          ta[r * 16 + 8 + k] = static_cast<u16>(v ^ 0x8000u);
        }
        ta[r * 16 + 7] = rand_fp16_zn(4, 10);
        ta[r * 16 + 15] = rand_fp16_zn(4, 10);
      }
      for (int k = 0; k < 8; ++k) {
        for (int c = 0; c < 8; ++c) {
          u16 v = rand_fp16_zn(12, 18);
          tb[k * 8 + c] = v;
          tb[(k + 8) * 8 + c] = v;
        }
      }
      for (int i = 0; i < 128; ++i) tc[i] = 0x0000u;
    } else if (fam == 3) {
      for (int r = 0; r < 16; ++r) {
        ta[r * 16 + 0] = 0x5c00u;
        for (int k = 1; k < 16; ++k) ta[r * 16 + k] = 0x3801u;
      }
      for (int i = 0; i < 128; ++i) tb[i] = 0x3c00u;
      for (int i = 0; i < 128; ++i) tc[i] = 0x0000u;
    } else if (fam == 4) {
      for (int i = 0; i < 256; ++i) ta[i] = rand_fp16_zn(1, 25);
      for (int i = 0; i < 128; ++i) tb[i] = rand_fp16_zn(1, 22);
      for (int i = 0; i < 128; ++i) tc[i] = rand_fp16_zn(1, 24);
    } else {
      for (int i = 0; i < 256; ++i) ta[i] = rand_fp16_zn(8, 19);
      for (int i = 0; i < 128; ++i) tb[i] = rand_fp16_zn(8, 19);
      for (int i = 0; i < 128; ++i) tc[i] = rand_fp16_zn(8, 19);
    }
  }
  u16 *d_ma = nullptr, *d_mb = nullptr, *d_mc = nullptr, *d_md = nullptr;
  CUDA_CHECK(cudaMalloc(&d_ma, ma.size() * sizeof(u16)));
  CUDA_CHECK(cudaMalloc(&d_mb, mb.size() * sizeof(u16)));
  CUDA_CHECK(cudaMalloc(&d_mc, mc.size() * sizeof(u16)));
  CUDA_CHECK(cudaMalloc(&d_md, md.size() * sizeof(u16)));
  CUDA_CHECK(cudaMemcpy(d_ma, ma.data(), ma.size() * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_mb, mb.data(), mb.size() * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_mc, mc.data(), mc.size() * sizeof(u16), cudaMemcpyHostToDevice));
  mma_fp16_kernel<<<kMmaTiles, 32>>>(d_ma, d_mb, d_mc, d_md);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(md.data(), d_md, md.size() * sizeof(u16), cudaMemcpyDeviceToHost));
  cudaFree(d_ma); cudaFree(d_mb); cudaFree(d_mc); cudaFree(d_md);

  const i128 fp16_max_2m48 = (static_cast<i128>(2047) << (15 - 10 + 48));  // 65504 * 2^48
  const i128 mma_flush_2m48 = 17179869184LL;  // 2^34 = 2^-14 in units of 2^-48
  u64 mma_total = static_cast<u64>(kMmaTiles) * 128u;
  u64 mma_guarded = 0, mma_viol = 0;
  double mma_worst_eb = 0.0, mma_worst_rn = 0.0;
  for (int t = 0; t < kMmaTiles; ++t) {
    const u16* ta = ma.data() + t * 256;
    const u16* tb = mb.data() + t * 128;
    const u16* tc = mc.data() + t * 128;
    const u16* td = md.data() + t * 128;
    for (int r = 0; r < 16; ++r) {
      for (int c = 0; c < 8; ++c) {
        bool ok = fp16_is_zero_or_normal(tc[r * 8 + c]);
        i128 seed_u = static_cast<i128>(fp16_units_2m24(tc[r * 8 + c])) << 24;
        i128 ideal = seed_u;
        i128 norm = i128_abs(seed_u);
        for (int k = 0; k < 16; ++k) {
          u16 ar = ta[r * 16 + k], br = tb[k * 8 + c];
          ok = ok && fp16_is_zero_or_normal(ar) && fp16_is_zero_or_normal(br);
          i128 p = static_cast<i128>(fp16_units_2m24(ar)) * static_cast<i128>(fp16_units_2m24(br));
          ideal += p;
          norm += i128_abs(p);
        }
        if (!ok) continue;
        i128 budget = acc_budget_i128(19, 1024, mma_flush_2m48, norm);
        if (i128_abs(ideal) + budget > fp16_max_2m48) continue;
        ++mma_guarded;
        u16 act_raw = td[r * 8 + c];
        if (!fp16_is_finite(act_raw)) { ++mma_viol; continue; }
        i128 act_u = static_cast<i128>(fp16_units_2m24(act_raw)) << 24;
        i128 err = i128_abs(act_u - ideal);
        if (err > budget) ++mma_viol;
        if (budget > 0) mma_worst_eb = std::max(mma_worst_eb, static_cast<double>(err) / static_cast<double>(budget));
        if (norm > 0) mma_worst_rn = std::max(mma_worst_rn, static_cast<double>(err) / static_cast<double>(norm));
      }
    }
  }
  bool mma_pass = (mma_viol == 0 && mma_guarded > 0);

  // --------------------------------------------------------------------------
  // 3. Hopper FP16 wgmma (m64n64k16) + subnormal FP16 negative control
  // --------------------------------------------------------------------------
  constexpr int kWgFp16Tiles = 64;
  const size_t wga_n = static_cast<size_t>(kWgFp16Tiles) * 64 * 16;
  const size_t wgc_n = static_cast<size_t>(kWgFp16Tiles) * 64 * 64;
  std::vector<u16> h_wga(wga_n), h_wgb(wga_n);
  std::vector<u32> h_wgc(wgc_n, 0), h_wgo(wgc_n, 0);
  for (int t = 0; t < kWgFp16Tiles; ++t) {
    int fam = t % 4;
    u16* ta = h_wga.data() + t * 64 * 16;
    u16* tb = h_wgb.data() + t * 64 * 16;
    u32* tc = h_wgc.data() + t * 64 * 64;
    for (int i = 0; i < 64 * 16; ++i) {
      ta[i] = (fam == 0) ? ((splitmix32(rng) & 1u) ? 0x3c00u : 0xbc00u) : rand_fp16_zn(fam == 1 ? 1 : 8, fam == 1 ? 24 : 20);
      tb[i] = (fam == 0) ? ((splitmix32(rng) & 1u) ? 0x3c00u : 0xbc00u) : rand_fp16_zn(fam == 1 ? 1 : 8, fam == 1 ? 24 : 20);
    }
    for (int i = 0; i < 64 * 64; ++i) {
      if (fam == 2) {
        u32 e = 118u + (splitmix32(rng) % 20u);
        tc[i] = ((splitmix32(rng) & 1u) << 31) | (e << 23) | (splitmix32(rng) & 0x7fffffu);
      } else {
        tc[i] = 0u;
      }
    }
  }
  u16 *d_wga = nullptr, *d_wgb = nullptr;
  u32 *d_wgc = nullptr, *d_wgo = nullptr;
  CUDA_CHECK(cudaMalloc(&d_wga, wga_n * sizeof(u16)));
  CUDA_CHECK(cudaMalloc(&d_wgb, wga_n * sizeof(u16)));
  CUDA_CHECK(cudaMalloc(&d_wgc, wgc_n * sizeof(u32)));
  CUDA_CHECK(cudaMalloc(&d_wgo, wgc_n * sizeof(u32)));
  CUDA_CHECK(cudaMemcpy(d_wga, h_wga.data(), wga_n * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_wgb, h_wgb.data(), wga_n * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_wgc, h_wgc.data(), wgc_n * sizeof(u32), cudaMemcpyHostToDevice));
  wgmma_fp16_m64n64k16<<<kWgFp16Tiles, 128>>>(d_wga, d_wgb, d_wgc, d_wgo);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(h_wgo.data(), d_wgo, wgc_n * sizeof(u32), cudaMemcpyDeviceToHost));

  const double flush_f32 = std::ldexp(1.0, -126);
  const double f32_max = std::ldexp(static_cast<double>((1u << 24) - 1u), 104);
  u64 wg16_total = wgc_n, wg16_guarded = 0, wg16_viol = 0;
  double wg16_worst_rn = 0.0, wg16_worst_eb = 0.0;
  for (int t = 0; t < kWgFp16Tiles; ++t) {
    const u16* ta = h_wga.data() + t * 64 * 16;
    const u16* tb = h_wgb.data() + t * 64 * 16;
    const u32* tc = h_wgc.data() + t * 64 * 64;
    const u32* to = h_wgo.data() + t * 64 * 64;
    for (int r = 0; r < 64; ++r) {
      for (int c = 0; c < 64; ++c) {
        bool ok = true;
        double cval = static_cast<double>(bits_to_f32(tc[r * 64 + c]));
        double ideal = cval, norm = std::fabs(cval);
        for (int k = 0; k < 16; ++k) {
          u16 ar = ta[r * 16 + k], br = tb[c * 16 + k];
          ok = ok && fp16_is_zero_or_normal(ar) && fp16_is_zero_or_normal(br);
          double p = fp16_to_double(ar) * fp16_to_double(br);
          ideal += p;
          norm += std::fabs(p);
        }
        double budget = acc_budget_f64(20, 8388608.0, flush_f32, norm);
        if (!ok || std::fabs(ideal) + budget > f32_max) continue;
        ++wg16_guarded;
        float act = bits_to_f32(to[r * 64 + c]);
        if (!std::isfinite(act)) { ++wg16_viol; continue; }
        double err = std::fabs(static_cast<double>(act) - ideal);
        if (err > budget) ++wg16_viol;
        if (budget > 0.0) wg16_worst_eb = std::max(wg16_worst_eb, err / budget);
        if (norm > 0.0) wg16_worst_rn = std::max(wg16_worst_rn, err / norm);
      }
    }
  }

  // Subnormal FP16 negative control (2 tiles = 8192 outputs with subnormal FP16 operands 0x0001..0x03ff)
  constexpr int kSubTiles = 2;
  std::vector<u16> h_suba(kSubTiles * 64 * 16), h_subb(kSubTiles * 64 * 16);
  std::vector<u32> h_subc(kSubTiles * 64 * 64, 0), h_subo(kSubTiles * 64 * 64, 0);
  for (size_t i = 0; i < h_suba.size(); ++i) {
    h_suba[i] = static_cast<u16>(1u + (splitmix32(rng) % 1023u));  // positive subnormal FP16
    h_subb[i] = static_cast<u16>(1u + (splitmix32(rng) % 1023u));
  }
  CUDA_CHECK(cudaMemcpy(d_wga, h_suba.data(), h_suba.size() * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_wgb, h_subb.data(), h_subb.size() * sizeof(u16), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_wgc, h_subc.data(), h_subc.size() * sizeof(u32), cudaMemcpyHostToDevice));
  wgmma_fp16_m64n64k16<<<kSubTiles, 128>>>(d_wga, d_wgb, d_wgc, d_wgo);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(h_subo.data(), d_wgo, h_subo.size() * sizeof(u32), cudaMemcpyDeviceToHost));
  cudaFree(d_wga); cudaFree(d_wgb); cudaFree(d_wgc); cudaFree(d_wgo);

  u64 sub_total = h_subo.size(), sub_guard_rejected = 0, sub_flushed_to_zero = 0;
  double sub_max_abs_err = 0.0;
  for (int t = 0; t < kSubTiles; ++t) {
    const u16* ta = h_suba.data() + t * 64 * 16;
    const u16* tb = h_subb.data() + t * 64 * 16;
    const u32* to = h_subo.data() + t * 64 * 64;
    for (int r = 0; r < 64; ++r) {
      for (int c = 0; c < 64; ++c) {
        bool ok = true;
        double ideal = 0.0;
        for (int k = 0; k < 16; ++k) {
          ok = ok && fp16_is_zero_or_normal(ta[r * 16 + k]) && fp16_is_zero_or_normal(tb[c * 16 + k]);
          ideal += fp16_to_double(ta[r * 16 + k]) * fp16_to_double(tb[c * 16 + k]);
        }
        if (!ok) ++sub_guard_rejected;
        float act = bits_to_f32(to[r * 64 + c]);
        if (act == 0.0f && ideal != 0.0) ++sub_flushed_to_zero;
        sub_max_abs_err = std::max(sub_max_abs_err, std::fabs(static_cast<double>(act) - ideal));
      }
    }
  }
  bool wg16_pass = (wg16_viol == 0 && wg16_guarded > 0 && sub_guard_rejected == sub_total);

  // --------------------------------------------------------------------------
  // 4. Hopper FP8 wgmma: ALL 3 new pairs at BOTH m64n64k32 AND m64n8k32
  // --------------------------------------------------------------------------
  auto fp8_e5e5_n64 = run_wgmma_fp8_suite<64>(Fp8Fmt::E5M2, Fp8Fmt::E5M2, 64,  0x202601ULL, wgmma_e5m2_e5m2_m64n64k32);
  auto fp8_e4e5_n64 = run_wgmma_fp8_suite<64>(Fp8Fmt::E4M3, Fp8Fmt::E5M2, 64,  0x202602ULL, wgmma_e4m3_e5m2_m64n64k32);
  auto fp8_e5e4_n64 = run_wgmma_fp8_suite<64>(Fp8Fmt::E5M2, Fp8Fmt::E4M3, 64,  0x202603ULL, wgmma_e5m2_e4m3_m64n64k32);
  auto fp8_e5e5_n8  = run_wgmma_fp8_suite<8 >(Fp8Fmt::E5M2, Fp8Fmt::E5M2, 512, 0x202604ULL, wgmma_e5m2_e5m2_m64n8k32);
  auto fp8_e4e5_n8  = run_wgmma_fp8_suite<8 >(Fp8Fmt::E4M3, Fp8Fmt::E5M2, 512, 0x202605ULL, wgmma_e4m3_e5m2_m64n8k32);
  auto fp8_e5e4_n8  = run_wgmma_fp8_suite<8 >(Fp8Fmt::E5M2, Fp8Fmt::E4M3, 512, 0x202606ULL, wgmma_e5m2_e4m3_m64n8k32);

  // --------------------------------------------------------------------------
  // 5. redux.sync.{add,min,max}.{u32,s32} + s32 vs u32 negative controls
  // --------------------------------------------------------------------------
  constexpr int kEdgeWarps = 12, kRandWarps = 4096, kNumWarps = kEdgeWarps + kRandWarps, kTotal = kNumWarps * 32;
  std::vector<u32> h_rin(kTotal, 0);
  auto set_warp = [&](int w, auto fn) { for (int l = 0; l < 32; ++l) h_rin[w * 32 + l] = fn(l); };
  set_warp(0, [](int) { return 0u; });
  set_warp(1, [](int) { return 0xffffffffu; });
  set_warp(2, [](int) { return 0x7fffffffu; });
  set_warp(3, [](int) { return 0x80000000u; });
  set_warp(4, [](int l) { return l == 0 ? 0x7fffffffu : (l == 1 ? 1u : 0u); });
  set_warp(5, [](int l) { return l == 0 ? 0xffffffffu : (l == 1 ? 1u : 0u); });
  set_warp(6, [](int l) { return l == 0 ? 0x80000000u : (l == 1 ? 0xffffffffu : 0u); });
  set_warp(7, [](int l) { return (l & 1) ? 0x7fffffffu : 0x80000000u; });
  set_warp(8, [](int l) { return (l & 1) ? 0xffffffffu : 0u; });
  set_warp(9, [](int l) { return static_cast<u32>(-1 - l * 1000000); });
  set_warp(10, [](int l) { return 1u << l; });
  set_warp(11, [](int l) {
    if (l == 0) return 0x80000000u;
    if (l == 1) return 0xffffffffu;
    if (l == 2) return 0x7fffffffu;
    if (l == 3) return 0x00000001u;
    return static_cast<u32>(l + 10);
  });
  const u32 interesting[] = {0u, 1u, 2u, 0x7fffffffu, 0x80000000u, 0x80000001u, 0xfffffffeu, 0xffffffffu};
  for (int w = kEdgeWarps; w < kNumWarps; ++w) {
    for (int l = 0; l < 32; ++l) {
      u32 r = splitmix32(rng);
      h_rin[w * 32 + l] = ((w & 7) == 0 && (r & 3) == 0) ? interesting[splitmix32(rng) & 7] : r;
    }
  }
  u32 *d_rin = nullptr, *d_au = nullptr, *d_minu = nullptr, *d_maxu = nullptr, *d_as = nullptr, *d_mins = nullptr, *d_maxs = nullptr;
  size_t rbytes = static_cast<size_t>(kTotal) * sizeof(u32);
  CUDA_CHECK(cudaMalloc(&d_rin, rbytes)); CUDA_CHECK(cudaMalloc(&d_au, rbytes));
  CUDA_CHECK(cudaMalloc(&d_minu, rbytes)); CUDA_CHECK(cudaMalloc(&d_maxu, rbytes));
  CUDA_CHECK(cudaMalloc(&d_as, rbytes)); CUDA_CHECK(cudaMalloc(&d_mins, rbytes)); CUDA_CHECK(cudaMalloc(&d_maxs, rbytes));
  CUDA_CHECK(cudaMemcpy(d_rin, h_rin.data(), rbytes, cudaMemcpyHostToDevice));
  redux_kernel<<<(kTotal + 255) / 256, 256>>>(d_rin, d_au, d_minu, d_maxu, d_as, d_mins, d_maxs, kNumWarps);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  std::vector<u32> h_au(kTotal), h_minu(kTotal), h_maxu(kTotal), h_as(kTotal), h_mins(kTotal), h_maxs(kTotal);
  CUDA_CHECK(cudaMemcpy(h_au.data(), d_au, rbytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_minu.data(), d_minu, rbytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_maxu.data(), d_maxu, rbytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_as.data(), d_as, rbytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_mins.data(), d_mins, rbytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_maxs.data(), d_maxs, rbytes, cudaMemcpyDeviceToHost));
  cudaFree(d_rin); cudaFree(d_au); cudaFree(d_minu); cudaFree(d_maxu);
  cudaFree(d_as); cudaFree(d_mins); cudaFree(d_maxs);

  u64 mm_au = 0, mm_minu = 0, mm_maxu = 0, mm_as = 0, mm_mins = 0, mm_maxs = 0, uni_mm = 0;
  for (int w = 0; w < kNumWarps; ++w) {
    u32 sum_u = 0, min_u = std::numeric_limits<u32>::max(), max_u = 0;
    i32 min_s = std::numeric_limits<i32>::max(), max_s = std::numeric_limits<i32>::min();
    for (int l = 0; l < 32; ++l) {
      u32 x = h_rin[w * 32 + l];
      i32 sx = static_cast<i32>(x);
      sum_u += x; min_u = std::min(min_u, x); max_u = std::max(max_u, x);
      min_s = std::min(min_s, sx); max_s = std::max(max_s, sx);
    }
    int base = w * 32;
    for (int l = 0; l < 32; ++l) {
      if (h_au[base + l] != sum_u) ++mm_au;
      if (h_minu[base + l] != min_u) ++mm_minu;
      if (h_maxu[base + l] != max_u) ++mm_maxu;
      if (h_as[base + l] != sum_u) ++mm_as;
      if (h_mins[base + l] != static_cast<u32>(min_s)) ++mm_mins;
      if (h_maxs[base + l] != static_cast<u32>(max_s)) ++mm_maxs;
      if (h_au[base + l] != h_au[base] || h_minu[base + l] != h_minu[base] ||
          h_maxu[base + l] != h_maxu[base] || h_as[base + l] != h_as[base] ||
          h_mins[base + l] != h_mins[base] || h_maxs[base + l] != h_maxs[base]) ++uni_mm;
    }
  }
  u64 neg_min_su = 0, neg_max_su = 0;
  for (int l = 0; l < 32; ++l) {
    if (h_mins[11 * 32 + l] != h_minu[11 * 32 + l]) ++neg_min_su;
    if (h_maxs[11 * 32 + l] != h_maxu[11 * 32 + l]) ++neg_max_su;
  }
  u64 r_total_mm = mm_au + mm_minu + mm_maxu + mm_as + mm_mins + mm_maxs + uni_mm;
  bool redux_pass = (r_total_mm == 0 && neg_min_su == 32 && neg_max_su == 32);

  bool all_passed = st_pass && mma_pass && wg16_pass &&
                    fp8_e5e5_n64.passed && fp8_e4e5_n64.passed && fp8_e5e4_n64.passed &&
                    fp8_e5e5_n8.passed && fp8_e4e5_n8.passed && fp8_e5e4_n8.passed &&
                    redux_pass;

  auto print_fp8 = [](const char* key, const char* insn, const WgmmaFp8Summary& s) {
    std::printf("  \"%s\": {\n", key);
    std::printf("    \"instruction\": \"%s\",\n", insn);
    std::printf("    \"total_outputs\": %llu,\n", (unsigned long long)s.total_outputs);
    std::printf("    \"guarded_outputs\": %llu,\n", (unsigned long long)s.guarded_outputs);
    std::printf("    \"violations\": %llu,\n", (unsigned long long)s.violations);
    std::printf("    \"worst_rel_error_vs_norm\": %.6e,\n", s.worst_rel_vs_norm);
    std::printf("    \"worst_error_to_budget_ratio\": %.6e,\n", s.worst_err_to_budget);
    std::printf("    \"passed\": %s\n", s.passed ? "true" : "false");
    std::printf("  },\n");
  };

  std::printf("{\n");
  std::printf("  \"device\": \"%s\",\n", prop.name);
  std::printf("  \"sm_arch\": \"sm_90a\",\n");
  std::printf("  \"stmatrix\": {\n");
  std::printf("    \"x1\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x1.smem_mm, (unsigned long long)st_x1.roundtrip_mm);
  std::printf("    \"x1_trans\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x1_tr.smem_mm, (unsigned long long)st_x1_tr.roundtrip_mm);
  std::printf("    \"x2\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x2.smem_mm, (unsigned long long)st_x2.roundtrip_mm);
  std::printf("    \"x2_trans\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x2_tr.smem_mm, (unsigned long long)st_x2_tr.roundtrip_mm);
  std::printf("    \"x4\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x4.smem_mm, (unsigned long long)st_x4.roundtrip_mm);
  std::printf("    \"x4_trans\": {\"smem_mismatches\": %llu, \"ldmatrix_roundtrip_mismatches\": %llu},\n", (unsigned long long)st_x4_tr.smem_mm, (unsigned long long)st_x4_tr.roundtrip_mm);
  std::printf("    \"negative_controls\": {\n");
  std::printf("      \"wrong_trans_flag_mismatches\": %llu,\n", (unsigned long long)st_bad_tr.roundtrip_mm);
  std::printf("      \"wrong_swizzle_smem_mismatches\": %llu,\n", (unsigned long long)st_bad_sw.smem_mm);
  std::printf("      \"wrong_swizzle_roundtrip_mismatches\": %llu\n", (unsigned long long)st_bad_sw.roundtrip_mm);
  std::printf("    },\n");
  std::printf("    \"passed\": %s\n", st_pass ? "true" : "false");
  std::printf("  },\n");
  std::printf("  \"h100_mma_half_envelope\": {\n");
  std::printf("    \"instruction\": \"mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16\",\n");
  std::printf("    \"allowances\": 19,\n");
  std::printf("    \"total_outputs\": %llu,\n", (unsigned long long)mma_total);
  std::printf("    \"guarded_outputs\": %llu,\n", (unsigned long long)mma_guarded);
  std::printf("    \"violations\": %llu,\n", (unsigned long long)mma_viol);
  std::printf("    \"worst_error_to_budget_ratio\": %.6e,\n", mma_worst_eb);
  std::printf("    \"worst_rel_error_vs_norm\": %.6e,\n", mma_worst_rn);
  std::printf("    \"passed\": %s\n", mma_pass ? "true" : "false");
  std::printf("  },\n");
  std::printf("  \"wgmma_fp16\": {\n");
  std::printf("    \"instruction\": \"wgmma.mma_async.sync.aligned.m64n64k16.f32.f16.f16\",\n");
  std::printf("    \"total_outputs\": %llu,\n", (unsigned long long)wg16_total);
  std::printf("    \"guarded_outputs\": %llu,\n", (unsigned long long)wg16_guarded);
  std::printf("    \"violations\": %llu,\n", (unsigned long long)wg16_viol);
  std::printf("    \"worst_rel_error_vs_norm\": %.6e,\n", wg16_worst_rn);
  std::printf("    \"worst_error_to_budget_ratio\": %.6e,\n", wg16_worst_eb);
  std::printf("    \"subnormal_negative_control\": {\n");
  std::printf("      \"total_outputs\": %llu,\n", (unsigned long long)sub_total);
  std::printf("      \"guard_rejected_outputs\": %llu,\n", (unsigned long long)sub_guard_rejected);
  std::printf("      \"flushed_to_zero_outputs\": %llu,\n", (unsigned long long)sub_flushed_to_zero);
  std::printf("      \"max_abs_error\": %.6e\n", sub_max_abs_err);
  std::printf("    },\n");
  std::printf("    \"passed\": %s\n", wg16_pass ? "true" : "false");
  std::printf("  },\n");
  print_fp8("wgmma_fp8_e5m2_m64n64k32", "wgmma.mma_async.sync.aligned.m64n64k32.f32.e5m2.e5m2", fp8_e5e5_n64);
  print_fp8("wgmma_fp8_e4m3_e5m2_m64n64k32", "wgmma.mma_async.sync.aligned.m64n64k32.f32.e4m3.e5m2", fp8_e4e5_n64);
  print_fp8("wgmma_fp8_e5m2_e4m3_m64n64k32", "wgmma.mma_async.sync.aligned.m64n64k32.f32.e5m2.e4m3", fp8_e5e4_n64);
  print_fp8("wgmma_fp8_e5m2_m64n8k32", "wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e5m2", fp8_e5e5_n8);
  print_fp8("wgmma_fp8_e4m3_e5m2_m64n8k32", "wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e5m2", fp8_e4e5_n8);
  print_fp8("wgmma_fp8_e5m2_e4m3_m64n8k32", "wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e4m3", fp8_e5e4_n8);
  std::printf("  \"redux_sync\": {\n");
  std::printf("    \"warps_tested\": %d,\n", kNumWarps);
  std::printf("    \"edge_warps\": %d,\n", kEdgeWarps);
  std::printf("    \"random_warps\": %d,\n", kRandWarps);
  std::printf("    \"lane_checks_per_op\": %d,\n", kTotal);
  std::printf("    \"mismatches\": {\n");
  std::printf("      \"add_u32\": %llu,\n", (unsigned long long)mm_au);
  std::printf("      \"min_u32\": %llu,\n", (unsigned long long)mm_minu);
  std::printf("      \"max_u32\": %llu,\n", (unsigned long long)mm_maxu);
  std::printf("      \"add_s32\": %llu,\n", (unsigned long long)mm_as);
  std::printf("      \"min_s32\": %llu,\n", (unsigned long long)mm_mins);
  std::printf("      \"max_s32\": %llu\n", (unsigned long long)mm_maxs);
  std::printf("    },\n");
  std::printf("    \"warp_uniformity_mismatches\": %llu,\n", (unsigned long long)uni_mm);
  std::printf("    \"total_mismatches\": %llu,\n", (unsigned long long)r_total_mm);
  std::printf("    \"negative_controls\": {\n");
  std::printf("      \"s32_vs_u32_min_mismatches_on_int_min_and_all_ones\": %llu,\n", (unsigned long long)neg_min_su);
  std::printf("      \"s32_vs_u32_max_mismatches_on_int_min_and_all_ones\": %llu\n", (unsigned long long)neg_max_su);
  std::printf("    },\n");
  std::printf("    \"passed\": %s\n", redux_pass ? "true" : "false");
  std::printf("  },\n");
  std::printf("  \"all_passed\": %s\n", all_passed ? "true" : "false");
  std::printf("}\n");

  return all_passed ? 0 : 1;
}
