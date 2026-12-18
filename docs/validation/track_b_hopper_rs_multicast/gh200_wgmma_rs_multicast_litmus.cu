// Self-Contained GH200 (sm_90a) Hopper Litmus Suite for Track B:
//   1. wgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16  (Register-A RS mode)
//   2. wgmma.mma_async.sync.aligned.m64n16k16.f32.bf16.bf16 (Register-A RS mode)
//   3. wgmma.mma_async.sync.aligned.m64n16k16.f16.f16.f16  (FP16 accumulator, RS mode)
//   4. wgmma.mma_async.sync.aligned.m64n16k32.f32.e4m3.e4m3 (FP8 Register-A RS mode)
//   5. Multi-CTA 2D TMA Multicast on cluster_dims(2,2,1) and cluster_dims(4,2,1)
//      using tma_row_multicast_mask and tma_col_multicast_mask
//   6. Failing negative control with wrong multicast mask omitting peer CTA bit
//
// Formal specifications validated:
//   - src/spec/target/WgmmaRsAndFp16Acc.v
//   - src/analyses/wgmma/WgmmaRsAndFp16AccTheory.v
//   - src/spec/target/TmaClusterMulticast.v
//   - src/analyses/staged/TmaClusterMulticastTheory.v
//
// Compile-verify locally (even without Hopper GPU):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false -Xptxas=-v gh200_wgmma_rs_multicast_litmus.cu -o gh200_wgmma_rs_multicast_litmus -lcuda
//
// Run on GH200 (sm_90a):
//   ./gh200_wgmma_rs_multicast_litmus

#include <cuda.h>
#include <cuda_bf16.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      std::fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,       \
                   cudaGetErrorString(err__));                                 \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

#define CHECK_CU(call)                                                         \
  do {                                                                         \
    CUresult err__ = (call);                                                   \
    if (err__ != CUDA_SUCCESS) {                                               \
      const char* msg__ = "unknown";                                           \
      cuGetErrorString(err__, &msg__);                                         \
      std::fprintf(stderr, "CU error %s:%d: %s\n", __FILE__, __LINE__, msg__); \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

static constexpr unsigned WG_M = 64;
static constexpr unsigned WG_N = 16;
static constexpr unsigned WG_K16 = 16;
static constexpr unsigned WG_K8 = 32;
static constexpr unsigned WG_THREADS = 128;

// ---------------------------------------------------------------------------
// 1. Exact Fragment Maps Matching src/spec/target/WgmmaRsAndFp16Acc.v
// ---------------------------------------------------------------------------

// wgmma_rs_a16_lane (tid, reg, half) -> (row, k) for m64nNk16 (FP16/BF16)
__host__ __device__ __forceinline__ void wgmma_rs_a16_lane(
    unsigned tid, unsigned reg, unsigned half, unsigned& row, unsigned& k) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * (reg & 1U);
  k = 8U * (reg >> 1) + 2U * (lane & 3U) + half;
}

// wgmma_rs_a8_lane (tid, reg, byte) -> (row, k) for m64nNk32 (FP8 E4M3/E5M2)
__host__ __device__ __forceinline__ void wgmma_rs_a8_lane(
    unsigned tid, unsigned reg, unsigned byte, unsigned& row, unsigned& k) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * (reg & 1U);
  k = 16U * (reg >> 1) + 4U * (lane & 3U) + byte;
}

// wgmma_d_f32_lane (tid, reg) -> (row, col) for f32 accumulator (N=16 -> 8 regs)
__host__ __device__ __forceinline__ void wgmma_d_f32_lane(
    unsigned tid, unsigned reg, unsigned& row, unsigned& col) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * ((reg >> 1) & 1U);
  col = 8U * (reg >> 2) + 2U * (lane & 3U) + (reg & 1U);
}

// wgmma_d_f16_lane (tid, reg, half) -> (row, col) for f16 accumulator (N=16 -> 4 u32 regs)
__host__ __device__ __forceinline__ void wgmma_d_f16_lane(
    unsigned tid, unsigned reg, unsigned half, unsigned& row, unsigned& col) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * (reg & 1U);
  col = 8U * (reg >> 1) + 2U * (lane & 3U) + half;
}

// 128-byte swizzle K-major shared memory layout for B (1024B aligned, LBO=16B, SBO=1024B, swizzle=128B)
__device__ __forceinline__ unsigned smem_swizzle128_idx(unsigned row, unsigned byte) {
  return row * 128U + (byte ^ ((row & 7U) * 16U));
}

__device__ __forceinline__ uint64_t make_wgmma_desc(const uint8_t* smem_ptr) {
  const uint32_t base = static_cast<uint32_t>(__cvta_generic_to_shared(smem_ptr));
  return (static_cast<uint64_t>((base & 0x3FFFFU) >> 4)) |
         (static_cast<uint64_t>(1U) << 16) |
         (static_cast<uint64_t>(64U) << 32) |
         (static_cast<uint64_t>(1U) << 62);
}

// ---------------------------------------------------------------------------
// 2. Host FP16 / BF16 / FP8-E4M3FN Helpers
// ---------------------------------------------------------------------------

static inline uint16_t float_to_f16_bits(float f) {
  __half_raw raw = __float2half_rn(f);
  return raw.x;
}

static inline float f16_bits_to_float(uint16_t bits) {
  __half_raw raw;
  raw.x = bits;
  return __half2float(__half(raw));
}

static inline uint16_t float_to_bf16_bits(float f) {
  __nv_bfloat16_raw raw = __float2bfloat16_rn(f);
  return raw.x;
}

static inline float bf16_bits_to_float(uint16_t bits) {
  __nv_bfloat16_raw raw;
  raw.x = bits;
  return __bfloat162float(__nv_bfloat16(raw));
}

// IEEE-style FP8 E4M3FN decoder (1 sign, 4 exponent bias=7, 3 mantissa, 0x7F/0xFF=NaN)
static inline double e4m3_bits_to_double(uint8_t bits) {
  const int sign = (bits >> 7) & 1;
  const int exp = (bits >> 3) & 0xF;
  const int mant = bits & 0x7;
  if (exp == 15 && mant == 7) {
    return std::nan("");
  }
  double val = 0.0;
  if (exp == 0) {
    val = std::ldexp(static_cast<double>(mant), -9);
  } else {
    val = std::ldexp(static_cast<double>(8 + mant), exp - 10);
  }
  return sign ? -val : val;
}

static inline uint8_t encode_e4m3_small(int sign, int exp, int mant) {
  return static_cast<uint8_t>(((sign & 1) << 7) | ((exp & 0xF) << 3) | (mant & 0x7));
}

// ---------------------------------------------------------------------------
// 3. WGMMA RS Kernels (FP16->F32, BF16->F32, FP16->F16, E4M3->F32)
// ---------------------------------------------------------------------------

__global__ void kern_wgmma_rs_f16_f32(
    const uint16_t* __restrict__ A,  // [64 x 16] row-major
    const uint16_t* __restrict__ B,  // [16 x 16] N-major (col * 16 + k)
    const float* __restrict__ C,     // [64 x 16] row-major
    float* __restrict__ D) {
  __shared__ alignas(1024) uint8_t smem_B[WG_N * 128];
  const unsigned tid = threadIdx.x;

  // Load B into 128B-swizzled SMEM (16 rows x 32 bytes = 512 bytes)
  for (unsigned idx = tid; idx < WG_N * WG_K16; idx += WG_THREADS) {
    const unsigned col = idx / WG_K16;
    const unsigned k = idx % WG_K16;
    const uint16_t v = B[col * WG_K16 + k];
    smem_B[smem_swizzle128_idx(col, 2U * k)] = static_cast<uint8_t>(v & 0xFFU);
    smem_B[smem_swizzle128_idx(col, 2U * k + 1U)] = static_cast<uint8_t>(v >> 8);
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();

  uint32_t a[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, k0, r1, k1;
    wgmma_rs_a16_lane(tid, r, 0U, r0, k0);
    wgmma_rs_a16_lane(tid, r, 1U, r1, k1);
    const uint32_t lo = A[r0 * WG_K16 + k0];
    const uint32_t hi = A[r1 * WG_K16 + k1];
    a[r] = lo | (hi << 16);
  }

  float d[8];
#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    d[r] = C[row * WG_N + col];
  }

  const uint64_t desc_b = make_wgmma_desc(smem_B);
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
  asm volatile(
      "wgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16 "
      "{%0, %1, %2, %3, %4, %5, %6, %7}, "
      "{%8, %9, %10, %11}, %12, 1, 1, 1, 0;\n"
      : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]),
        "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7])
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "l"(desc_b)
      : "memory");
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    D[row * WG_N + col] = d[r];
  }
}

__global__ void kern_wgmma_rs_bf16_f32(
    const uint16_t* __restrict__ A,
    const uint16_t* __restrict__ B,
    const float* __restrict__ C,
    float* __restrict__ D) {
  __shared__ alignas(1024) uint8_t smem_B[WG_N * 128];
  const unsigned tid = threadIdx.x;

  for (unsigned idx = tid; idx < WG_N * WG_K16; idx += WG_THREADS) {
    const unsigned col = idx / WG_K16;
    const unsigned k = idx % WG_K16;
    const uint16_t v = B[col * WG_K16 + k];
    smem_B[smem_swizzle128_idx(col, 2U * k)] = static_cast<uint8_t>(v & 0xFFU);
    smem_B[smem_swizzle128_idx(col, 2U * k + 1U)] = static_cast<uint8_t>(v >> 8);
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();

  uint32_t a[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, k0, r1, k1;
    wgmma_rs_a16_lane(tid, r, 0U, r0, k0);
    wgmma_rs_a16_lane(tid, r, 1U, r1, k1);
    const uint32_t lo = A[r0 * WG_K16 + k0];
    const uint32_t hi = A[r1 * WG_K16 + k1];
    a[r] = lo | (hi << 16);
  }

  float d[8];
#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    d[r] = C[row * WG_N + col];
  }

  const uint64_t desc_b = make_wgmma_desc(smem_B);
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
  asm volatile(
      "wgmma.mma_async.sync.aligned.m64n16k16.f32.bf16.bf16 "
      "{%0, %1, %2, %3, %4, %5, %6, %7}, "
      "{%8, %9, %10, %11}, %12, 1, 1, 1, 0;\n"
      : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]),
        "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7])
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "l"(desc_b)
      : "memory");
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    D[row * WG_N + col] = d[r];
  }
}

__global__ void kern_wgmma_rs_f16_f16acc(
    const uint16_t* __restrict__ A,
    const uint16_t* __restrict__ B,
    const uint16_t* __restrict__ C,
    uint16_t* __restrict__ D) {
  __shared__ alignas(1024) uint8_t smem_B[WG_N * 128];
  const unsigned tid = threadIdx.x;

  for (unsigned idx = tid; idx < WG_N * WG_K16; idx += WG_THREADS) {
    const unsigned col = idx / WG_K16;
    const unsigned k = idx % WG_K16;
    const uint16_t v = B[col * WG_K16 + k];
    smem_B[smem_swizzle128_idx(col, 2U * k)] = static_cast<uint8_t>(v & 0xFFU);
    smem_B[smem_swizzle128_idx(col, 2U * k + 1U)] = static_cast<uint8_t>(v >> 8);
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();

  uint32_t a[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, k0, r1, k1;
    wgmma_rs_a16_lane(tid, r, 0U, r0, k0);
    wgmma_rs_a16_lane(tid, r, 1U, r1, k1);
    const uint32_t lo = A[r0 * WG_K16 + k0];
    const uint32_t hi = A[r1 * WG_K16 + k1];
    a[r] = lo | (hi << 16);
  }

  uint32_t d[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, c0, r1, c1;
    wgmma_d_f16_lane(tid, r, 0U, r0, c0);
    wgmma_d_f16_lane(tid, r, 1U, r1, c1);
    const uint32_t lo = C[r0 * WG_N + c0];
    const uint32_t hi = C[r1 * WG_N + c1];
    d[r] = lo | (hi << 16);
  }

  const uint64_t desc_b = make_wgmma_desc(smem_B);
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
  asm volatile(
      "wgmma.mma_async.sync.aligned.m64n16k16.f16.f16.f16 "
      "{%0, %1, %2, %3}, "
      "{%4, %5, %6, %7}, %8, 1, 1, 1, 0;\n"
      : "+r"(d[0]), "+r"(d[1]), "+r"(d[2]), "+r"(d[3])
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "l"(desc_b)
      : "memory");
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, c0, r1, c1;
    wgmma_d_f16_lane(tid, r, 0U, r0, c0);
    wgmma_d_f16_lane(tid, r, 1U, r1, c1);
    D[r0 * WG_N + c0] = static_cast<uint16_t>(d[r] & 0xFFFFU);
    D[r1 * WG_N + c1] = static_cast<uint16_t>(d[r] >> 16);
  }
}

__global__ void kern_wgmma_rs_e4m3_f32(
    const uint8_t* __restrict__ A,  // [64 x 32] row-major
    const uint8_t* __restrict__ B,  // [16 x 32] N-major (col * 32 + k)
    const float* __restrict__ C,    // [64 x 16] row-major
    float* __restrict__ D) {
  __shared__ alignas(1024) uint8_t smem_B[WG_N * 128];
  const unsigned tid = threadIdx.x;

  for (unsigned idx = tid; idx < WG_N * WG_K8; idx += WG_THREADS) {
    const unsigned col = idx / WG_K8;
    const unsigned k = idx % WG_K8;
    smem_B[smem_swizzle128_idx(col, k)] = B[col * WG_K8 + k];
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();

  uint32_t a[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, k0, r1, k1, r2, k2, r3, k3;
    wgmma_rs_a8_lane(tid, r, 0U, r0, k0);
    wgmma_rs_a8_lane(tid, r, 1U, r1, k1);
    wgmma_rs_a8_lane(tid, r, 2U, r2, k2);
    wgmma_rs_a8_lane(tid, r, 3U, r3, k3);
    a[r] = static_cast<uint32_t>(A[r0 * WG_K8 + k0]) |
           (static_cast<uint32_t>(A[r1 * WG_K8 + k1]) << 8) |
           (static_cast<uint32_t>(A[r2 * WG_K8 + k2]) << 16) |
           (static_cast<uint32_t>(A[r3 * WG_K8 + k3]) << 24);
  }

  float d[8];
#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    d[r] = C[row * WG_N + col];
  }

  const uint64_t desc_b = make_wgmma_desc(smem_B);
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
  asm volatile(
      "wgmma.mma_async.sync.aligned.m64n16k32.f32.e4m3.e4m3 "
      "{%0, %1, %2, %3, %4, %5, %6, %7}, "
      "{%8, %9, %10, %11}, %12, 1, 1, 1;\n"
      : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]),
        "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7])
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "l"(desc_b)
      : "memory");
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_d_f32_lane(tid, r, row, col);
    D[row * WG_N + col] = d[r];
  }
}

// ---------------------------------------------------------------------------
// 4. Multi-CTA 2D TMA Multicast Helpers & Kernels (TmaClusterMulticast.v)
// ---------------------------------------------------------------------------

static constexpr uint32_t TMA_TILE_W = 16;  // 16 uint32 = 64 bytes per row
static constexpr uint32_t TMA_TILE_H = 16;  // 16 rows
static constexpr uint32_t TMA_TILE_ELEMS = TMA_TILE_W * TMA_TILE_H;
static constexpr uint32_t TMA_TILE_BYTES = TMA_TILE_ELEMS * sizeof(uint32_t);
static constexpr uint32_t SENTINEL_VAL = 0xDEAD0000U;

// Matches tma_row_multicast_mask cx cy y in src/spec/target/TmaClusterMulticast.v
__host__ __device__ __forceinline__ uint16_t tma_row_multicast_mask(
    uint32_t cx, uint32_t cy, uint32_t y) {
  if (y >= cy) return 0;
  uint16_t mask = 0;
  for (uint32_t x = 0; x < cx; ++x) {
    mask |= static_cast<uint16_t>(1U << (x + cx * y));
  }
  return mask;
}

// Matches tma_col_multicast_mask cx cy x in src/spec/target/TmaClusterMulticast.v
__host__ __device__ __forceinline__ uint16_t tma_col_multicast_mask(
    uint32_t cx, uint32_t cy, uint32_t x) {
  if (x >= cx) return 0;
  uint16_t mask = 0;
  for (uint32_t y = 0; y < cy; ++y) {
    mask |= static_cast<uint16_t>(1U << (x + cx * y));
  }
  return mask;
}

__device__ __forceinline__ uint32_t get_cluster_ctarank() {
  uint32_t r;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r));
  return r;
}

__device__ __forceinline__ void mbar_init(uint64_t* mbar, uint32_t count) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;"
               :: "r"(addr), "r"(count) : "memory");
}

__device__ __forceinline__ void mbar_arrive_expect_tx(uint64_t* mbar, uint32_t tx_bytes) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;"
               :: "r"(addr), "r"(tx_bytes) : "memory");
}

__device__ __forceinline__ void mbar_wait_parity(uint64_t* mbar, uint32_t parity) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile(
      "{\n"
      "  .reg .pred P1;\n"
      "WAIT_LOOP_%=:\n"
      "  mbarrier.try_wait.parity.shared::cta.b64 P1, [%0], %1;\n"
      "  @!P1 bra WAIT_LOOP_%=;\n"
      "}\n"
      :: "r"(addr), "r"(parity) : "memory");
}

__device__ __forceinline__ void tma_load_2d_multicast(
    void* smem_dst, const CUtensorMap* tmap, int32_t c0, int32_t c1,
    uint64_t* mbar, uint16_t cta_mask) {
  const uint32_t dst_addr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_dst));
  const uint32_t mbar_addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile(
      "cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster "
      "[%0], [%1, {%2, %3}], [%4], %5;"
      :: "r"(dst_addr), "l"(tmap), "r"(c0), "r"(c1), "r"(mbar_addr), "h"(cta_mask)
      : "memory");
}

__host__ __device__ __forceinline__ uint32_t expected_a_elem(uint32_t y, uint32_t idx) {
  return 0xA0000000U | (y << 16) | idx;
}

__host__ __device__ __forceinline__ uint32_t expected_b_elem(uint32_t x, uint32_t idx) {
  return 0xB0000000U | (x << 16) | idx;
}

// Positive 2D TMA multicast kernel:
//   - Row leader (x == 0) multicasts A-tile y to tma_row_multicast_mask(cx, cy, y)
//   - Col leader (y == 0) multicasts B-tile x to tma_col_multicast_mask(cx, cy, x)
// Every CTA (x, y) in the cx x cy cluster verifies both its received A-tile and B-tile.
__global__ void kern_tma_2d_multicast_pos(
    const __grid_constant__ CUtensorMap tmapA,
    const __grid_constant__ CUtensorMap tmapB,
    uint32_t cx, uint32_t cy,
    uint32_t* __restrict__ mismatches_per_cta) {
  __shared__ alignas(128) uint32_t smemA[TMA_TILE_ELEMS];
  __shared__ alignas(128) uint32_t smemB[TMA_TILE_ELEMS];
  __shared__ alignas(8) uint64_t mbar;

  const uint32_t tid = threadIdx.x;
  const uint32_t rank = get_cluster_ctarank();
  const uint32_t x = rank % cx;
  const uint32_t y = rank / cx;

  for (uint32_t i = tid; i < TMA_TILE_ELEMS; i += blockDim.x) {
    smemA[i] = SENTINEL_VAL;
    smemB[i] = SENTINEL_VAL;
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  if (tid == 0) {
    mbar_init(&mbar, 1U);
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");

  if (tid == 0) {
    mbar_arrive_expect_tx(&mbar, 2U * TMA_TILE_BYTES);
    if (x == 0) {
      const uint16_t row_mask = tma_row_multicast_mask(cx, cy, y);
      tma_load_2d_multicast(smemA, &tmapA, 0, static_cast<int32_t>(y * TMA_TILE_H), &mbar, row_mask);
    }
    if (y == 0) {
      const uint16_t col_mask = tma_col_multicast_mask(cx, cy, x);
      tma_load_2d_multicast(smemB, &tmapB, 0, static_cast<int32_t>(x * TMA_TILE_H), &mbar, col_mask);
    }
    mbar_wait_parity(&mbar, 0U);
  }
  __syncthreads();

  uint32_t local_err = 0;
  for (uint32_t i = tid; i < TMA_TILE_ELEMS; i += blockDim.x) {
    if (smemA[i] != expected_a_elem(y, i)) ++local_err;
    if (smemB[i] != expected_b_elem(x, i)) ++local_err;
  }
  if (local_err > 0) {
    atomicAdd(&mismatches_per_cta[rank], local_err);
  }

  asm volatile("barrier.cluster.arrive.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");
}

// Negative control (wrong multicast mask omitting peer CTA bit):
// Row leader (x == 0) issues multicast with bad_mask = (1u << rank) instead of
// tma_row_multicast_mask(cx, cy, y). Peer CTAs (x > 0) receive 0 bytes and still hold
// SENTINEL_VAL after cluster barrier synchronization (zero deadlock).
__global__ void kern_tma_2d_multicast_neg_bad_mask(
    const __grid_constant__ CUtensorMap tmapA,
    uint32_t cx, uint32_t cy,
    uint32_t* __restrict__ mismatches_per_cta) {
  __shared__ alignas(128) uint32_t smemA[TMA_TILE_ELEMS];
  __shared__ alignas(8) uint64_t mbar;

  const uint32_t tid = threadIdx.x;
  const uint32_t rank = get_cluster_ctarank();
  const uint32_t x = rank % cx;
  const uint32_t y = rank / cx;
  (void)cy;

  for (uint32_t i = tid; i < TMA_TILE_ELEMS; i += blockDim.x) {
    smemA[i] = SENTINEL_VAL;
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  if (tid == 0) {
    mbar_init(&mbar, 1U);
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");

  if (tid == 0 && x == 0) {
    // Deliberate bug: bad_mask only includes sender's own bit, omitting peer (x > 0) CTAs!
    const uint16_t bad_mask = static_cast<uint16_t>(1U << rank);
    mbar_arrive_expect_tx(&mbar, TMA_TILE_BYTES);
    tma_load_2d_multicast(smemA, &tmapA, 0, static_cast<int32_t>(y * TMA_TILE_H), &mbar, bad_mask);
    mbar_wait_parity(&mbar, 0U);
  }
  __syncthreads();
  // Cluster barrier ensures sender's multicast has fully completed before peers inspect SMEM.
  asm volatile("barrier.cluster.arrive.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");

  uint32_t local_err = 0;
  for (uint32_t i = tid; i < TMA_TILE_ELEMS; i += blockDim.x) {
    if (smemA[i] != expected_a_elem(y, i)) ++local_err;
  }
  if (local_err > 0) {
    atomicAdd(&mismatches_per_cta[rank], local_err);
  }

  asm volatile("barrier.cluster.arrive.aligned;" ::: "memory");
  asm volatile("barrier.cluster.wait.aligned;" ::: "memory");
}

// ---------------------------------------------------------------------------
// 5. Host Test Drivers
// ---------------------------------------------------------------------------

static bool run_wgmma_rs_f16_f32_test() {
  std::vector<uint16_t> hA(WG_M * WG_K16), hB(WG_N * WG_K16);
  std::vector<float> hC(WG_M * WG_N), hD(WG_M * WG_N, 0.0f);

  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = static_cast<float>(((static_cast<int>(m * 7 + k * 3) % 13) - 6)) * 0.25f;
      hA[m * WG_K16 + k] = float_to_f16_bits(v);
    }
  }
  for (unsigned n = 0; n < WG_N; ++n) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = static_cast<float>(((static_cast<int>(n * 5 + k * 11) % 11) - 5)) * 0.25f;
      hB[n * WG_K16 + k] = float_to_f16_bits(v);
    }
  }
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      hC[m * WG_N + n] = static_cast<float>((static_cast<int>(m + n) % 9) - 4) * 0.5f;
    }
  }

  uint16_t *dA = nullptr, *dB = nullptr;
  float *dC = nullptr, *dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dB, hB.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dC, hC.size() * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(float)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(float), cudaMemcpyHostToDevice));

  kern_wgmma_rs_f16_f32<<<1, WG_THREADS>>>(dA, dB, dC, dD);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(float), cudaMemcpyDeviceToHost));

  double max_err = 0.0;
  unsigned mismatches = 0;
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      double ref = static_cast<double>(hC[m * WG_N + n]);
      for (unsigned k = 0; k < WG_K16; ++k) {
        ref += static_cast<double>(f16_bits_to_float(hA[m * WG_K16 + k])) *
               static_cast<double>(f16_bits_to_float(hB[n * WG_K16 + k]));
      }
      const double hw = static_cast<double>(hD[m * WG_N + n]);
      const double err = std::fabs(hw - ref);
      if (!std::isfinite(err) || err > max_err) max_err = err;
      if (!std::isfinite(hw) || !(err <= 1e-5)) ++mismatches;
    }
  }

  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dC));
  CHECK_CUDA(cudaFree(dD));
  std::printf("[TEST 1] wgmma RS m64n16k16.f32.f16.f16  : max_err=%.3e mismatches=%u %s\n",
              max_err, mismatches, mismatches == 0 ? "PASS" : "FAIL");
  return mismatches == 0;
}

static bool run_wgmma_rs_bf16_f32_test() {
  std::vector<uint16_t> hA(WG_M * WG_K16), hB(WG_N * WG_K16);
  std::vector<float> hC(WG_M * WG_N), hD(WG_M * WG_N, 0.0f);

  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = static_cast<float>(((static_cast<int>(m * 3 + k * 7) % 15) - 7)) * 0.25f;
      hA[m * WG_K16 + k] = float_to_bf16_bits(v);
    }
  }
  for (unsigned n = 0; n < WG_N; ++n) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = static_cast<float>(((static_cast<int>(n * 9 + k * 5) % 13) - 6)) * 0.25f;
      hB[n * WG_K16 + k] = float_to_bf16_bits(v);
    }
  }
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      hC[m * WG_N + n] = static_cast<float>((static_cast<int>(m * 2 + n) % 11) - 5) * 0.5f;
    }
  }

  uint16_t *dA = nullptr, *dB = nullptr;
  float *dC = nullptr, *dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dB, hB.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dC, hC.size() * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(float)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(float), cudaMemcpyHostToDevice));

  kern_wgmma_rs_bf16_f32<<<1, WG_THREADS>>>(dA, dB, dC, dD);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(float), cudaMemcpyDeviceToHost));

  double max_err = 0.0;
  unsigned mismatches = 0;
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      double ref = static_cast<double>(hC[m * WG_N + n]);
      for (unsigned k = 0; k < WG_K16; ++k) {
        ref += static_cast<double>(bf16_bits_to_float(hA[m * WG_K16 + k])) *
               static_cast<double>(bf16_bits_to_float(hB[n * WG_K16 + k]));
      }
      const double hw = static_cast<double>(hD[m * WG_N + n]);
      const double err = std::fabs(hw - ref);
      if (!std::isfinite(err) || err > max_err) max_err = err;
      if (!std::isfinite(hw) || !(err <= 1e-5)) ++mismatches;
    }
  }

  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dC));
  CHECK_CUDA(cudaFree(dD));
  std::printf("[TEST 2] wgmma RS m64n16k16.f32.bf16.bf16: max_err=%.3e mismatches=%u %s\n",
              max_err, mismatches, mismatches == 0 ? "PASS" : "FAIL");
  return mismatches == 0;
}

static bool run_wgmma_rs_f16_f16acc_test() {
  std::vector<uint16_t> hA(WG_M * WG_K16), hB(WG_N * WG_K16);
  std::vector<uint16_t> hC(WG_M * WG_N), hD(WG_M * WG_N, 0);

  // Mix dyadic and non-dyadic FP16 values to exercise FP16 accumulator rounding envelope
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = (static_cast<float>((static_cast<int>(m * 13 + k * 7) % 19) - 9)) * 0.13f;
      hA[m * WG_K16 + k] = float_to_f16_bits(v);
    }
  }
  for (unsigned n = 0; n < WG_N; ++n) {
    for (unsigned k = 0; k < WG_K16; ++k) {
      float v = (static_cast<float>((static_cast<int>(n * 11 + k * 5) % 17) - 8)) * 0.11f;
      hB[n * WG_K16 + k] = float_to_f16_bits(v);
    }
  }
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      float v = (static_cast<float>((static_cast<int>(m + n * 3) % 13) - 6)) * 0.37f;
      hC[m * WG_N + n] = float_to_f16_bits(v);
    }
  }

  uint16_t *dA = nullptr, *dB = nullptr, *dC = nullptr, *dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dB, hB.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dC, hC.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));

  kern_wgmma_rs_f16_f16acc<<<1, WG_THREADS>>>(dA, dB, dC, dD);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(uint16_t), cudaMemcpyDeviceToHost));

  // Verify against h100_wgmma_fp16_acc_parameters:
  //   mma_rounding_allowances = 20, mma_denominator = 2^10, mma_flush_noise = 2^-14
  const double flush_noise = std::ldexp(1.0, -14);
  double max_ratio = 0.0;
  unsigned violations = 0;
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      const double c_val = static_cast<double>(f16_bits_to_float(hC[m * WG_N + n]));
      double exact = c_val;
      double norm = std::fabs(c_val);
      for (unsigned k = 0; k < WG_K16; ++k) {
        const double av = static_cast<double>(f16_bits_to_float(hA[m * WG_K16 + k]));
        const double bv = static_cast<double>(f16_bits_to_float(hB[n * WG_K16 + k]));
        exact += av * bv;
        norm += std::fabs(av * bv);
      }
      const double hw = static_cast<double>(f16_bits_to_float(hD[m * WG_N + n]));
      const double err = std::fabs(hw - exact);
      const double budget = (20.0 / 1024.0) * norm + flush_noise;
      const double ratio = err / budget;
      if (!std::isfinite(ratio) || ratio > max_ratio) max_ratio = ratio;
      if (!std::isfinite(hw) || !(err <= budget)) ++violations;
    }
  }

  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dC));
  CHECK_CUDA(cudaFree(dD));
  std::printf("[TEST 3] wgmma RS m64n16k16.f16.f16.f16  : max_err/budget=%.4f violations=%u %s\n",
              max_ratio, violations, violations == 0 ? "PASS" : "FAIL");
  return violations == 0;
}

static bool run_wgmma_rs_e4m3_f32_test() {
  std::vector<uint8_t> hA(WG_M * WG_K8), hB(WG_N * WG_K8);
  std::vector<float> hC(WG_M * WG_N), hD(WG_M * WG_N, 0.0f);

  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned k = 0; k < WG_K8; ++k) {
      const int sign = static_cast<int>((m + k) & 1U);
      const int exp = 5 + static_cast<int>((m * 3 + k) % 4);  // 2^-2 .. 2^1
      const int mant = static_cast<int>((m + k * 5) & 7U);
      hA[m * WG_K8 + k] = encode_e4m3_small(sign, exp, mant);
    }
  }
  for (unsigned n = 0; n < WG_N; ++n) {
    for (unsigned k = 0; k < WG_K8; ++k) {
      const int sign = static_cast<int>((n * 3 + k) & 1U);
      const int exp = 5 + static_cast<int>((n + k * 3) % 4);
      const int mant = static_cast<int>((n * 5 + k) & 7U);
      hB[n * WG_K8 + k] = encode_e4m3_small(sign, exp, mant);
    }
  }
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      hC[m * WG_N + n] = static_cast<float>((static_cast<int>(m + n * 7) % 9) - 4) * 0.25f;
    }
  }

  uint8_t *dA = nullptr, *dB = nullptr;
  float *dC = nullptr, *dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size()));
  CHECK_CUDA(cudaMalloc(&dB, hB.size()));
  CHECK_CUDA(cudaMalloc(&dC, hC.size() * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(float)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size(), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size(), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(float), cudaMemcpyHostToDevice));

  kern_wgmma_rs_e4m3_f32<<<1, WG_THREADS>>>(dA, dB, dC, dD);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(float), cudaMemcpyDeviceToHost));

  double max_err = 0.0;
  unsigned mismatches = 0;
  for (unsigned m = 0; m < WG_M; ++m) {
    for (unsigned n = 0; n < WG_N; ++n) {
      double ref = static_cast<double>(hC[m * WG_N + n]);
      for (unsigned k = 0; k < WG_K8; ++k) {
        ref += e4m3_bits_to_double(hA[m * WG_K8 + k]) *
               e4m3_bits_to_double(hB[n * WG_K8 + k]);
      }
      const double hw = static_cast<double>(hD[m * WG_N + n]);
      const double err = std::fabs(hw - ref);
      if (!std::isfinite(err) || err > max_err) max_err = err;
      if (!std::isfinite(hw) || !(err <= 1e-4)) ++mismatches;
    }
  }

  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dC));
  CHECK_CUDA(cudaFree(dD));
  std::printf("[TEST 4] wgmma RS m64n16k32.f32.e4m3.e4m3: max_err=%.3e mismatches=%u %s\n",
              max_err, mismatches, mismatches == 0 ? "PASS" : "FAIL");
  return mismatches == 0;
}

static CUtensorMap encode_2d_u32_tmap(void* dev_ptr, uint32_t num_tiles) {
  CUtensorMap tmap{};
  const cuuint64_t global_dims[2] = {TMA_TILE_W, static_cast<cuuint64_t>(num_tiles) * TMA_TILE_H};
  const cuuint64_t global_strides[1] = {TMA_TILE_W * sizeof(uint32_t)};
  const cuuint32_t box_dims[2] = {TMA_TILE_W, TMA_TILE_H};
  const cuuint32_t elem_strides[2] = {1, 1};
  CHECK_CU(cuTensorMapEncodeTiled(
      &tmap, CU_TENSOR_MAP_DATA_TYPE_UINT32, 2, dev_ptr,
      global_dims, global_strides, box_dims, elem_strides,
      CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
      CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
  return tmap;
}

static bool run_tma_2d_multicast_pos_test(uint32_t cx, uint32_t cy) {
  const uint32_t ncta = cx * cy;
  std::vector<uint32_t> hA(cy * TMA_TILE_ELEMS), hB(cx * TMA_TILE_ELEMS);
  for (uint32_t y = 0; y < cy; ++y) {
    for (uint32_t i = 0; i < TMA_TILE_ELEMS; ++i) {
      hA[y * TMA_TILE_ELEMS + i] = expected_a_elem(y, i);
    }
  }
  for (uint32_t x = 0; x < cx; ++x) {
    for (uint32_t i = 0; i < TMA_TILE_ELEMS; ++i) {
      hB[x * TMA_TILE_ELEMS + i] = expected_b_elem(x, i);
    }
  }

  uint32_t *dA = nullptr, *dB = nullptr, *dErr = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&dB, hB.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&dErr, ncta * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemset(dErr, 0, ncta * sizeof(uint32_t)));

  const CUtensorMap tmapA = encode_2d_u32_tmap(dA, cy);
  const CUtensorMap tmapB = encode_2d_u32_tmap(dB, cx);

  cudaLaunchConfig_t cfg{};
  cfg.gridDim = dim3(cx, cy, 1);
  cfg.blockDim = dim3(WG_THREADS, 1, 1);
  cudaLaunchAttribute attr[1];
  attr[0].id = cudaLaunchAttributeClusterDimension;
  attr[0].val.clusterDim.x = cx;
  attr[0].val.clusterDim.y = cy;
  attr[0].val.clusterDim.z = 1;
  cfg.attrs = attr;
  cfg.numAttrs = 1;

  CHECK_CUDA(cudaLaunchKernelEx(&cfg, kern_tma_2d_multicast_pos, tmapA, tmapB, cx, cy, dErr));
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<uint32_t> hErr(ncta, 0);
  CHECK_CUDA(cudaMemcpy(hErr.data(), dErr, ncta * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  uint32_t total_err = 0;
  for (uint32_t r = 0; r < ncta; ++r) total_err += hErr[r];

  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dErr));
  std::printf("[TEST 5] TMA 2D multicast cluster(%ux%ux1) : total_mismatches=%u %s\n",
              cx, cy, total_err, total_err == 0 ? "PASS" : "FAIL");
  return total_err == 0;
}

static bool run_tma_2d_multicast_neg_test() {
  const uint32_t cx = 2, cy = 2, ncta = 4;
  std::vector<uint32_t> hA(cy * TMA_TILE_ELEMS);
  for (uint32_t y = 0; y < cy; ++y) {
    for (uint32_t i = 0; i < TMA_TILE_ELEMS; ++i) {
      hA[y * TMA_TILE_ELEMS + i] = expected_a_elem(y, i);
    }
  }

  uint32_t *dA = nullptr, *dErr = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&dErr, ncta * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemset(dErr, 0, ncta * sizeof(uint32_t)));

  const CUtensorMap tmapA = encode_2d_u32_tmap(dA, cy);

  cudaLaunchConfig_t cfg{};
  cfg.gridDim = dim3(cx, cy, 1);
  cfg.blockDim = dim3(WG_THREADS, 1, 1);
  cudaLaunchAttribute attr[1];
  attr[0].id = cudaLaunchAttributeClusterDimension;
  attr[0].val.clusterDim.x = cx;
  attr[0].val.clusterDim.y = cy;
  attr[0].val.clusterDim.z = 1;
  cfg.attrs = attr;
  cfg.numAttrs = 1;

  CHECK_CUDA(cudaLaunchKernelEx(&cfg, kern_tma_2d_multicast_neg_bad_mask, tmapA, cx, cy, dErr));
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<uint32_t> hErr(ncta, 0);
  CHECK_CUDA(cudaMemcpy(hErr.data(), dErr, ncta * sizeof(uint32_t), cudaMemcpyDeviceToHost));

  // Ranks 0, 2 (x == 0, sender included in bad_mask) must have 0 mismatches;
  // Ranks 1, 3 (x == 1, omitted from bad_mask) must have all TMA_TILE_ELEMS mismatches.
  const bool neg_ok = (hErr[0] == 0) && (hErr[2] == 0) &&
                      (hErr[1] == TMA_TILE_ELEMS) && (hErr[3] == TMA_TILE_ELEMS);
  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dErr));
  std::printf("[TEST 6] TMA 2D multicast NEG bad mask   : errs=[%u,%u,%u,%u] %s\n",
              hErr[0], hErr[1], hErr[2], hErr[3], neg_ok ? "PASS (expected mismatch observed)" : "FAIL");
  return neg_ok;
}

int main() {
  CHECK_CU(cuInit(0));
  int dev = 0;
  CHECK_CUDA(cudaGetDevice(&dev));
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, dev));
  std::printf("Device: %s (sm_%d%d)\n", prop.name, prop.major, prop.minor);

  bool ok = true;
  ok &= run_wgmma_rs_f16_f32_test();
  ok &= run_wgmma_rs_bf16_f32_test();
  ok &= run_wgmma_rs_f16_f16acc_test();
  ok &= run_wgmma_rs_e4m3_f32_test();
  ok &= run_tma_2d_multicast_pos_test(2, 2);
  ok &= run_tma_2d_multicast_pos_test(4, 2);
  ok &= run_tma_2d_multicast_neg_test();

  std::printf("Overall Track B litmus: %s\n", ok ? "ALL PASSED" : "FAILED");
  return ok ? 0 : 1;
}
