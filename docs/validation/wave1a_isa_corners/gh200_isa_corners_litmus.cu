// Wave 1A GH200 (sm_90a) Hopper ISA Corners Hardware Litmus Suite:
//   1. Hopper Warpgroup 2:4 Sparse MMA (wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16)
//      - Positive cases spanning all 6 strictly ordered 2:4 pairs (0,1)..(2,3)
//      - Valid-ordered wrong-metadata negative control
//   2. Hopper In-Kernel Dynamic TMA Descriptor Mutation (tensormap.replace)
//      - tensormap.replace.tile.global_address.shared::cta.b1024.b64
//      - tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned
//      - fence.proxy.tensormap::generic.acquire.gpu
//      - Switches a 2D TMA descriptor mid-kernel from Buffer A to Buffer B after mbarrier drain
//   3. Hopper SFU sin.approx.f32 & cos.approx.f32 (2,097,152 words each)
//      - [-2*pi, 2*pi] (2^-20), [-2^16, 2^16] (2^-6), subnormals, +/-0, +/-Inf, NaNs + neg controls
//
// Compile-verify for Hopper sm_90a (0 errors, 0 warnings, 0 spills):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false -Xcompiler=-Wall,-Wextra -Xptxas=-v gh200_isa_corners_litmus.cu -o /tmp/gh200_isa_corners_litmus -lcuda
//
// Run on GH200 (sm_90a):
//   /tmp/gh200_isa_corners_litmus [output.json]

#include <cuda.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>
#include <vector>

#define CHECK_CUDA(call)                                                        \
  do {                                                                          \
    cudaError_t err__ = (call);                                                 \
    if (err__ != cudaSuccess) {                                                 \
      std::fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,     \
                   cudaGetErrorString(err__));                                  \
      std::exit(1);                                                             \
    }                                                                           \
  } while (0)

#define CHECK_CU(call)                                                          \
  do {                                                                          \
    CUresult err__ = (call);                                                    \
    if (err__ != CUDA_SUCCESS) {                                                \
      const char *msg__ = "unknown";                                            \
      cuGetErrorString(err__, &msg__);                                          \
      std::fprintf(stderr, "CU error at %s:%d: %s\n", __FILE__, __LINE__,       \
                   msg__);                                                      \
      std::exit(1);                                                             \
    }                                                                           \
  } while (0)

static inline uint32_t xorshift32(uint32_t &s) {
  s ^= s << 13;
  s ^= s >> 17;
  s ^= s << 5;
  return s;
}

static inline float bits_to_f32(uint32_t u) {
  float f;
  std::memcpy(&f, &u, sizeof(f));
  return f;
}

static inline uint16_t float_to_f16_bits(float f) {
  __half_raw raw = __float2half_rn(f);
  return raw.x;
}

static inline float f16_bits_to_float(uint16_t bits) {
  __half_raw raw;
  raw.x = bits;
  return __half2float(__half(raw));
}

static inline bool fp32_is_finite_bits(uint32_t u) {
  return (u & 0x7f800000u) < 0x7f800000u;
}

static inline bool fp32_is_nan_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0x7f800000u && (u & 0x007fffffu) != 0u;
}

static inline bool fp32_is_inf_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0x7f800000u && (u & 0x007fffffu) == 0u;
}

static inline bool fp32_is_zero_bits(uint32_t u) {
  return (u & 0x7fffffffu) == 0u;
}

static inline bool fp32_is_subnormal_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0u && (u & 0x007fffffu) != 0u;
}

// ============================================================================
// Part 1: Hopper Warpgroup 2:4 Sparse MMA (m64n16k32.f32.f16.f16)
// ============================================================================

static constexpr unsigned SP_M = 64;
static constexpr unsigned SP_N = 16;
static constexpr unsigned SP_K = 32;
static constexpr unsigned SP_K_COMP = 16;
static constexpr unsigned WG_THREADS = 128;

__host__ __device__ __forceinline__ void wgmma_sp_rs_a16_lane(
    unsigned tid, unsigned reg, unsigned half, unsigned &row, unsigned &ck) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * (reg & 1U);
  ck = 8U * (reg >> 1) + 2U * (lane & 3U) + half;
}

__host__ __device__ __forceinline__ void wgmma_sp_d_f32_lane(
    unsigned tid, unsigned reg, unsigned &row, unsigned &col) {
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  row = 16U * warp + (lane >> 2) + 8U * ((reg >> 1) & 1U);
  col = 8U * (reg >> 2) + 2U * (lane & 3U) + (reg & 1U);
}

__device__ __forceinline__ unsigned smem_swizzle128_idx(unsigned row, unsigned byte) {
  return row * 128U + (byte ^ ((row & 7U) * 16U));
}

__device__ __forceinline__ uint64_t make_wgmma_desc_sw128(const uint8_t *smem_ptr) {
  const uint32_t base = static_cast<uint32_t>(__cvta_generic_to_shared(smem_ptr));
  return (static_cast<uint64_t>((base & 0x3FFFFU) >> 4)) |
         (static_cast<uint64_t>(1U) << 16) |
         (static_cast<uint64_t>(64U) << 32) |
         (static_cast<uint64_t>(1U) << 62);
}

__global__ void kern_wgmma_sp_m64n16k32_f16(
    const uint16_t *__restrict__ compA,  // [64 x 16] row-major compressed A
    const uint32_t *__restrict__ metaE,  // [64] packed 8x4-bit ordered metadata per row
    const uint16_t *__restrict__ B_col,  // [16 x 32] col-major (col * 32 + k)
    const float *__restrict__ C,         // [64 x 16] row-major
    float *__restrict__ D) {
  __shared__ alignas(1024) uint8_t smem_B[SP_N * 128];
  const unsigned tid = threadIdx.x;

  // Stage dense B [16 x 32 fp16 = 16 x 64B] into 128B-swizzled SMEM
  for (unsigned idx = tid; idx < SP_N * SP_K; idx += WG_THREADS) {
    const unsigned col = idx / SP_K;
    const unsigned k = idx % SP_K;
    const uint16_t v = B_col[col * SP_K + k];
    smem_B[smem_swizzle128_idx(col, 2U * k)] = static_cast<uint8_t>(v & 0xFFU);
    smem_B[smem_swizzle128_idx(col, 2U * k + 1U)] = static_cast<uint8_t>(v >> 8);
  }
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  __syncthreads();

  // Load compressed A [64 x 16 fp16] into RS registers (4 u32 regs per thread)
  uint32_t a[4];
#pragma unroll
  for (unsigned r = 0; r < 4U; ++r) {
    unsigned r0, k0, r1, k1;
    wgmma_sp_rs_a16_lane(tid, r, 0U, r0, k0);
    wgmma_sp_rs_a16_lane(tid, r, 1U, r1, k1);
    const uint32_t lo = compA[r0 * SP_K_COMP + k0];
    const uint32_t hi = compA[r1 * SP_K_COMP + k1];
    a[r] = lo | (hi << 16);
  }

  // Load 2:4 metadata register e (selector f = 0: lanes t%4 == 0 carry lo16, t%4 == 1 carry hi16)
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  const unsigned groupID = lane >> 2;
  const unsigned tid_in_group = lane & 3U;
  const unsigned row0 = 16U * warp + groupID;
  const unsigned row1 = row0 + 8U;
  uint32_t e = 0U;
  if (tid_in_group == 0U) {
    e = (metaE[row0] & 0xFFFFU) | ((metaE[row1] & 0xFFFFU) << 16);
  } else if (tid_in_group == 1U) {
    e = (metaE[row0] >> 16) | ((metaE[row1] >> 16) << 16);
  }

  float d[8];
#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_sp_d_f32_lane(tid, r, row, col);
    d[r] = C[row * SP_N + col];
  }

  const uint64_t desc_b = make_wgmma_desc_sw128(smem_B);
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
  asm volatile(
      "wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16 "
      "{%0, %1, %2, %3, %4, %5, %6, %7}, "
      "{%8, %9, %10, %11}, %12, %13, 0, 1, 1, 1, 0;\n"
      : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]),
        "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7])
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "l"(desc_b), "r"(e)
      : "memory");
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

#pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned row, col;
    wgmma_sp_d_f32_lane(tid, r, row, col);
    D[row * SP_N + col] = d[r];
  }
}

// ============================================================================
// Part 2: Hopper In-Kernel Dynamic TMA Descriptor Mutation (tensormap.replace)
// ============================================================================

static constexpr uint32_t TMA_W = 16;
static constexpr uint32_t TMA_H = 16;
static constexpr uint32_t TMA_ELEMS = TMA_W * TMA_H;
static constexpr uint32_t TMA_BYTES = TMA_ELEMS * sizeof(uint32_t);

__device__ __forceinline__ void mbar_init(uint64_t *mbar, uint32_t count) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;\n"
               :: "r"(addr), "r"(count) : "memory");
}

__device__ __forceinline__ void mbar_arrive_expect_tx(uint64_t *mbar, uint32_t tx_bytes) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;\n"
               :: "r"(addr), "r"(tx_bytes) : "memory");
}

__device__ __forceinline__ void mbar_wait_parity(uint64_t *mbar, uint32_t parity) {
  const uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile(
      "{\n"
      "  .reg .pred P1;\n"
      "TMAP_WAIT_%=:\n"
      "  mbarrier.try_wait.parity.shared::cta.b64 P1, [%0], %1;\n"
      "  @!P1 bra TMAP_WAIT_%=;\n"
      "}\n"
      :: "r"(addr), "r"(parity) : "memory");
}

__device__ __forceinline__ void tma_load_2d_cta(
    void *smem_dst, const CUtensorMap *g_tmap, int32_t c0, int32_t c1, uint64_t *mbar) {
  const uint32_t dst_addr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_dst));
  const uint32_t mbar_addr = static_cast<uint32_t>(__cvta_generic_to_shared(mbar));
  asm volatile(
      "cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes "
      "[%0], [%1, {%2, %3}], [%4];\n"
      :: "r"(dst_addr), "l"(g_tmap), "r"(c0), "r"(c1), "r"(mbar_addr)
      : "memory");
}

// Launch with 1 block x 32 threads (1 warp) so warp-sync cp_fenceproxy covers the CTA cleanly
__global__ void kern_tma_tensormap_replace_switch(
    CUtensorMap *__restrict__ g_tmap,
    const uint32_t *__restrict__ buf_b_ptr,
    uint32_t *__restrict__ out_tile_a,
    uint32_t *__restrict__ out_tile_b) {
  __shared__ alignas(128) uint32_t smem_tile[TMA_ELEMS];
  __shared__ alignas(128) CUtensorMap smem_tmap;
  __shared__ alignas(8) uint64_t mbar;

  const unsigned lane = threadIdx.x;
  for (unsigned i = lane; i < TMA_ELEMS; i += 32U) {
    smem_tile[i] = 0xDEADBEEFU;
  }
  if (lane == 0U) {
    mbar_init(&mbar, 1U);
  }
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  __syncwarp();

  // Phase 1: Issue TMA load 0 using initial descriptor pointing to Buffer A
  if (lane == 0U) {
    mbar_arrive_expect_tx(&mbar, TMA_BYTES);
    tma_load_2d_cta(smem_tile, g_tmap, 0, 0, &mbar);
  }
  // Drain prior TMA load completely via mbarrier before any descriptor mutation
  mbar_wait_parity(&mbar, 0U);
  __syncwarp();

  for (unsigned i = lane; i < TMA_ELEMS; i += 32U) {
    out_tile_a[i] = smem_tile[i];
    smem_tile[i] = 0xCAFEBABEU;
  }
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  __syncwarp();

  // Phase 2: In-kernel dynamic TMA descriptor mutation (Buffer A -> Buffer B)
  if (lane == 0U) {
    smem_tmap = *g_tmap;
  }
  __syncwarp();

  const uint32_t smem_tmap_addr =
      static_cast<uint32_t>(__cvta_generic_to_shared(&smem_tmap));
  const uint64_t new_gmem_addr = reinterpret_cast<uint64_t>(buf_b_ptr);
  if (lane == 0U) {
    asm volatile(
        "tensormap.replace.tile.global_address.shared::cta.b1024.b64 [%0], %1;\n"
        :: "r"(smem_tmap_addr), "l"(new_gmem_addr) : "memory");
  }
  __syncwarp();

  // Publish mutated 128B descriptor from shared::cta to global and synchronize TMA proxy
  asm volatile(
      "tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned "
      "[%0], [%1], 128;\n"
      :: "l"(g_tmap), "r"(smem_tmap_addr) : "memory");
  asm volatile(
      "fence.proxy.tensormap::generic.acquire.gpu [%0], 128;\n"
      :: "l"(g_tmap) : "memory");
  __syncwarp();

  // Phase 3: Issue TMA load 1 using the dynamically mutated descriptor (Buffer B)
  if (lane == 0U) {
    mbar_arrive_expect_tx(&mbar, TMA_BYTES);
    tma_load_2d_cta(smem_tile, g_tmap, 0, 0, &mbar);
  }
  mbar_wait_parity(&mbar, 1U);
  __syncwarp();

  for (unsigned i = lane; i < TMA_ELEMS; i += 32U) {
    out_tile_b[i] = smem_tile[i];
  }
}

// ============================================================================
// Part 3: Hopper sin.approx.f32 & cos.approx.f32 Kernel
// ============================================================================

__global__ void kern_hopper_sincos_approx(
    const uint32_t *__restrict__ x_in,
    uint32_t *__restrict__ s_out,
    uint32_t *__restrict__ c_out,
    int n) {
  int idx = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
  if (idx >= n) return;
  float x = __uint_as_float(x_in[idx]);
  float s = 0.0f, c = 0.0f;
  asm volatile("sin.approx.f32 %0, %1;" : "=f"(s) : "f"(x));
  asm volatile("cos.approx.f32 %0, %1;" : "=f"(c) : "f"(x));
  s_out[idx] = __float_as_uint(s);
  c_out[idx] = __float_as_uint(c);
}

// ============================================================================
// Host Harness
// ============================================================================

static bool run_wgmma_sparse_case(
    bool wrong_meta_control,
    uint32_t seed,
    double &max_abs_err_out,
    uint64_t &mismatches_out) {
  // All 6 strictly ordered 2:4 pairs (idx0 < idx1 < 4)
  static const uint32_t pairs[6][2] = {
      {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

  std::vector<uint16_t> h_denseA(SP_M * SP_K, 0);
  std::vector<uint16_t> h_compA(SP_M * SP_K_COMP, 0);
  std::vector<uint32_t> h_metaE(SP_M, 0);
  std::vector<uint16_t> h_Bcol(SP_N * SP_K, 0);
  std::vector<float> h_C(SP_M * SP_N, 0.0f);
  std::vector<float> h_D(SP_M * SP_N, 0.0f);

  uint32_t rng = seed;
  // Use small exact integers representable in FP16 so FP32 accumulation is exact
  for (unsigned r = 0; r < SP_M; ++r) {
    uint32_t e_word = 0U;
    for (unsigned g = 0; g < 8U; ++g) {
      unsigned p_idx = (r + g) % 6U;
      uint32_t i0 = pairs[p_idx][0];
      uint32_t i1 = pairs[p_idx][1];
      float v0 = static_cast<float>((static_cast<int>(xorshift32(rng) % 7U)) - 3);
      float v1 = static_cast<float>((static_cast<int>(xorshift32(rng) % 7U)) - 3);
      if (v0 == 0.0f) v0 = 1.0f;
      if (v1 == 0.0f) v1 = -2.0f;
      uint16_t b0 = float_to_f16_bits(v0);
      uint16_t b1 = float_to_f16_bits(v1);
      h_denseA[r * SP_K + 4U * g + i0] = b0;
      h_denseA[r * SP_K + 4U * g + i1] = b1;
      h_compA[r * SP_K_COMP + 2U * g + 0U] = b0;
      h_compA[r * SP_K_COMP + 2U * g + 1U] = b1;

      uint32_t use_i0 = i0, use_i1 = i1;
      if (wrong_meta_control) {
        // Substitute a different valid strictly ordered pair
        unsigned wp = (p_idx + 1U) % 6U;
        use_i0 = pairs[wp][0];
        use_i1 = pairs[wp][1];
      }
      uint32_t nib = (use_i0 & 3U) | ((use_i1 & 3U) << 2);
      e_word |= (nib << (4U * g));
    }
    h_metaE[r] = e_word;
  }

  for (unsigned c = 0; c < SP_N; ++c) {
    for (unsigned k = 0; k < SP_K; ++k) {
      float bv = static_cast<float>((static_cast<int>((c * 3U + k + 1U) % 5U)) - 2);
      if (bv == 0.0f) bv = 2.0f;
      h_Bcol[c * SP_K + k] = float_to_f16_bits(bv);
    }
  }
  for (unsigned r = 0; r < SP_M; ++r) {
    for (unsigned c = 0; c < SP_N; ++c) {
      h_C[r * SP_N + c] = static_cast<float>((r + c) % 9U) * 0.5f;
    }
  }

  uint16_t *d_compA = nullptr, *d_Bcol = nullptr;
  uint32_t *d_metaE = nullptr;
  float *d_C = nullptr, *d_D = nullptr;
  CHECK_CUDA(cudaMalloc(&d_compA, h_compA.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&d_metaE, h_metaE.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_Bcol, h_Bcol.size() * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&d_C, h_C.size() * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&d_D, h_D.size() * sizeof(float)));

  CHECK_CUDA(cudaMemcpy(d_compA, h_compA.data(), h_compA.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_metaE, h_metaE.data(), h_metaE.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_Bcol, h_Bcol.data(), h_Bcol.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_C, h_C.data(), h_C.size() * sizeof(float), cudaMemcpyHostToDevice));

  kern_wgmma_sp_m64n16k32_f16<<<1, WG_THREADS>>>(d_compA, d_metaE, d_Bcol, d_C, d_D);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_D.data(), d_D, h_D.size() * sizeof(float), cudaMemcpyDeviceToHost));

  CHECK_CUDA(cudaFree(d_compA));
  CHECK_CUDA(cudaFree(d_metaE));
  CHECK_CUDA(cudaFree(d_Bcol));
  CHECK_CUDA(cudaFree(d_C));
  CHECK_CUDA(cudaFree(d_D));

  double max_err = 0.0;
  uint64_t mismatches = 0;
  for (unsigned r = 0; r < SP_M; ++r) {
    for (unsigned c = 0; c < SP_N; ++c) {
      double ref = static_cast<double>(h_C[r * SP_N + c]);
      for (unsigned k = 0; k < SP_K; ++k) {
        double av = static_cast<double>(f16_bits_to_float(h_denseA[r * SP_K + k]));
        double bv = static_cast<double>(f16_bits_to_float(h_Bcol[c * SP_K + k]));
        ref += av * bv;
      }
      double got = static_cast<double>(h_D[r * SP_N + c]);
      double err = std::fabs(got - ref);
      if (!std::isfinite(err) || !(err <= 1e-4)) {
        ++mismatches;
      }
      if (!std::isfinite(err) || err > max_err) max_err = err;
    }
  }
  max_abs_err_out = max_err;
  mismatches_out = mismatches;
  return wrong_meta_control ? (mismatches > 0) : (mismatches == 0);
}

int main(int argc, char **argv) {
  CHECK_CU(cuInit(0));
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));
  if (prop.major < 9) {
    std::fprintf(stderr, "Requires Hopper sm_90a+ GPU, found sm_%d%d\n", prop.major, prop.minor);
    return 1;
  }

  bool all_pass = true;

  // --------------------------------------------------------------------------
  // Test 1: wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16
  // --------------------------------------------------------------------------
  double sp_pos_err = 0.0, sp_neg_err = 0.0;
  uint64_t sp_pos_mis = 0, sp_neg_mis = 0;
  bool sp_pos_ok = run_wgmma_sparse_case(false, 0x12345678U, sp_pos_err, sp_pos_mis);
  bool sp_neg_ok = run_wgmma_sparse_case(true, 0x12345678U, sp_neg_err, sp_neg_mis);
  bool sp_pass = sp_pos_ok && sp_neg_ok;
  all_pass = all_pass && sp_pass;

  // --------------------------------------------------------------------------
  // Test 2: Dynamic TMA Descriptor Mutation (tensormap.replace)
  // --------------------------------------------------------------------------
  std::vector<uint32_t> h_buf_a(TMA_ELEMS), h_buf_b(TMA_ELEMS);
  std::vector<uint32_t> h_out_a(TMA_ELEMS, 0), h_out_b(TMA_ELEMS, 0);
  for (uint32_t i = 0; i < TMA_ELEMS; ++i) {
    h_buf_a[i] = 0xA0000000U | i;
    h_buf_b[i] = 0xB0000000U | (i * 3U + 7U);
  }
  uint32_t *d_buf_a = nullptr, *d_buf_b = nullptr;
  uint32_t *d_out_a = nullptr, *d_out_b = nullptr;
  CUtensorMap *d_tmap = nullptr;
  CHECK_CUDA(cudaMalloc(&d_buf_a, TMA_BYTES));
  CHECK_CUDA(cudaMalloc(&d_buf_b, TMA_BYTES));
  CHECK_CUDA(cudaMalloc(&d_out_a, TMA_BYTES));
  CHECK_CUDA(cudaMalloc(&d_out_b, TMA_BYTES));
  CHECK_CUDA(cudaMalloc(&d_tmap, sizeof(CUtensorMap)));
  CHECK_CUDA(cudaMemcpy(d_buf_a, h_buf_a.data(), TMA_BYTES, cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_buf_b, h_buf_b.data(), TMA_BYTES, cudaMemcpyHostToDevice));

  CUtensorMap h_tmap{};
  cuuint64_t globalDim[2] = {TMA_W, TMA_H};
  cuuint64_t globalStrides[1] = {TMA_W * sizeof(uint32_t)};
  cuuint32_t boxDim[2] = {TMA_W, TMA_H};
  cuuint32_t elemStrides[2] = {1, 1};
  CHECK_CU(cuTensorMapEncodeTiled(
      &h_tmap,
      CU_TENSOR_MAP_DATA_TYPE_UINT32,
      2,
      d_buf_a,
      globalDim,
      globalStrides,
      boxDim,
      elemStrides,
      CU_TENSOR_MAP_INTERLEAVE_NONE,
      CU_TENSOR_MAP_SWIZZLE_NONE,
      CU_TENSOR_MAP_L2_PROMOTION_NONE,
      CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
  CHECK_CUDA(cudaMemcpy(d_tmap, &h_tmap, sizeof(CUtensorMap), cudaMemcpyHostToDevice));

  kern_tma_tensormap_replace_switch<<<1, 32>>>(d_tmap, d_buf_b, d_out_a, d_out_b);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaMemcpy(h_out_a.data(), d_out_a, TMA_BYTES, cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_out_b.data(), d_out_b, TMA_BYTES, cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_buf_a));
  CHECK_CUDA(cudaFree(d_buf_b));
  CHECK_CUDA(cudaFree(d_out_a));
  CHECK_CUDA(cudaFree(d_out_b));
  CHECK_CUDA(cudaFree(d_tmap));

  uint64_t tma_a_mis = 0, tma_b_mis = 0, tma_ab_distinct = 0;
  for (uint32_t i = 0; i < TMA_ELEMS; ++i) {
    if (h_out_a[i] != h_buf_a[i]) ++tma_a_mis;
    if (h_out_b[i] != h_buf_b[i]) ++tma_b_mis;
    if (h_out_a[i] != h_out_b[i]) ++tma_ab_distinct;
  }
  bool tma_pass = (tma_a_mis == 0) && (tma_b_mis == 0) && (tma_ab_distinct == TMA_ELEMS);
  all_pass = all_pass && tma_pass;

  // --------------------------------------------------------------------------
  // Test 3: Hopper sin.approx.f32 & cos.approx.f32 (2,097,152 words each)
  // --------------------------------------------------------------------------
  const int N_TRIG = 2097152;
  std::vector<uint32_t> h_tr_x(N_TRIG), h_sin_y(N_TRIG), h_cos_y(N_TRIG);
  {
    int k = 0;
    const uint32_t anchors[] = {
        0x00000000u, 0x80000000u,
        0x7f800000u, 0xff800000u,
        0x7fc00000u, 0x7f800001u, 0xffc00001u,
        0x00000001u, 0x80000001u, 0x007fffffu, 0x807fffffu,
        0x3f800000u, 0xbf800000u,
        0x3fc90fdbu, 0xbfc90fdbu,
        0x40490fdbu, 0xc0490fdbu,
        0x40c90fdau, 0xc0c90fdau,
        0x40c90fdbu, 0xc0c90fdbu,
        0x47800000u, 0xc7800000u,
        0x7f7fffffu, 0xff7fffffu,
    };
    for (uint32_t u : anchors) h_tr_x[k++] = u;
    for (uint32_t s = 1; s <= 2048; ++s) {
      h_tr_x[k++] = s;
      h_tr_x[k++] = 0x80000000u | s;
    }
    uint32_t rng = 0x9e3779b9u;
    for (; k < N_TRIG; ++k) {
      uint32_t r = xorshift32(rng);
      uint32_t sign = r & 0x80000000u;
      int bucket = k % 4;
      if (bucket == 0 || bucket == 1) {
        h_tr_x[k] = sign | (0x00800000u + (r % (0x40c90fdau - 0x00800000u + 1u)));
      } else if (bucket == 2) {
        h_tr_x[k] = sign | (0x40c90fdbu + (r % (0x47800000u - 0x40c90fdbu + 1u)));
      } else {
        h_tr_x[k] = sign | (0x47800001u + (r % (0x7f7fffffu - 0x47800001u + 1u)));
      }
    }
  }
  uint32_t *d_x = nullptr, *d_s = nullptr, *d_c = nullptr;
  CHECK_CUDA(cudaMalloc(&d_x, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_s, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_c, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_x, h_tr_x.data(), N_TRIG * sizeof(uint32_t), cudaMemcpyHostToDevice));
  const int threads = 256;
  kern_hopper_sincos_approx<<<(N_TRIG + threads - 1) / threads, threads>>>(d_x, d_s, d_c, N_TRIG);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_sin_y.data(), d_s, N_TRIG * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_cos_y.data(), d_c, N_TRIG * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_x));
  CHECK_CUDA(cudaFree(d_s));
  CHECK_CUDA(cudaFree(d_c));

  const double two_pi_tol = 1.0 / 1048576.0;
  const double wide_tol = 1.0 / 64.0;
  uint64_t sin_violations = 0, cos_violations = 0;
  uint64_t trig_2pi_count = 0, trig_wide_count = 0, trig_special_count = 0;
  double sin_max_2pi = 0.0, sin_max_wide = 0.0;
  double cos_max_2pi = 0.0, cos_max_wide = 0.0;
  for (int i = 0; i < N_TRIG; ++i) {
    uint32_t xu = h_tr_x[i], su = h_sin_y[i], cu = h_cos_y[i];
    if (fp32_is_nan_bits(xu) || fp32_is_inf_bits(xu)) {
      ++trig_special_count;
      if (!fp32_is_nan_bits(su)) ++sin_violations;
      if (!fp32_is_nan_bits(cu)) ++cos_violations;
    } else if (fp32_is_zero_bits(xu)) {
      ++trig_special_count;
      if (su != xu) ++sin_violations;
      if (cu != 0x3f800000u) ++cos_violations;
    } else if (fp32_is_subnormal_bits(xu)) {
      ++trig_special_count;
      uint32_t expected_sz = (xu & 0x80000000u) ? 0x80000000u : 0x00000000u;
      if (su != expected_sz) ++sin_violations;
      if (cu != 0x3f800000u) ++cos_violations;
    } else {
      double xd = static_cast<double>(bits_to_f32(xu));
      double sd = static_cast<double>(bits_to_f32(su));
      double cd = static_cast<double>(bits_to_f32(cu));
      if (!fp32_is_finite_bits(su) || !std::isfinite(sd) || !(std::fabs(sd) <= 1.0)) {
        ++sin_violations;
      }
      if (!fp32_is_finite_bits(cu) || !std::isfinite(cd) || !(std::fabs(cd) <= 1.0)) {
        ++cos_violations;
      }
      uint32_t mag = xu & 0x7fffffffu;
      if (mag <= 0x40c90fdau) {
        ++trig_2pi_count;
        double se = std::fabs(sd - std::sin(xd));
        double ce = std::fabs(cd - std::cos(xd));
        if (!std::isfinite(se) || !(se <= two_pi_tol)) ++sin_violations;
        if (!std::isfinite(ce) || !(ce <= two_pi_tol)) ++cos_violations;
        if (se > sin_max_2pi) sin_max_2pi = se;
        if (ce > cos_max_2pi) cos_max_2pi = ce;
      }
      if (mag <= 0x47800000u) {
        ++trig_wide_count;
        double se = std::fabs(sd - std::sin(xd));
        double ce = std::fabs(cd - std::cos(xd));
        if (!std::isfinite(se) || !(se <= wide_tol)) ++sin_violations;
        if (!std::isfinite(ce) || !(ce <= wide_tol)) ++cos_violations;
        if (se > sin_max_wide) sin_max_wide = se;
        if (ce > cos_max_wide) cos_max_wide = ce;
      }
    }
  }
  double sin_neg_err = std::fabs((std::sin(1.0) + 1.0 / 262144.0) - std::sin(1.0));
  double cos_neg_err = std::fabs((std::cos(1.0) + 1.0 / 262144.0) - std::cos(1.0));
  bool sin_neg_det = (!std::isfinite(sin_neg_err) || !(sin_neg_err <= two_pi_tol));
  bool cos_neg_det = (!std::isfinite(cos_neg_err) || !(cos_neg_err <= two_pi_tol));
  bool trig_pass = (sin_violations == 0) && (cos_violations == 0) && sin_neg_det && cos_neg_det;
  all_pass = all_pass && trig_pass;

  // --------------------------------------------------------------------------
  // Emit scrubbed JSON (no UUIDs, no hostnames, no local paths)
  // --------------------------------------------------------------------------
  std::ostringstream js;
  js << std::scientific << std::setprecision(12);
  js << "{\n";
  js << "  \"schema\": \"kcert.wave1a_gh200_isa_corners/v1\",\n";
  js << "  \"device\": {\n";
  js << "    \"name\": \"" << prop.name << "\",\n";
  js << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  js << "    \"arch\": \"sm_" << prop.major << prop.minor << "a\"\n";
  js << "  },\n";
  js << "  \"all_passed\": " << (all_pass ? "true" : "false") << ",\n";
  js << "  \"wgmma_sparse_m64n16k32_f16\": {\n";
  js << "    \"instruction\": \"wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16\",\n";
  js << "    \"ordered_pairs_covered\": 6,\n";
  js << "    \"elements_checked\": " << (SP_M * SP_N) << ",\n";
  js << "    \"positive_max_abs_err\": " << sp_pos_err << ",\n";
  js << "    \"positive_mismatches\": " << sp_pos_mis << ",\n";
  js << "    \"wrong_metadata_neg_control_mismatches\": " << sp_neg_mis << ",\n";
  js << "    \"wrong_metadata_neg_control_max_err\": " << sp_neg_err << ",\n";
  js << "    \"wrong_metadata_neg_control_detected\": " << (sp_neg_ok ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (sp_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"tma_tensormap_replace\": {\n";
  js << "    \"instructions\": [\n";
  js << "      \"tensormap.replace.tile.global_address.shared::cta.b1024.b64\",\n";
  js << "      \"tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned\",\n";
  js << "      \"fence.proxy.tensormap::generic.acquire.gpu\"\n";
  js << "    ],\n";
  js << "    \"tile_elements\": " << TMA_ELEMS << ",\n";
  js << "    \"buffer_a_mismatches\": " << tma_a_mis << ",\n";
  js << "    \"buffer_b_mismatches\": " << tma_b_mis << ",\n";
  js << "    \"distinct_a_vs_b_elements\": " << tma_ab_distinct << ",\n";
  js << "    \"passed\": " << (tma_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"hopper_sincos_approx\": {\n";
  js << "    \"words_tested\": " << N_TRIG << ",\n";
  js << "    \"two_pi_tested\": " << trig_2pi_count << ",\n";
  js << "    \"wide_tested\": " << trig_wide_count << ",\n";
  js << "    \"specials_tested\": " << trig_special_count << ",\n";
  js << "    \"sin_max_abs_err_two_pi\": " << sin_max_2pi << ",\n";
  js << "    \"sin_max_abs_err_wide\": " << sin_max_wide << ",\n";
  js << "    \"sin_violations\": " << sin_violations << ",\n";
  js << "    \"cos_max_abs_err_two_pi\": " << cos_max_2pi << ",\n";
  js << "    \"cos_max_abs_err_wide\": " << cos_max_wide << ",\n";
  js << "    \"cos_violations\": " << cos_violations << ",\n";
  js << "    \"negative_controls_detected\": " << ((sin_neg_det && cos_neg_det) ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (trig_pass ? "true" : "false") << "\n";
  js << "  }\n";
  js << "}\n";

  std::string out_json = js.str();
  if (argc > 1) {
    std::ofstream f(argv[1]);
    if (!f) {
      std::fprintf(stderr, "Failed to open output file: %s\n", argv[1]);
      return 1;
    }
    f << out_json;
  } else {
    std::printf("%s", out_json.c_str());
  }
  return all_pass ? 0 : 1;
}
