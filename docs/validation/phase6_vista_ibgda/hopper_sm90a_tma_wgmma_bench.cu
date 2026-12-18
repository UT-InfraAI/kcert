// Phase 6: Hopper GH200 (sm_90a) TMA 2D Async + WGMMA BF16/TF32 + ClauseTmaAsyncSys Benchmark
//
// End-to-end GH200 sm_90a microbenchmark combining:
//   1. 2D TMA Tensor Load (cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes,
//      CU_TENSOR_MAP_SWIZZLE_128B -> SASS: UTMALDG) in a 3-stage asynchronous pipeline.
//   2. Hopper Warpgroup Matrix Multiply-Accumulate:
//      - BF16: wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16 (-> SASS: HGMMA)
//      - TF32: wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32  (-> SASS: HGMMA)
//   3. 2D TMA Tensor Store Epilogue + ClauseTmaAsyncSys Visibility Sequence:
//      - fence.proxy.async.shared::cta (-> FENCE.VIEW.ASYNC.S)
//      - cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group (-> SASS: UTMASTG)
//      - cp.async.bulk.commit_group + cp.async.bulk.wait_group 0
//      - fence.proxy.async.global (-> FENCE.VIEW.ASYNC.G)
//      - st.release.sys.global.u32 (-> MEMBAR.ALL.SYS + STG.E.STRONG.SYS)
//   4. Numerical verification and TFLOPS comparison against cuBLAS BF16 & TF32 GEMM
//      on 4096 x 4096 x 4096 matrices.
//
// Build (CUDA 12.5/12.6, sm_90a):
//   nvcc -O3 -arch=sm_90a -std=c++17 hopper_sm90a_tma_wgmma_bench.cu \
//     -o hopper_sm90a_tma_wgmma_bench -lcuda -lcublas

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cublas_v2.h>
#include <cuda.h>
#include <cuda_bf16.h>
#include <cuda_runtime.h>
#include <vector>

#define CUDA_CHECK(stmt)                                                       \
  do {                                                                         \
    cudaError_t err__ = (stmt);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,         \
              cudaGetErrorString(err__));                                      \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

#define CU_CHECK(stmt)                                                         \
  do {                                                                         \
    CUresult err__ = (stmt);                                                   \
    if (err__ != CUDA_SUCCESS) {                                               \
      const char *msg__ = nullptr;                                             \
      cuGetErrorString(err__, &msg__);                                         \
      fprintf(stderr, "CU error at %s:%d: %s (%d)\n", __FILE__, __LINE__,      \
              msg__ ? msg__ : "unknown", (int)err__);                          \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

#define CUBLAS_CHECK(stmt)                                                     \
  do {                                                                         \
    cublasStatus_t st__ = (stmt);                                              \
    if (st__ != CUBLAS_STATUS_SUCCESS) {                                       \
      fprintf(stderr, "cuBLAS error at %s:%d: %d\n", __FILE__, __LINE__,       \
              (int)st__);                                                      \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

static constexpr int NUM_STAGES = 3;

__device__ static inline uint64_t wgmma_desc_sw128(const void *ptr) {
  uint32_t s = static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
  return static_cast<uint64_t>((s & 0x3ffffu) >> 4) | (1ULL << 16) |
         (64ULL << 32) | (1ULL << 62);
}

__device__ static inline void mbarrier_init(uint64_t *bar, uint32_t count) {
  uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(bar));
  asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;\n"
               :
               : "r"(addr), "r"(count)
               : "memory");
}

__device__ static inline void mbarrier_arrive_expect_tx(uint64_t *bar,
                                                        uint32_t tx_bytes) {
  uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(bar));
  asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;\n"
               :
               : "r"(addr), "r"(tx_bytes)
               : "memory");
}

__device__ static inline void mbarrier_wait_parity(uint64_t *bar,
                                                   uint32_t parity) {
  uint32_t addr = static_cast<uint32_t>(__cvta_generic_to_shared(bar));
  asm volatile("{\n"
               "  .reg .pred p;\n"
               "  LAB_WAIT_%=:\n"
               "  mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n"
               "  @!p bra LAB_WAIT_%=;\n"
               "}\n"
               :
               : "r"(addr), "r"(parity)
               : "memory");
}

__device__ static inline void tma_load_2d(void *smem_dst,
                                          const CUtensorMap *tmap,
                                          uint64_t *bar, int32_t c0,
                                          int32_t c1) {
  uint32_t saddr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_dst));
  uint32_t baddr = static_cast<uint32_t>(__cvta_generic_to_shared(bar));
  asm volatile(
      "cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes "
      "[%0], [%1, {%2, %3}], [%4];\n"
      :
      : "r"(saddr), "l"(tmap), "r"(c0), "r"(c1), "r"(baddr)
      : "memory");
}

__device__ static inline void tma_store_2d(const CUtensorMap *tmap,
                                           const void *smem_src, int32_t c0,
                                           int32_t c1) {
  uint32_t saddr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_src));
  asm volatile(
      "cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group "
      "[%0, {%1, %2}], [%3];\n"
      :
      : "l"(tmap), "r"(c0), "r"(c1), "r"(saddr)
      : "memory");
}

__device__ static inline void st_rel_sys_u32(uint32_t *ptr, uint32_t val) {
  asm volatile("st.release.sys.global.u32 [%0], %1;\n"
               :
               : "l"(ptr), "r"(val)
               : "memory");
}

#define WGMMA_REGS_32                                                          \
  "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"                    \
  "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}"

#define WGMMA_BIND_32(d)                                                       \
  "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]), "+f"(d[4]), "+f"(d[5]),      \
      "+f"(d[6]), "+f"(d[7]), "+f"(d[8]), "+f"(d[9]), "+f"(d[10]),             \
      "+f"(d[11]), "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15]),         \
      "+f"(d[16]), "+f"(d[17]), "+f"(d[18]), "+f"(d[19]), "+f"(d[20]),         \
      "+f"(d[21]), "+f"(d[22]), "+f"(d[23]), "+f"(d[24]), "+f"(d[25]),         \
      "+f"(d[26]), "+f"(d[27]), "+f"(d[28]), "+f"(d[29]), "+f"(d[30]),         \
      "+f"(d[31])

__device__ static inline void wgmma_m64n64k16_bf16(float d[32], uint64_t da,
                                                   uint64_t db) {
  asm volatile(
      "{.reg .pred p; setp.ne.u32 p, 1, 0; "
      "wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16 " WGMMA_REGS_32
      ", %32, %33, p, 1, 1, 0, 0;}\n"
      : WGMMA_BIND_32(d)
      : "l"(da), "l"(db)
      : "memory");
}

__device__ static inline void wgmma_m64n64k8_tf32(float d[32], uint64_t da,
                                                  uint64_t db) {
  asm volatile(
      "{.reg .pred p; setp.ne.u32 p, 1, 0; "
      "wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32 " WGMMA_REGS_32
      ", %32, %33, p, 1, 1;}\n"
      : WGMMA_BIND_32(d)
      : "l"(da), "l"(db)
      : "memory");
}

// ============================================================================
// BF16 TMA + WGMMA GEMM Kernel: C[M,N] = A[M,K] * B_nk[N,K]^T
//   - CTA computes 128 x 128 output tile using 2 warpgroups (256 threads).
//   - 3-stage asynchronous 2D TMA pipeline (64x64 BF16 = 8 KB boxes, 128B swizzle).
//   - Epilogue writes 4 x (64x64) FP32 tiles via 2D TMA store + ClauseTmaAsyncSys.
// ============================================================================
struct alignas(1024) SmemBf16 {
  uint8_t A[NUM_STAGES][2][64 * 128]; // [stage][wg_m][64 rows * 128B] = 48 KB
  uint8_t B[NUM_STAGES][2][64 * 128]; // [stage][n_tile][64 rows * 128B] = 48 KB
  float C[2][64 * 64];                // 2 x 16 KB = 32 KB staging for 2D TMA store
  uint64_t bar[NUM_STAGES];
};

__global__ __launch_bounds__(256, 1) void kernel_tma_wgmma_bf16(
    const __grid_constant__ CUtensorMap tmap_a,
    const __grid_constant__ CUtensorMap tmap_b,
    const __grid_constant__ CUtensorMap tmap_c,
    uint32_t *__restrict__ tile_done, int K) {
  extern __shared__ uint8_t raw_smem[];
  SmemBf16 *sm = reinterpret_cast<SmemBf16 *>(raw_smem);

  const int tid = threadIdx.x;
  const int wg = tid >> 7;        // 0 or 1
  const int wg_tid = tid & 127;
  const int m_cta = static_cast<int>(blockIdx.y) * 128;
  const int n_cta = static_cast<int>(blockIdx.x) * 128;
  const int k_tiles = K / 64;

  if (tid == 0) {
    for (int s = 0; s < NUM_STAGES; ++s) {
      mbarrier_init(&sm->bar[s], 1u);
    }
    asm volatile("fence.mbarrier_init.release.cluster;\n" ::: "memory");
  }
  __syncthreads();

  auto issue_stage = [&](int kt) {
    const int s = kt % NUM_STAGES;
    const int k_base = kt * 64;
    constexpr uint32_t STAGE_BYTES = 4u * 64u * 128u; // 32768 B
    mbarrier_arrive_expect_tx(&sm->bar[s], STAGE_BYTES);
    tma_load_2d(sm->A[s][0], &tmap_a, &sm->bar[s], k_base, m_cta);
    tma_load_2d(sm->A[s][1], &tmap_a, &sm->bar[s], k_base, m_cta + 64);
    tma_load_2d(sm->B[s][0], &tmap_b, &sm->bar[s], k_base, n_cta);
    tma_load_2d(sm->B[s][1], &tmap_b, &sm->bar[s], k_base, n_cta + 64);
  };

  if (tid == 0) {
    if (k_tiles > 0) issue_stage(0);
    if (k_tiles > 1) issue_stage(1);
  }

  float d0[32];
  float d1[32];
#pragma unroll
  for (int i = 0; i < 32; ++i) {
    d0[i] = 0.0f;
    d1[i] = 0.0f;
  }

  for (int kt = 0; kt < k_tiles; ++kt) {
    if (tid == 0 && (kt + 2) < k_tiles) {
      issue_stage(kt + 2);
    }
    const int s = kt % NUM_STAGES;
    const uint32_t phase = static_cast<uint32_t>((kt / NUM_STAGES) & 1);
    mbarrier_wait_parity(&sm->bar[s], phase);

    const uint8_t *a_base = sm->A[s][wg];
    const uint8_t *b0_base = sm->B[s][0];
    const uint8_t *b1_base = sm->B[s][1];

    asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
#pragma unroll
    for (int ks = 0; ks < 4; ++ks) {
      const uint32_t k_off = static_cast<uint32_t>(ks * 32); // 16 bf16 = 32B
      uint64_t da = wgmma_desc_sw128(a_base + k_off);
      uint64_t db0 = wgmma_desc_sw128(b0_base + k_off);
      uint64_t db1 = wgmma_desc_sw128(b1_base + k_off);
      wgmma_m64n64k16_bf16(d0, da, db0);
      wgmma_m64n64k16_bf16(d1, da, db1);
    }
    asm volatile("wgmma.commit_group.sync.aligned;\n"
                 "wgmma.wait_group.sync.aligned 0;\n" ::
                     : "memory");
    __syncthreads();
  }

  // Epilogue: store 2 x (64x64) per warpgroup via 2D TMA store (UTMASTG) + ClauseTmaAsyncSys
  const int lane = wg_tid & 31;
  const int row0 = (wg_tid >> 5) * 16 + (lane >> 2);
  const int col0 = (lane & 3) * 2;

  // First half: col block 0 (n_cta + 0)
  float *c_smem = sm->C[wg];
#pragma unroll
  for (int g = 0; g < 8; ++g) {
    int lo = row0 * 64 + g * 8 + col0;
    int hi = (row0 + 8) * 64 + g * 8 + col0;
    c_smem[lo] = d0[4 * g + 0];
    c_smem[lo + 1] = d0[4 * g + 1];
    c_smem[hi] = d0[4 * g + 2];
    c_smem[hi + 1] = d0[4 * g + 3];
  }
  __syncthreads();
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  if (tid == 0) {
    tma_store_2d(&tmap_c, sm->C[0], n_cta, m_cta);
    tma_store_2d(&tmap_c, sm->C[1], n_cta, m_cta + 64);
    asm volatile("cp.async.bulk.commit_group;\n"
                 "cp.async.bulk.wait_group 0;\n" ::
                     : "memory");
  }
  __syncthreads();

  // Second half: col block 1 (n_cta + 64)
#pragma unroll
  for (int g = 0; g < 8; ++g) {
    int lo = row0 * 64 + g * 8 + col0;
    int hi = (row0 + 8) * 64 + g * 8 + col0;
    c_smem[lo] = d1[4 * g + 0];
    c_smem[lo + 1] = d1[4 * g + 1];
    c_smem[hi] = d1[4 * g + 2];
    c_smem[hi + 1] = d1[4 * g + 3];
  }
  __syncthreads();
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  if (tid == 0) {
    tma_store_2d(&tmap_c, sm->C[0], n_cta + 64, m_cta);
    tma_store_2d(&tmap_c, sm->C[1], n_cta + 64, m_cta + 64);
    asm volatile("cp.async.bulk.commit_group;\n"
                 "cp.async.bulk.wait_group 0;\n"
                 "fence.proxy.async.global;\n" ::
                     : "memory");
  }
  __syncthreads();
  if (tid == 0) {
    const uint32_t tile_id = blockIdx.y * gridDim.x + blockIdx.x;
    st_rel_sys_u32(tile_done + tile_id, 1u);
  }
}

// ============================================================================
// TF32 TMA + WGMMA GEMM Kernel: C[M,N] = A[M,K] * B_nk[N,K]^T
//   - CTA computes 128 x 128 output tile using 2 warpgroups (256 threads).
//   - 3-stage asynchronous 2D TMA pipeline (64x32 FP32 = 8 KB boxes, 128B swizzle).
//   - 4 K-steps of wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32 per stage.
// ============================================================================
__global__ __launch_bounds__(256, 1) void kernel_tma_wgmma_tf32(
    const __grid_constant__ CUtensorMap tmap_a,
    const __grid_constant__ CUtensorMap tmap_b,
    const __grid_constant__ CUtensorMap tmap_c,
    uint32_t *__restrict__ tile_done, int K) {
  extern __shared__ uint8_t raw_smem[];
  SmemBf16 *sm = reinterpret_cast<SmemBf16 *>(raw_smem);

  const int tid = threadIdx.x;
  const int wg = tid >> 7;
  const int wg_tid = tid & 127;
  const int m_cta = static_cast<int>(blockIdx.y) * 128;
  const int n_cta = static_cast<int>(blockIdx.x) * 128;
  const int k_tiles = K / 32; // 32 FP32 elements = 128B inner box dim

  if (tid == 0) {
    for (int s = 0; s < NUM_STAGES; ++s) {
      mbarrier_init(&sm->bar[s], 1u);
    }
    asm volatile("fence.mbarrier_init.release.cluster;\n" ::: "memory");
  }
  __syncthreads();

  auto issue_stage = [&](int kt) {
    const int s = kt % NUM_STAGES;
    const int k_base = kt * 32;
    constexpr uint32_t STAGE_BYTES = 4u * 64u * 128u;
    mbarrier_arrive_expect_tx(&sm->bar[s], STAGE_BYTES);
    tma_load_2d(sm->A[s][0], &tmap_a, &sm->bar[s], k_base, m_cta);
    tma_load_2d(sm->A[s][1], &tmap_a, &sm->bar[s], k_base, m_cta + 64);
    tma_load_2d(sm->B[s][0], &tmap_b, &sm->bar[s], k_base, n_cta);
    tma_load_2d(sm->B[s][1], &tmap_b, &sm->bar[s], k_base, n_cta + 64);
  };

  if (tid == 0) {
    if (k_tiles > 0) issue_stage(0);
    if (k_tiles > 1) issue_stage(1);
  }

  float d0[32];
  float d1[32];
#pragma unroll
  for (int i = 0; i < 32; ++i) {
    d0[i] = 0.0f;
    d1[i] = 0.0f;
  }

  for (int kt = 0; kt < k_tiles; ++kt) {
    if (tid == 0 && (kt + 2) < k_tiles) {
      issue_stage(kt + 2);
    }
    const int s = kt % NUM_STAGES;
    const uint32_t phase = static_cast<uint32_t>((kt / NUM_STAGES) & 1);
    mbarrier_wait_parity(&sm->bar[s], phase);

    const uint8_t *a_base = sm->A[s][wg];
    const uint8_t *b0_base = sm->B[s][0];
    const uint8_t *b1_base = sm->B[s][1];

    asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
#pragma unroll
    for (int ks = 0; ks < 4; ++ks) {
      const uint32_t k_off = static_cast<uint32_t>(ks * 32); // 8 tf32 = 32B
      uint64_t da = wgmma_desc_sw128(a_base + k_off);
      uint64_t db0 = wgmma_desc_sw128(b0_base + k_off);
      uint64_t db1 = wgmma_desc_sw128(b1_base + k_off);
      wgmma_m64n64k8_tf32(d0, da, db0);
      wgmma_m64n64k8_tf32(d1, da, db1);
    }
    asm volatile("wgmma.commit_group.sync.aligned;\n"
                 "wgmma.wait_group.sync.aligned 0;\n" ::
                     : "memory");
    __syncthreads();
  }

  const int lane = wg_tid & 31;
  const int row0 = (wg_tid >> 5) * 16 + (lane >> 2);
  const int col0 = (lane & 3) * 2;

  float *c_smem = sm->C[wg];
#pragma unroll
  for (int g = 0; g < 8; ++g) {
    int lo = row0 * 64 + g * 8 + col0;
    int hi = (row0 + 8) * 64 + g * 8 + col0;
    c_smem[lo] = d0[4 * g + 0];
    c_smem[lo + 1] = d0[4 * g + 1];
    c_smem[hi] = d0[4 * g + 2];
    c_smem[hi + 1] = d0[4 * g + 3];
  }
  __syncthreads();
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  if (tid == 0) {
    tma_store_2d(&tmap_c, sm->C[0], n_cta, m_cta);
    tma_store_2d(&tmap_c, sm->C[1], n_cta, m_cta + 64);
    asm volatile("cp.async.bulk.commit_group;\n"
                 "cp.async.bulk.wait_group 0;\n" ::
                     : "memory");
  }
  __syncthreads();

#pragma unroll
  for (int g = 0; g < 8; ++g) {
    int lo = row0 * 64 + g * 8 + col0;
    int hi = (row0 + 8) * 64 + g * 8 + col0;
    c_smem[lo] = d1[4 * g + 0];
    c_smem[lo + 1] = d1[4 * g + 1];
    c_smem[hi] = d1[4 * g + 2];
    c_smem[hi + 1] = d1[4 * g + 3];
  }
  __syncthreads();
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  if (tid == 0) {
    tma_store_2d(&tmap_c, sm->C[0], n_cta + 64, m_cta);
    tma_store_2d(&tmap_c, sm->C[1], n_cta + 64, m_cta + 64);
    asm volatile("cp.async.bulk.commit_group;\n"
                 "cp.async.bulk.wait_group 0;\n"
                 "fence.proxy.async.global;\n" ::
                     : "memory");
  }
  __syncthreads();
  if (tid == 0) {
    const uint32_t tile_id = blockIdx.y * gridDim.x + blockIdx.x;
    st_rel_sys_u32(tile_done + tile_id, 1u);
  }
}

static CUtensorMap make_tmap_2d(void *base_ptr, CUtensorMapDataType dtype,
                                uint64_t dim0, uint64_t dim1,
                                uint64_t elem_bytes, uint32_t box0,
                                uint32_t box1, CUtensorMapSwizzle swizzle) {
  CUtensorMap tmap{};
  cuuint64_t globalDim[2] = {dim0, dim1};
  cuuint64_t globalStrides[1] = {dim0 * elem_bytes};
  cuuint32_t boxDim[2] = {box0, box1};
  cuuint32_t elemStrides[2] = {1u, 1u};
  CU_CHECK(cuTensorMapEncodeTiled(
      &tmap, dtype, 2, base_ptr, globalDim, globalStrides, boxDim, elemStrides,
      CU_TENSOR_MAP_INTERLEAVE_NONE, swizzle, CU_TENSOR_MAP_L2_PROMOTION_L2_128B,
      CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
  return tmap;
}

int main() {
  CUDA_CHECK(cudaSetDevice(0));
  CU_CHECK(cuInit(0));

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  constexpr int M = 4096;
  constexpr int N = 4096;
  constexpr int K = 4096;
  const size_t num_tiles = (M / 128) * (N / 128);
  const double flops = 2.0 * static_cast<double>(M) * N * K;

  // Host inputs (small exact integer-multiple values so BF16/TF32 rounding is well-conditioned)
  std::vector<__nv_bfloat16> h_a_bf16(static_cast<size_t>(M) * K);
  std::vector<__nv_bfloat16> h_b_bf16(static_cast<size_t>(N) * K);
  std::vector<float> h_a_f32(static_cast<size_t>(M) * K);
  std::vector<float> h_b_f32(static_cast<size_t>(N) * K);

  for (size_t i = 0; i < static_cast<size_t>(M) * K; ++i) {
    float v = static_cast<float>(static_cast<int>((i * 17 + 3) % 9) - 4) * 0.0625f;
    h_a_f32[i] = v;
    h_a_bf16[i] = __float2bfloat16(v);
  }
  for (size_t i = 0; i < static_cast<size_t>(N) * K; ++i) {
    float v = static_cast<float>(static_cast<int>((i * 13 + 7) % 9) - 4) * 0.0625f;
    h_b_f32[i] = v;
    h_b_bf16[i] = __float2bfloat16(v);
  }

  __nv_bfloat16 *d_a_bf16 = nullptr, *d_b_bf16 = nullptr;
  float *d_a_f32 = nullptr, *d_b_f32 = nullptr;
  float *d_c_wgmma = nullptr, *d_c_cublas = nullptr;
  uint32_t *d_tile_done = nullptr;

  CUDA_CHECK(cudaMalloc(&d_a_bf16, h_a_bf16.size() * sizeof(__nv_bfloat16)));
  CUDA_CHECK(cudaMalloc(&d_b_bf16, h_b_bf16.size() * sizeof(__nv_bfloat16)));
  CUDA_CHECK(cudaMalloc(&d_a_f32, h_a_f32.size() * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_b_f32, h_b_f32.size() * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_c_wgmma, static_cast<size_t>(M) * N * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_c_cublas, static_cast<size_t>(M) * N * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_tile_done, num_tiles * sizeof(uint32_t)));

  CUDA_CHECK(cudaMemcpy(d_a_bf16, h_a_bf16.data(),
                        h_a_bf16.size() * sizeof(__nv_bfloat16),
                        cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_b_bf16, h_b_bf16.data(),
                        h_b_bf16.size() * sizeof(__nv_bfloat16),
                        cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_a_f32, h_a_f32.data(), h_a_f32.size() * sizeof(float),
                        cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(d_b_f32, h_b_f32.data(), h_b_f32.size() * sizeof(float),
                        cudaMemcpyHostToDevice));

  const size_t smem_bytes = sizeof(SmemBf16);
  CUDA_CHECK(cudaFuncSetAttribute(kernel_tma_wgmma_bf16,
                                  cudaFuncAttributeMaxDynamicSharedMemorySize,
                                  static_cast<int>(smem_bytes)));
  CUDA_CHECK(cudaFuncSetAttribute(kernel_tma_wgmma_tf32,
                                  cudaFuncAttributeMaxDynamicSharedMemorySize,
                                  static_cast<int>(smem_bytes)));

  CUtensorMap tmap_a_bf16 = make_tmap_2d(
      d_a_bf16, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, K, M, 2, 64, 64,
      CU_TENSOR_MAP_SWIZZLE_128B);
  CUtensorMap tmap_b_bf16 = make_tmap_2d(
      d_b_bf16, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, K, N, 2, 64, 64,
      CU_TENSOR_MAP_SWIZZLE_128B);
  CUtensorMap tmap_a_tf32 = make_tmap_2d(
      d_a_f32, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, K, M, 4, 32, 64,
      CU_TENSOR_MAP_SWIZZLE_128B);
  CUtensorMap tmap_b_tf32 = make_tmap_2d(
      d_b_f32, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, K, N, 4, 32, 64,
      CU_TENSOR_MAP_SWIZZLE_128B);
  CUtensorMap tmap_c = make_tmap_2d(d_c_wgmma, CU_TENSOR_MAP_DATA_TYPE_FLOAT32,
                                    N, M, 4, 64, 64, CU_TENSOR_MAP_SWIZZLE_NONE);

  cublasHandle_t handle;
  CUBLAS_CHECK(cublasCreate(&handle));

  cudaEvent_t ev0, ev1;
  CUDA_CHECK(cudaEventCreate(&ev0));
  CUDA_CHECK(cudaEventCreate(&ev1));

  const dim3 grid(N / 128, M / 128);
  const dim3 block(256);
  const float alpha = 1.0f, beta = 0.0f;
  constexpr int WARMUP = 10;
  constexpr int ITERS = 40;

  std::vector<float> h_c_wgmma(static_cast<size_t>(M) * N);
  std::vector<float> h_c_cublas(static_cast<size_t>(M) * N);
  std::vector<uint32_t> h_done(num_tiles);

  // ---------------- BF16 WGMMA + TMA ----------------
  CUDA_CHECK(cudaMemset(d_tile_done, 0, num_tiles * sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(d_c_wgmma, 0, static_cast<size_t>(M) * N * sizeof(float)));
  for (int i = 0; i < WARMUP; ++i) {
    kernel_tma_wgmma_bf16<<<grid, block, smem_bytes>>>(
        tmap_a_bf16, tmap_b_bf16, tmap_c, d_tile_done, K);
  }
  CUDA_CHECK(cudaDeviceSynchronize());

  CUDA_CHECK(cudaEventRecord(ev0));
  for (int i = 0; i < ITERS; ++i) {
    kernel_tma_wgmma_bf16<<<grid, block, smem_bytes>>>(
        tmap_a_bf16, tmap_b_bf16, tmap_c, d_tile_done, K);
  }
  CUDA_CHECK(cudaEventRecord(ev1));
  CUDA_CHECK(cudaEventSynchronize(ev1));
  float bf16_wgmma_ms = 0.0f;
  CUDA_CHECK(cudaEventElapsedTime(&bf16_wgmma_ms, ev0, ev1));
  bf16_wgmma_ms /= ITERS;
  double bf16_wgmma_tflops = (flops / (bf16_wgmma_ms * 1e-3)) / 1e12;

  CUDA_CHECK(cudaMemcpy(h_c_wgmma.data(), d_c_wgmma,
                        h_c_wgmma.size() * sizeof(float),
                        cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_done.data(), d_tile_done,
                        num_tiles * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  uint32_t bf16_tiles_done = 0;
  for (auto v : h_done) bf16_tiles_done += (v == 1u ? 1u : 0u);

  // cuBLAS BF16 reference: C_row = A_row * B_nk_row^T
  // In column-major view: C_col[N,M] = B_col[K,N]^T * A_col[K,M]
  for (int i = 0; i < WARMUP; ++i) {
    CUBLAS_CHECK(cublasGemmEx(handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &alpha,
                              d_b_bf16, CUDA_R_16BF, K, d_a_bf16, CUDA_R_16BF,
                              K, &beta, d_c_cublas, CUDA_R_32F, N,
                              CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT_TENSOR_OP));
  }
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaEventRecord(ev0));
  for (int i = 0; i < ITERS; ++i) {
    CUBLAS_CHECK(cublasGemmEx(handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &alpha,
                              d_b_bf16, CUDA_R_16BF, K, d_a_bf16, CUDA_R_16BF,
                              K, &beta, d_c_cublas, CUDA_R_32F, N,
                              CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT_TENSOR_OP));
  }
  CUDA_CHECK(cudaEventRecord(ev1));
  CUDA_CHECK(cudaEventSynchronize(ev1));
  float bf16_cublas_ms = 0.0f;
  CUDA_CHECK(cudaEventElapsedTime(&bf16_cublas_ms, ev0, ev1));
  bf16_cublas_ms /= ITERS;
  double bf16_cublas_tflops = (flops / (bf16_cublas_ms * 1e-3)) / 1e12;

  CUDA_CHECK(cudaMemcpy(h_c_cublas.data(), d_c_cublas,
                        h_c_cublas.size() * sizeof(float),
                        cudaMemcpyDeviceToHost));
  double bf16_max_err = 0.0;
  for (size_t i = 0; i < h_c_wgmma.size(); ++i) {
    double e = std::fabs(static_cast<double>(h_c_wgmma[i]) -
                         static_cast<double>(h_c_cublas[i]));
    if (e > bf16_max_err) bf16_max_err = e;
  }

  // ---------------- TF32 WGMMA + TMA ----------------
  CUDA_CHECK(cudaMemset(d_tile_done, 0, num_tiles * sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(d_c_wgmma, 0, static_cast<size_t>(M) * N * sizeof(float)));
  for (int i = 0; i < WARMUP; ++i) {
    kernel_tma_wgmma_tf32<<<grid, block, smem_bytes>>>(
        tmap_a_tf32, tmap_b_tf32, tmap_c, d_tile_done, K);
  }
  CUDA_CHECK(cudaDeviceSynchronize());

  CUDA_CHECK(cudaEventRecord(ev0));
  for (int i = 0; i < ITERS; ++i) {
    kernel_tma_wgmma_tf32<<<grid, block, smem_bytes>>>(
        tmap_a_tf32, tmap_b_tf32, tmap_c, d_tile_done, K);
  }
  CUDA_CHECK(cudaEventRecord(ev1));
  CUDA_CHECK(cudaEventSynchronize(ev1));
  float tf32_wgmma_ms = 0.0f;
  CUDA_CHECK(cudaEventElapsedTime(&tf32_wgmma_ms, ev0, ev1));
  tf32_wgmma_ms /= ITERS;
  double tf32_wgmma_tflops = (flops / (tf32_wgmma_ms * 1e-3)) / 1e12;

  CUDA_CHECK(cudaMemcpy(h_c_wgmma.data(), d_c_wgmma,
                        h_c_wgmma.size() * sizeof(float),
                        cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_done.data(), d_tile_done,
                        num_tiles * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  uint32_t tf32_tiles_done = 0;
  for (auto v : h_done) tf32_tiles_done += (v == 1u ? 1u : 0u);

  for (int i = 0; i < WARMUP; ++i) {
    CUBLAS_CHECK(cublasGemmEx(
        handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &alpha, d_b_f32, CUDA_R_32F,
        K, d_a_f32, CUDA_R_32F, K, &beta, d_c_cublas, CUDA_R_32F, N,
        CUBLAS_COMPUTE_32F_FAST_TF32, CUBLAS_GEMM_DEFAULT_TENSOR_OP));
  }
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaEventRecord(ev0));
  for (int i = 0; i < ITERS; ++i) {
    CUBLAS_CHECK(cublasGemmEx(
        handle, CUBLAS_OP_T, CUBLAS_OP_N, N, M, K, &alpha, d_b_f32, CUDA_R_32F,
        K, d_a_f32, CUDA_R_32F, K, &beta, d_c_cublas, CUDA_R_32F, N,
        CUBLAS_COMPUTE_32F_FAST_TF32, CUBLAS_GEMM_DEFAULT_TENSOR_OP));
  }
  CUDA_CHECK(cudaEventRecord(ev1));
  CUDA_CHECK(cudaEventSynchronize(ev1));
  float tf32_cublas_ms = 0.0f;
  CUDA_CHECK(cudaEventElapsedTime(&tf32_cublas_ms, ev0, ev1));
  tf32_cublas_ms /= ITERS;
  double tf32_cublas_tflops = (flops / (tf32_cublas_ms * 1e-3)) / 1e12;

  CUDA_CHECK(cudaMemcpy(h_c_cublas.data(), d_c_cublas,
                        h_c_cublas.size() * sizeof(float),
                        cudaMemcpyDeviceToHost));
  double tf32_max_err = 0.0;
  for (size_t i = 0; i < h_c_wgmma.size(); ++i) {
    double e = std::fabs(static_cast<double>(h_c_wgmma[i]) -
                         static_cast<double>(h_c_cublas[i]));
    if (e > tf32_max_err) tf32_max_err = e;
  }

  printf("{\n");
  printf("  \"benchmark\": \"hopper_sm90a_tma_wgmma_bench\",\n");
  printf("  \"gpu_name\": \"%s\",\n", prop.name);
  printf("  \"sm_count\": %d,\n", prop.multiProcessorCount);
  printf("  \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
  printf("  \"shape\": {\"M\": %d, \"N\": %d, \"K\": %d},\n", M, N, K);
  printf("  \"dynamic_smem_bytes\": %zu,\n", smem_bytes);
  printf("  \"bf16\": {\n");
  printf("    \"instruction\": \"wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16\",\n");
  printf("    \"tma_wgmma_ms\": %.4f,\n", bf16_wgmma_ms);
  printf("    \"tma_wgmma_tflops\": %.2f,\n", bf16_wgmma_tflops);
  printf("    \"cublas_ms\": %.4f,\n", bf16_cublas_ms);
  printf("    \"cublas_tflops\": %.2f,\n", bf16_cublas_tflops);
  printf("    \"max_abs_err_vs_cublas\": %.6e,\n", bf16_max_err);
  printf("    \"sys_release_tiles_done\": %u,\n", bf16_tiles_done);
  printf("    \"total_tiles\": %zu\n", num_tiles);
  printf("  },\n");
  printf("  \"tf32\": {\n");
  printf("    \"instruction\": \"wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32\",\n");
  printf("    \"tma_wgmma_ms\": %.4f,\n", tf32_wgmma_ms);
  printf("    \"tma_wgmma_tflops\": %.2f,\n", tf32_wgmma_tflops);
  printf("    \"cublas_ms\": %.4f,\n", tf32_cublas_ms);
  printf("    \"cublas_tflops\": %.2f,\n", tf32_cublas_tflops);
  printf("    \"max_abs_err_vs_cublas\": %.6e,\n", tf32_max_err);
  printf("    \"sys_release_tiles_done\": %u,\n", tf32_tiles_done);
  printf("    \"total_tiles\": %zu\n", num_tiles);
  printf("  }\n");
  printf("}\n");
  fflush(stdout);

  CUDA_CHECK(cudaEventDestroy(ev0));
  CUDA_CHECK(cudaEventDestroy(ev1));
  CUBLAS_CHECK(cublasDestroy(handle));
  CUDA_CHECK(cudaFree(d_a_bf16));
  CUDA_CHECK(cudaFree(d_b_bf16));
  CUDA_CHECK(cudaFree(d_a_f32));
  CUDA_CHECK(cudaFree(d_b_f32));
  CUDA_CHECK(cudaFree(d_c_wgmma));
  CUDA_CHECK(cudaFree(d_c_cublas));
  CUDA_CHECK(cudaFree(d_tile_done));
  return 0;
}
