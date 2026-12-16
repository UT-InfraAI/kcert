// Self-contained GH200 (sm_90a) INT8 WGMMA Litmus Harness
// Tests wgmma.mma_async.sync.aligned.m64n16k32.s32.{s8,u8}.{s8,u8}
// across all 4 sign combinations, multi-tile K-chains (K=32..4096),
// boundary K-depths, and deliberate s32 overflow negative controls
// against an exact int64 CPU reference.
//
// Warpgroup D-accumulator fragment map matches src/spec/target/MmaInt8Numerics.v:
//   tid in [0..127]: warp = tid / 32, lane = tid % 32
//   groupID = lane / 4, tid_in_grp = lane % 4
//   for reg r in [0..7] (N = 16 -> N/2 = 8 s32 regs per thread):
//     block_n = r / 4, sub = r % 4
//     row = 16 * warp + groupID + 8 * (sub / 2)
//     col = 8 * block_n + 2 * tid_in_grp + (sub % 2)

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,            \
              cudaGetErrorString(err__));                                      \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

enum SignKind { SIGN_S8 = 0, SIGN_U8 = 1 };

static inline int64_t decode_byte(SignKind s, uint8_t b) {
  return (s == SIGN_S8) ? static_cast<int64_t>(static_cast<int8_t>(b))
                        : static_cast<int64_t>(b);
}

static inline int32_t wrap_s32_host(int64_t x) {
  uint64_t u = static_cast<uint64_t>(x) & 0xFFFFFFFFULL;
  return static_cast<int32_t>(static_cast<uint32_t>(u));
}

// 128-byte swizzle K-major shared memory layout (1024-byte aligned base,
// LBO = 16B (encoded 1), SBO = 1024B (encoded 64), swizzle = 128B (encoded 1)).
__device__ __forceinline__ unsigned smem_swizzle128_idx(unsigned row, unsigned byte) {
  return row * 128U + (byte ^ ((row & 7U) * 16U));
}

__device__ __forceinline__ uint64_t make_wgmma_desc(const uint8_t* smem_ptr) {
  uint32_t base = static_cast<uint32_t>(__cvta_generic_to_shared(smem_ptr));
  return (static_cast<uint64_t>((base & 0x3FFFFU) >> 4)) |
         (static_cast<uint64_t>(1U) << 16) |
         (static_cast<uint64_t>(64U) << 32) |
         (static_cast<uint64_t>(1U) << 62);
}

template <int SA, int SB>
__device__ __forceinline__ void wgmma_m64n16k32_inst(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    int32_t& d4, int32_t& d5, int32_t& d6, int32_t& d7,
    uint64_t desc_a, uint64_t desc_b);

#define DEFINE_WGMMA_INT8_INST(SA_ENUM, SB_ENUM, SA_STR, SB_STR)               \
  template <>                                                                  \
  __device__ __forceinline__ void wgmma_m64n16k32_inst<SA_ENUM, SB_ENUM>(      \
      int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,                      \
      int32_t& d4, int32_t& d5, int32_t& d6, int32_t& d7,                      \
      uint64_t desc_a, uint64_t desc_b) {                                      \
    asm volatile(                                                              \
        "{\n"                                                                  \
        "  .reg .pred p;\n"                                                    \
        "  setp.ne.u32 p, 1, 0;\n"                                             \
        "  wgmma.mma_async.sync.aligned.m64n16k32.s32." SA_STR "." SB_STR " "  \
        "  {%0, %1, %2, %3, %4, %5, %6, %7}, %8, %9, p;\n"                     \
        "}\n"                                                                  \
        : "+r"(d0), "+r"(d1), "+r"(d2), "+r"(d3),                              \
          "+r"(d4), "+r"(d5), "+r"(d6), "+r"(d7)                               \
        : "l"(desc_a), "l"(desc_b)                                             \
        : "memory");                                                           \
  }

DEFINE_WGMMA_INT8_INST(SIGN_S8, SIGN_S8, "s8", "s8")
DEFINE_WGMMA_INT8_INST(SIGN_S8, SIGN_U8, "s8", "u8")
DEFINE_WGMMA_INT8_INST(SIGN_U8, SIGN_S8, "u8", "s8")
DEFINE_WGMMA_INT8_INST(SIGN_U8, SIGN_U8, "u8", "u8")
#undef DEFINE_WGMMA_INT8_INST

static constexpr unsigned WG_M = 64;
static constexpr unsigned WG_N = 16;
static constexpr unsigned WG_K = 32;
static constexpr unsigned WG_THREADS = 128;

// Computes D[64x16] = C[64x16] + A[64xK] * B[Kx16]
// A stored row-major: A[row * K + k]
// B stored col-major (N-major, K-contiguous): B[col * K + k]
// C, D stored row-major: C[row * 16 + col]
template <int SA, int SB>
__global__ void wgmma_int8_chain_kernel(
    const uint8_t* __restrict__ A,
    const uint8_t* __restrict__ B,
    const int32_t* __restrict__ C,
    int32_t* __restrict__ D,
    int K) {
  const unsigned tid = threadIdx.x;
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  const unsigned groupID = lane >> 2;
  const unsigned tid_in_grp = lane & 3U;

  // Load initial C fragment using proved wgmma_int8_d_lane map
  int32_t d[8];
  #pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned block_n = r >> 2;
    unsigned sub = r & 3U;
    unsigned row = 16U * warp + groupID + 8U * (sub >> 1);
    unsigned col = 8U * block_n + 2U * tid_in_grp + (sub & 1U);
    d[r] = C[row * WG_N + col];
  }

  __shared__ __align__(1024) uint8_t staging[(WG_M + WG_N) * 128U];
  const uint64_t desc_a = make_wgmma_desc(staging);
  const uint64_t desc_b = make_wgmma_desc(staging + WG_M * 128U);

  for (int k0 = 0; k0 < K; k0 += static_cast<int>(WG_K)) {
    for (unsigned idx = tid; idx < WG_M * WG_K; idx += WG_THREADS) {
      unsigned row = idx / WG_K;
      unsigned kk = idx % WG_K;
      staging[smem_swizzle128_idx(row, kk)] = A[row * K + k0 + kk];
    }
    for (unsigned idx = tid; idx < WG_N * WG_K; idx += WG_THREADS) {
      unsigned col = idx / WG_K;
      unsigned kk = idx % WG_K;
      staging[smem_swizzle128_idx(WG_M + col, kk)] = B[col * K + k0 + kk];
    }

    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    __syncthreads();
    asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
    wgmma_m64n16k32_inst<SA, SB>(
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
        desc_a, desc_b);
    asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
    asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
    __syncthreads();
  }

  // Store D fragment using proved wgmma_int8_d_lane map
  #pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned block_n = r >> 2;
    unsigned sub = r & 3U;
    unsigned row = 16U * warp + groupID + 8U * (sub >> 1);
    unsigned col = 8U * block_n + 2U * tid_in_grp + (sub & 1U);
    D[row * WG_N + col] = d[r];
  }
}

// Constant-tile K-chain kernel for testing tight boundary K-depths and overflow controls
template <int SA, int SB>
__global__ void wgmma_int8_const_chain_kernel(
    uint8_t valA,
    uint8_t valB,
    int32_t acc0,
    int32_t* __restrict__ D,
    int k_tiles) {
  const unsigned tid = threadIdx.x;
  const unsigned warp = tid >> 5;
  const unsigned lane = tid & 31U;
  const unsigned groupID = lane >> 2;
  const unsigned tid_in_grp = lane & 3U;

  int32_t d[8];
  #pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    d[r] = acc0;
  }

  __shared__ __align__(1024) uint8_t staging[(WG_M + WG_N) * 128U];
  for (unsigned idx = tid; idx < WG_M * WG_K; idx += WG_THREADS) {
    staging[smem_swizzle128_idx(idx / WG_K, idx % WG_K)] = valA;
  }
  for (unsigned idx = tid; idx < WG_N * WG_K; idx += WG_THREADS) {
    staging[smem_swizzle128_idx(WG_M + idx / WG_K, idx % WG_K)] = valB;
  }

  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();

  const uint64_t desc_a = make_wgmma_desc(staging);
  const uint64_t desc_b = make_wgmma_desc(staging + WG_M * 128U);

  for (int t = 0; t < k_tiles; ++t) {
    asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
    wgmma_m64n16k32_inst<SA, SB>(
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
        desc_a, desc_b);
    asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
    asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
  }

  #pragma unroll
  for (unsigned r = 0; r < 8U; ++r) {
    unsigned block_n = r >> 2;
    unsigned sub = r & 3U;
    unsigned row = 16U * warp + groupID + 8U * (sub >> 1);
    unsigned col = 8U * block_n + 2U * tid_in_grp + (sub & 1U);
    D[row * WG_N + col] = d[r];
  }
}

struct CaseResult {
  std::string name;
  std::string sign_a;
  std::string sign_b;
  int K;
  bool is_negative_control;
  int total_cells;
  int exact_int64_matches;
  int exact_int64_mismatches;
  int wrap_s32_matches;
  int64_t sample_exact_int64;
  int32_t sample_hw_s32;
};

static uint32_t xorshift32(uint32_t& state) {
  state ^= state << 13;
  state ^= state >> 17;
  state ^= state << 5;
  return state;
}

template <int SA, int SB>
CaseResult run_matrix_case(const std::string& name, int K, int pattern_mode, uint32_t seed) {
  std::vector<uint8_t> hA(WG_M * K);
  std::vector<uint8_t> hB(WG_N * K);
  std::vector<int32_t> hC(WG_M * WG_N);
  std::vector<int32_t> hD(WG_M * WG_N, 0);

  uint32_t rng = seed;
  const uint8_t edges[6] = {0x80, 0x7F, 0x00, 0x01, 0xFF, 0xFE};
  for (size_t i = 0; i < hA.size(); ++i) {
    hA[i] = (pattern_mode == 0) ? static_cast<uint8_t>(xorshift32(rng) & 0xFF)
                                : edges[xorshift32(rng) % 6];
  }
  for (size_t i = 0; i < hB.size(); ++i) {
    hB[i] = (pattern_mode == 0) ? static_cast<uint8_t>(xorshift32(rng) & 0xFF)
                                : edges[xorshift32(rng) % 6];
  }
  for (size_t i = 0; i < hC.size(); ++i) {
    hC[i] = static_cast<int32_t>(xorshift32(rng) % 200001) - 100000;
  }

  uint8_t *dA = nullptr, *dB = nullptr;
  int32_t *dC = nullptr, *dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dA, hA.size()));
  CHECK_CUDA(cudaMalloc(&dB, hB.size()));
  CHECK_CUDA(cudaMalloc(&dC, hC.size() * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(int32_t)));

  CHECK_CUDA(cudaMemcpy(dA, hA.data(), hA.size(), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dB, hB.data(), hB.size(), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(int32_t), cudaMemcpyHostToDevice));

  wgmma_int8_chain_kernel<SA, SB><<<1, WG_THREADS>>>(dA, dB, dC, dD, K);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(dA));
  CHECK_CUDA(cudaFree(dB));
  CHECK_CUDA(cudaFree(dC));
  CHECK_CUDA(cudaFree(dD));

  CaseResult res;
  res.name = name;
  res.sign_a = (SA == SIGN_S8) ? "s8" : "u8";
  res.sign_b = (SB == SIGN_S8) ? "s8" : "u8";
  res.K = K;
  res.is_negative_control = false;
  res.total_cells = static_cast<int>(WG_M * WG_N);
  res.exact_int64_matches = 0;
  res.exact_int64_mismatches = 0;
  res.wrap_s32_matches = 0;
  res.sample_exact_int64 = 0;
  res.sample_hw_s32 = 0;

  for (unsigned row = 0; row < WG_M; ++row) {
    for (unsigned col = 0; col < WG_N; ++col) {
      int64_t acc = static_cast<int64_t>(hC[row * WG_N + col]);
      for (int k = 0; k < K; ++k) {
        acc += decode_byte(static_cast<SignKind>(SA), hA[row * K + k]) *
               decode_byte(static_cast<SignKind>(SB), hB[col * K + k]);
      }
      int32_t hw = hD[row * WG_N + col];
      if (row == 0 && col == 0) {
        res.sample_exact_int64 = acc;
        res.sample_hw_s32 = hw;
      }
      if (static_cast<int64_t>(hw) == acc) res.exact_int64_matches++;
      else res.exact_int64_mismatches++;
      if (hw == wrap_s32_host(acc)) res.wrap_s32_matches++;
    }
  }
  return res;
}

template <int SA, int SB>
CaseResult run_const_case(const std::string& name, uint8_t valA, uint8_t valB,
                          int32_t acc0, int k_tiles, bool is_neg) {
  std::vector<int32_t> hD(WG_M * WG_N, 0);
  int32_t* dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(int32_t)));

  wgmma_int8_const_chain_kernel<SA, SB><<<1, WG_THREADS>>>(valA, valB, acc0, dD, k_tiles);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(dD));

  int K = k_tiles * static_cast<int>(WG_K);
  int64_t exact = static_cast<int64_t>(acc0) +
                  static_cast<int64_t>(K) *
                  decode_byte(static_cast<SignKind>(SA), valA) *
                  decode_byte(static_cast<SignKind>(SB), valB);
  int32_t wrapped = wrap_s32_host(exact);

  CaseResult res;
  res.name = name;
  res.sign_a = (SA == SIGN_S8) ? "s8" : "u8";
  res.sign_b = (SB == SIGN_S8) ? "s8" : "u8";
  res.K = K;
  res.is_negative_control = is_neg;
  res.total_cells = static_cast<int>(WG_M * WG_N);
  res.exact_int64_matches = 0;
  res.exact_int64_mismatches = 0;
  res.wrap_s32_matches = 0;
  res.sample_exact_int64 = exact;
  res.sample_hw_s32 = hD[0];

  for (size_t i = 0; i < hD.size(); ++i) {
    if (static_cast<int64_t>(hD[i]) == exact) res.exact_int64_matches++;
    else res.exact_int64_mismatches++;
    if (hD[i] == wrapped) res.wrap_s32_matches++;
  }
  return res;
}

int main(int argc, char** argv) {
  const char* json_path = (argc > 1) ? argv[1] : nullptr;

  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  std::vector<CaseResult> results;

  for (int K : {32, 256, 1024, 4096}) {
    results.push_back(run_matrix_case<SIGN_S8, SIGN_S8>("s8_s8_rand_k" + std::to_string(K), K, 0, 1001 + K));
    results.push_back(run_matrix_case<SIGN_S8, SIGN_U8>("s8_u8_rand_k" + std::to_string(K), K, 0, 2001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_S8>("u8_s8_rand_k" + std::to_string(K), K, 0, 3001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_U8>("u8_u8_rand_k" + std::to_string(K), K, 0, 4001 + K));
  }

  for (int K : {32, 4096}) {
    results.push_back(run_matrix_case<SIGN_S8, SIGN_S8>("s8_s8_edge_k" + std::to_string(K), K, 1, 5001 + K));
    results.push_back(run_matrix_case<SIGN_S8, SIGN_U8>("s8_u8_edge_k" + std::to_string(K), K, 1, 6001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_S8>("u8_s8_edge_k" + std::to_string(K), K, 1, 7001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_U8>("u8_u8_edge_k" + std::to_string(K), K, 1, 8001 + K));
  }

  // Tight boundary safe K-depth chains
  results.push_back(run_const_case<SIGN_S8, SIGN_S8>("boundary_safe_s8_s8_k131040", 0x80, 0x80, 0, 4095, false));
  results.push_back(run_const_case<SIGN_S8, SIGN_U8>("boundary_safe_s8_u8_k65792", 0x80, 0xFF, 0, 2056, false));
  results.push_back(run_const_case<SIGN_U8, SIGN_S8>("boundary_safe_u8_s8_k65792", 0xFF, 0x80, 0, 2056, false));
  results.push_back(run_const_case<SIGN_U8, SIGN_U8>("boundary_safe_u8_u8_k33024", 0xFF, 0xFF, 0, 1032, false));

  // Deliberate s32 overflow negative controls
  results.push_back(run_const_case<SIGN_U8, SIGN_U8>("neg_ctrl_acc0_overflow_u8_u8_k32", 0x01, 0x01, INT32_MAX - 10, 1, true));
  results.push_back(run_const_case<SIGN_U8, SIGN_U8>("neg_ctrl_kdepth_overflow_u8_u8_k33056", 0xFF, 0xFF, 0, 1033, true));
  results.push_back(run_const_case<SIGN_S8, SIGN_S8>("neg_ctrl_kdepth_overflow_s8_s8_k131072", 0x80, 0x80, 0, 4096, true));
  results.push_back(run_const_case<SIGN_S8, SIGN_U8>("neg_ctrl_kdepth_overflow_s8_u8_k65824", 0x80, 0xFF, 0, 2057, true));

  bool all_ok = true;
  int safe_cases = 0, safe_cells = 0, safe_exact_matches = 0;
  int neg_cases = 0, neg_cells = 0, neg_mismatches = 0, neg_wrap_matches = 0;

  for (const auto& r : results) {
    if (!r.is_negative_control) {
      safe_cases++;
      safe_cells += r.total_cells;
      safe_exact_matches += r.exact_int64_matches;
      if (r.exact_int64_mismatches != 0 || r.wrap_s32_matches != r.total_cells) all_ok = false;
    } else {
      neg_cases++;
      neg_cells += r.total_cells;
      neg_mismatches += r.exact_int64_mismatches;
      neg_wrap_matches += r.wrap_s32_matches;
      if (r.exact_int64_mismatches != r.total_cells || r.wrap_s32_matches != r.total_cells) all_ok = false;
    }
    printf("%-42s [%s x %s] K=%-6d neg=%d exact=%4d/%4d wrap_s32=%4d/%4d sample(exact=%lld, hw=%d)\n",
           r.name.c_str(), r.sign_a.c_str(), r.sign_b.c_str(), r.K,
           r.is_negative_control ? 1 : 0,
           r.exact_int64_matches, r.total_cells,
           r.wrap_s32_matches, r.total_cells,
           static_cast<long long>(r.sample_exact_int64), r.sample_hw_s32);
  }

  printf("\nSUMMARY: device=\"%s\" sm_%d%d safe_cases=%d (%d/%d exact) neg_controls=%d (%d/%d overflow detected, %d/%d match wrap_s32) status=%s\n",
         prop.name, prop.major, prop.minor,
         safe_cases, safe_exact_matches, safe_cells,
         neg_cases, neg_mismatches, neg_cells, neg_wrap_matches, neg_cells,
         all_ok ? "PASS" : "FAIL");

  if (json_path != nullptr) {
    FILE* f = fopen(json_path, "w");
    if (!f) {
      fprintf(stderr, "Failed to open %s for writing\n", json_path);
      return 1;
    }
    fprintf(f, "{\n");
    fprintf(f, "  \"schema\": \"kcert.phase3.int8_wgmma_litmus/v1\",\n");
    fprintf(f, "  \"target\": \"wgmma.mma_async.sync.aligned.m64n16k32.s32.{s8,u8}.{s8,u8}\",\n");
    fprintf(f, "  \"gpu_model\": \"%s\",\n", prop.name);
    fprintf(f, "  \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    fprintf(f, "  \"status\": \"%s\",\n", all_ok ? "PASS" : "FAIL");
    fprintf(f, "  \"summary\": {\n");
    fprintf(f, "    \"safe_cases\": %d,\n", safe_cases);
    fprintf(f, "    \"safe_cells\": %d,\n", safe_cells);
    fprintf(f, "    \"safe_exact_int64_matches\": %d,\n", safe_exact_matches);
    fprintf(f, "    \"safe_exact_int64_mismatches\": %d,\n", safe_cells - safe_exact_matches);
    fprintf(f, "    \"negative_controls\": %d,\n", neg_cases);
    fprintf(f, "    \"negative_control_cells\": %d,\n", neg_cells);
    fprintf(f, "    \"negative_control_overflows_detected\": %d,\n", neg_mismatches);
    fprintf(f, "    \"negative_control_wrap_s32_matches\": %d\n", neg_wrap_matches);
    fprintf(f, "  },\n");
    fprintf(f, "  \"cases\": [\n");
    for (size_t i = 0; i < results.size(); ++i) {
      const auto& r = results[i];
      fprintf(f, "    {\n");
      fprintf(f, "      \"name\": \"%s\",\n", r.name.c_str());
      fprintf(f, "      \"sign_a\": \"%s\",\n", r.sign_a.c_str());
      fprintf(f, "      \"sign_b\": \"%s\",\n", r.sign_b.c_str());
      fprintf(f, "      \"K\": %d,\n", r.K);
      fprintf(f, "      \"is_negative_control\": %s,\n", r.is_negative_control ? "true" : "false");
      fprintf(f, "      \"total_cells\": %d,\n", r.total_cells);
      fprintf(f, "      \"exact_int64_matches\": %d,\n", r.exact_int64_matches);
      fprintf(f, "      \"exact_int64_mismatches\": %d,\n", r.exact_int64_mismatches);
      fprintf(f, "      \"wrap_s32_matches\": %d,\n", r.wrap_s32_matches);
      fprintf(f, "      \"sample_exact_int64\": %lld,\n", static_cast<long long>(r.sample_exact_int64));
      fprintf(f, "      \"sample_hw_s32\": %d\n", r.sample_hw_s32);
      fprintf(f, "    }%s\n", (i + 1 < results.size()) ? "," : "");
    }
    fprintf(f, "  ]\n");
    fprintf(f, "}\n");
    fclose(f);
  }

  return all_ok ? 0 : 1;
}
