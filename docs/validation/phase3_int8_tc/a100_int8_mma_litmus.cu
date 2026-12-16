// Live A100 (sm_80) INT8 Tensor Core Litmus Harness
// Tests mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32
// across all 4 sign combinations, multi-tile K-chains, boundary K-depths,
// and deliberate s32 overflow negative controls against exact int64 CPU reference.
//
// Fragment lane maps match src/spec/target/MmaInt8Numerics.v:
//   groupID = lane / 4, tid_in_grp = lane % 4
//   A (16x32, 4 u32 regs, 4 bytes/reg):
//     row = groupID + 8 * (reg % 2)
//     k   = 16 * (reg / 2) + 4 * tid_in_grp + byte
//   B (32x8, 2 u32 regs, 4 bytes/reg):
//     k   = 16 * reg + 4 * tid_in_grp + byte
//     col = groupID
//   C/D (16x8, 4 s32 regs):
//     row = groupID + 8 * (reg / 2)
//     col = 2 * tid_in_grp + (reg % 2)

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

template <int SA, int SB>
__device__ __forceinline__ void mma_m16n8k32_inst(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3);

template <>
__device__ __forceinline__ void mma_m16n8k32_inst<SIGN_S8, SIGN_S8>(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_m16n8k32_inst<SIGN_S8, SIGN_U8>(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k32.row.col.s32.s8.u8.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_m16n8k32_inst<SIGN_U8, SIGN_S8>(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k32.row.col.s32.u8.s8.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_m16n8k32_inst<SIGN_U8, SIGN_U8>(
    int32_t& d0, int32_t& d1, int32_t& d2, int32_t& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k32.row.col.s32.u8.u8.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

// Kernel: single warp computes D[16x8] = C[16x8] + A[16xK] * B[Kx8]
// A stored row-major: A[row * K + k]
// B stored col-major: B[col * K + k]
// C, D stored row-major: C[row * 8 + col]
template <int SA, int SB>
__global__ void mma_int8_chain_kernel(
    const uint8_t* __restrict__ A,
    const uint8_t* __restrict__ B,
    const int32_t* __restrict__ C,
    int32_t* __restrict__ D,
    int K) {
  const int lane = threadIdx.x & 31;
  const int groupID = lane >> 2;
  const int tid_in_grp = lane & 3;

  // Load initial C fragment using proved mma_int8_d_lane map
  int32_t d[4];
  #pragma unroll
  for (int r = 0; r < 4; ++r) {
    int row = groupID + 8 * (r >> 1);
    int col = 2 * tid_in_grp + (r & 1);
    d[r] = C[row * 8 + col];
  }

  for (int k0 = 0; k0 < K; k0 += 32) {
    uint32_t a[4];
    #pragma unroll
    for (int r = 0; r < 4; ++r) {
      int row = groupID + 8 * (r & 1);
      int kb  = k0 + 16 * (r >> 1) + 4 * tid_in_grp;
      uint32_t w = 0;
      #pragma unroll
      for (int b = 0; b < 4; ++b) {
        w |= static_cast<uint32_t>(A[row * K + kb + b]) << (8 * b);
      }
      a[r] = w;
    }

    uint32_t b_frag[2];
    #pragma unroll
    for (int r = 0; r < 2; ++r) {
      int col = groupID;
      int kb  = k0 + 16 * r + 4 * tid_in_grp;
      uint32_t w = 0;
      #pragma unroll
      for (int b = 0; b < 4; ++b) {
        w |= static_cast<uint32_t>(B[col * K + kb + b]) << (8 * b);
      }
      b_frag[r] = w;
    }

    mma_m16n8k32_inst<SA, SB>(
        d[0], d[1], d[2], d[3],
        a[0], a[1], a[2], a[3],
        b_frag[0], b_frag[1],
        d[0], d[1], d[2], d[3]);
  }

  // Store D fragment using proved mma_int8_d_lane map
  #pragma unroll
  for (int r = 0; r < 4; ++r) {
    int row = groupID + 8 * (r >> 1);
    int col = 2 * tid_in_grp + (r & 1);
    D[row * 8 + col] = d[r];
  }
}

// Fast repeated-tile kernel for testing very large K (up to 131072) with constant byte patterns
template <int SA, int SB>
__global__ void mma_int8_const_chain_kernel(
    uint8_t valA,
    uint8_t valB,
    int32_t acc0,
    int32_t* __restrict__ D,
    int k_tiles) {
  const int lane = threadIdx.x & 31;
  const int groupID = lane >> 2;
  const int tid_in_grp = lane & 3;

  int32_t d0 = acc0, d1 = acc0, d2 = acc0, d3 = acc0;
  uint32_t wa = static_cast<uint32_t>(valA) * 0x01010101U;
  uint32_t wb = static_cast<uint32_t>(valB) * 0x01010101U;

  for (int t = 0; t < k_tiles; ++t) {
    mma_m16n8k32_inst<SA, SB>(
        d0, d1, d2, d3,
        wa, wa, wa, wa,
        wb, wb,
        d0, d1, d2, d3);
  }

  int32_t d[4] = {d0, d1, d2, d3};
  #pragma unroll
  for (int r = 0; r < 4; ++r) {
    int row = groupID + 8 * (r >> 1);
    int col = 2 * tid_in_grp + (r & 1);
    D[row * 8 + col] = d[r];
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
  std::vector<uint8_t> hA(16 * K);
  std::vector<uint8_t> hB(8 * K);
  std::vector<int32_t> hC(16 * 8);
  std::vector<int32_t> hD(16 * 8, 0);

  uint32_t rng = seed;
  for (int i = 0; i < 16 * K; ++i) {
    if (pattern_mode == 0) {
      // Full-range pseudorandom bytes
      hA[i] = static_cast<uint8_t>(xorshift32(rng) & 0xFF);
    } else {
      // Edge values: -128 (0x80), 127 (0x7F), 0 (0x00), 1 (0x01), 255 (0xFF), -1 (0xFF)
      const uint8_t edges[6] = {0x80, 0x7F, 0x00, 0x01, 0xFF, 0xFE};
      hA[i] = edges[xorshift32(rng) % 6];
    }
  }
  for (int i = 0; i < 8 * K; ++i) {
    if (pattern_mode == 0) {
      hB[i] = static_cast<uint8_t>(xorshift32(rng) & 0xFF);
    } else {
      const uint8_t edges[6] = {0x80, 0x7F, 0x00, 0x01, 0xFF, 0xFE};
      hB[i] = edges[xorshift32(rng) % 6];
    }
  }
  for (int i = 0; i < 128; ++i) {
    int32_t v = static_cast<int32_t>(xorshift32(rng) % 200001) - 100000;
    hC[i] = v;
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

  mma_int8_chain_kernel<SA, SB><<<1, 32>>>(dA, dB, dC, dD, K);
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
  res.total_cells = 128;
  res.exact_int64_matches = 0;
  res.exact_int64_mismatches = 0;
  res.wrap_s32_matches = 0;
  res.sample_exact_int64 = 0;
  res.sample_hw_s32 = 0;

  for (int row = 0; row < 16; ++row) {
    for (int col = 0; col < 8; ++col) {
      int64_t acc = static_cast<int64_t>(hC[row * 8 + col]);
      for (int k = 0; k < K; ++k) {
        acc += decode_byte(static_cast<SignKind>(SA), hA[row * K + k]) *
               decode_byte(static_cast<SignKind>(SB), hB[col * K + k]);
      }
      int32_t hw = hD[row * 8 + col];
      if (row == 0 && col == 0) {
        res.sample_exact_int64 = acc;
        res.sample_hw_s32 = hw;
      }
      if (static_cast<int64_t>(hw) == acc) {
        res.exact_int64_matches++;
      } else {
        res.exact_int64_mismatches++;
      }
      if (hw == wrap_s32_host(acc)) {
        res.wrap_s32_matches++;
      }
    }
  }
  return res;
}

template <int SA, int SB>
CaseResult run_const_case(const std::string& name, uint8_t valA, uint8_t valB,
                          int32_t acc0, int k_tiles, bool is_neg) {
  std::vector<int32_t> hD(128, 0);
  int32_t* dD = nullptr;
  CHECK_CUDA(cudaMalloc(&dD, hD.size() * sizeof(int32_t)));

  mma_int8_const_chain_kernel<SA, SB><<<1, 32>>>(valA, valB, acc0, dD, k_tiles);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(dD));

  int K = k_tiles * 32;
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
  res.total_cells = 128;
  res.exact_int64_matches = 0;
  res.exact_int64_mismatches = 0;
  res.wrap_s32_matches = 0;
  res.sample_exact_int64 = exact;
  res.sample_hw_s32 = hD[0];

  for (int i = 0; i < 128; ++i) {
    if (static_cast<int64_t>(hD[i]) == exact) {
      res.exact_int64_matches++;
    } else {
      res.exact_int64_mismatches++;
    }
    if (hD[i] == wrapped) {
      res.wrap_s32_matches++;
    }
  }
  return res;
}

int main(int argc, char** argv) {
  const char* json_path = (argc > 1) ? argv[1] : nullptr;

  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  std::vector<CaseResult> results;

  // 1. All 4 sign combinations across K=32 (random & edges), K=256, K=1024, K=4096
  const int k_list[] = {32, 256, 1024, 4096};
  for (int K : k_list) {
    results.push_back(run_matrix_case<SIGN_S8, SIGN_S8>("s8_s8_rand_k" + std::to_string(K), K, 0, 1001 + K));
    results.push_back(run_matrix_case<SIGN_S8, SIGN_U8>("s8_u8_rand_k" + std::to_string(K), K, 0, 2001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_S8>("u8_s8_rand_k" + std::to_string(K), K, 0, 3001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_U8>("u8_u8_rand_k" + std::to_string(K), K, 0, 4001 + K));
  }

  // Edge-value matrix cases (including -128, 127, 255) at K=32 and K=4096
  for (int K : {32, 4096}) {
    results.push_back(run_matrix_case<SIGN_S8, SIGN_S8>("s8_s8_edge_k" + std::to_string(K), K, 1, 5001 + K));
    results.push_back(run_matrix_case<SIGN_S8, SIGN_U8>("s8_u8_edge_k" + std::to_string(K), K, 1, 6001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_S8>("u8_s8_edge_k" + std::to_string(K), K, 1, 7001 + K));
    results.push_back(run_matrix_case<SIGN_U8, SIGN_U8>("u8_u8_edge_k" + std::to_string(K), K, 1, 8001 + K));
  }

  // 2. Boundary safe K-depth chains (tight multiples of 32 inside proved s32 overflow-free thresholds)
  // s8*s8: max prod 16384, safe K <= 131071, largest K%32=0 is 131040 (4095 tiles)
  results.push_back(run_const_case<SIGN_S8, SIGN_S8>("boundary_safe_s8_s8_k131040", 0x80, 0x80, 0, 4095, false));
  // s8*u8: max abs prod 32640, safe K <= 65792 (2056 tiles)
  results.push_back(run_const_case<SIGN_S8, SIGN_U8>("boundary_safe_s8_u8_k65792", 0x80, 0xFF, 0, 2056, false));
  // u8*s8: max abs prod 32640, safe K <= 65792 (2056 tiles)
  results.push_back(run_const_case<SIGN_U8, SIGN_S8>("boundary_safe_u8_s8_k65792", 0xFF, 0x80, 0, 2056, false));
  // u8*u8: max prod 65025, safe K <= 33025, largest K%32=0 is 33024 (1032 tiles)
  results.push_back(run_const_case<SIGN_U8, SIGN_U8>("boundary_safe_u8_u8_k33024", 0xFF, 0xFF, 0, 1032, false));

  // 3. Deliberate s32 overflow negative controls (must mismatch exact int64, must match wrap_s32)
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
      if (r.exact_int64_mismatches != 0 || r.wrap_s32_matches != r.total_cells) {
        all_ok = false;
      }
    } else {
      neg_cases++;
      neg_cells += r.total_cells;
      neg_mismatches += r.exact_int64_mismatches;
      neg_wrap_matches += r.wrap_s32_matches;
      if (r.exact_int64_mismatches != r.total_cells || r.wrap_s32_matches != r.total_cells) {
        all_ok = false;
      }
    }
    printf("%-42s [%s x %s] K=%-6d neg=%d exact=%3d/%3d wrap_s32=%3d/%3d sample(exact=%lld, hw=%d)\n",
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
    fprintf(f, "  \"schema\": \"kcert.phase3.int8_tc_litmus/v1\",\n");
    fprintf(f, "  \"target\": \"mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32\",\n");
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
