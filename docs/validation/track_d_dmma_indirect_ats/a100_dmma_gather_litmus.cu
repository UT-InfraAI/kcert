// Track D Live A100 (sm_80) Hardware Litmus:
// 1. FP64 Tensor Core mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64
//    exact warp fragment lane maps (A: 8x4, B: 4x8, C/D: 8x8) vs CPU reference
//    + negative control with transposed/swapped A lane map.
// 2. Bounds-checked indirect gather, colliding atomic scatter-add (MoE/embedding
//    backward), varlen cu_seqlens segmented gather+scatter-add
//    + negative control using plain non-atomic scatter on colliding indices.
//
// Build & run on A100:
//   nvcc -gencode arch=compute_80,code=sm_80 -O3 -Xptxas=--fmad=false \
//        a100_dmma_gather_litmus.cu -o /tmp/a100_dmma_gather_litmus
//   /tmp/a100_dmma_gather_litmus a100_dmma_gather_litmus.json

#include <cuda_runtime.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

#define CUDA_CHECK(call)                                                      \
  do {                                                                        \
    cudaError_t err = (call);                                                 \
    if (err != cudaSuccess) {                                                 \
      std::fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,   \
                   cudaGetErrorString(err));                                  \
      std::exit(1);                                                           \
    }                                                                         \
  } while (0)

static inline uint64_t f64_bits(double x) {
  uint64_t b = 0;
  std::memcpy(&b, &x, sizeof(b));
  return b;
}

// Positive DMMA kernel: exact PTX ISA m8n8k4.row.col.f64.f64.f64.f64 lane maps
//   A (8x4): lane -> (lane / 4, lane % 4)
//   B (4x8): lane -> (lane % 4, lane / 4)
//   D (8x8): (lane, r) -> (lane / 4, 2 * (lane % 4) + r)  for r in {0, 1}
__global__ void dmma_m8n8k4_kernel(const double* __restrict__ A,
                                   const double* __restrict__ B,
                                   const double* __restrict__ C,
                                   double* __restrict__ D,
                                   int K) {
  int lane = threadIdx.x & 31;
  int a_row = lane / 4;
  int a_k = lane % 4;
  int b_k = lane % 4;
  int b_col = lane / 4;
  int d_row = lane / 4;
  int d_col0 = 2 * (lane % 4);
  int d_col1 = d_col0 + 1;

  double d0 = C[d_row * 8 + d_col0];
  double d1 = C[d_row * 8 + d_col1];

  for (int k0 = 0; k0 < K; k0 += 4) {
    double a0 = A[a_row * K + (k0 + a_k)];
    double b0 = B[(k0 + b_k) * 8 + b_col];
    asm volatile(
        "mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 "
        "{%0, %1}, {%2}, {%3}, {%4, %5};\n"
        : "=d"(d0), "=d"(d1)
        : "d"(a0), "d"(b0), "d"(d0), "d"(d1));
  }

  D[d_row * 8 + d_col0] = d0;
  D[d_row * 8 + d_col1] = d1;
}

// Negative control DMMA kernel: intentionally swaps A's (lane/4, lane%4) map
// to (lane%4, lane/4 % 4), violating dmma_f64_a_lane.
__global__ void dmma_m8n8k4_swapped_a_negctrl(const double* __restrict__ A,
                                              const double* __restrict__ B,
                                              const double* __restrict__ C,
                                              double* __restrict__ D,
                                              int K) {
  int lane = threadIdx.x & 31;
  // Intentional bug: swapped row/col indexing for A
  int a_row = (lane % 4) + ((lane / 16) * 4);
  int a_k = (lane / 4) % 4;
  int b_k = lane % 4;
  int b_col = lane / 4;
  int d_row = lane / 4;
  int d_col0 = 2 * (lane % 4);
  int d_col1 = d_col0 + 1;

  double d0 = C[d_row * 8 + d_col0];
  double d1 = C[d_row * 8 + d_col1];

  for (int k0 = 0; k0 < K; k0 += 4) {
    double a0 = A[a_row * K + (k0 + a_k)];
    double b0 = B[(k0 + b_k) * 8 + b_col];
    asm volatile(
        "mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 "
        "{%0, %1}, {%2}, {%3}, {%4, %5};\n"
        : "=d"(d0), "=d"(d1)
        : "d"(a0), "d"(b0), "d"(d0), "d"(d1));
  }

  D[d_row * 8 + d_col0] = d0;
  D[d_row * 8 + d_col1] = d1;
}

// Bounds-checked indirect gather: out[i] = src[idx[i]] if 0 <= idx[i] < extent
__global__ void indirect_gather_kernel(const int32_t* __restrict__ src,
                                       const int32_t* __restrict__ idx,
                                       int32_t* __restrict__ out,
                                       int n,
                                       int extent) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) {
    int32_t target = idx[i];
    if (target >= 0 && target < extent) {
      out[i] = src[target];
    }
  }
}

// Bounds-checked colliding atomic scatter-add: dst[idx[i]] += val[i]
__global__ void indirect_scatter_add_atomic_kernel(const int32_t* __restrict__ idx,
                                                   const int32_t* __restrict__ val,
                                                   int32_t* __restrict__ dst,
                                                   int n,
                                                   int extent) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) {
    int32_t target = idx[i];
    if (target >= 0 && target < extent) {
      atomicAdd(&dst[target], val[i]);
    }
  }
}

// Negative control: plain non-atomic scatter-add on colliding indices (lost updates!)
__global__ void indirect_scatter_add_nonatomic_negctrl(const int32_t* __restrict__ idx,
                                                       const int32_t* __restrict__ val,
                                                       int32_t* __restrict__ dst,
                                                       int n,
                                                       int extent) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) {
    int32_t target = idx[i];
    if (target >= 0 && target < extent) {
      dst[target] = dst[target] + val[i];
    }
  }
}

// Varlen cu_seqlens segmented gather + per-sequence reduction (one CTA per sequence)
__global__ void varlen_segment_sum_kernel(const int32_t* __restrict__ tokens,
                                          const int32_t* __restrict__ cu_seqlens,
                                          int32_t* __restrict__ seq_sums,
                                          int num_seqs) {
  int b = blockIdx.x;
  if (b >= num_seqs) return;
  int start = cu_seqlens[b];
  int end = cu_seqlens[b + 1];
  int32_t local = 0;
  for (int t = start + threadIdx.x; t < end; t += blockDim.x) {
    local += tokens[t];
  }
  atomicAdd(&seq_sums[b], local);
}

struct DmmaResult {
  std::string name;
  int k;
  int total_cells;
  int exact_bit_matches;
  int mismatches;
  double max_abs_err;
};

static DmmaResult run_dmma_case(const std::string& name,
                                int K,
                                bool integer_valued,
                                bool neg_ctrl,
                                uint64_t seed) {
  std::mt19937_64 rng(seed);
  std::uniform_int_distribution<int> idist(-32, 32);
  std::uniform_real_distribution<double> rdist(-4.0, 4.0);

  std::vector<double> hA(8 * K), hB(K * 8), hC(64), hD(64, 0.0), hRef(64, 0.0);
  for (auto& v : hA) v = integer_valued ? static_cast<double>(idist(rng)) : rdist(rng);
  for (auto& v : hB) v = integer_valued ? static_cast<double>(idist(rng)) : rdist(rng);
  for (auto& v : hC) v = integer_valued ? static_cast<double>(idist(rng)) : rdist(rng);

  // Exact IEEE 754 binary64 CPU reference (sequential FMA order matches DMMA for exact integer inputs)
  for (int r = 0; r < 8; ++r) {
    for (int c = 0; c < 8; ++c) {
      double acc = hC[r * 8 + c];
      for (int k = 0; k < K; ++k) {
        acc = std::fma(hA[r * K + k], hB[k * 8 + c], acc);
      }
      hRef[r * 8 + c] = acc;
    }
  }

  double *dA = nullptr, *dB = nullptr, *dC = nullptr, *dD = nullptr;
  CUDA_CHECK(cudaMalloc(&dA, hA.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dB, hB.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dC, hC.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dD, hD.size() * sizeof(double)));
  CUDA_CHECK(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(double), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(double), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(double), cudaMemcpyHostToDevice));

  if (neg_ctrl) {
    dmma_m8n8k4_swapped_a_negctrl<<<1, 32>>>(dA, dB, dC, dD, K);
  } else {
    dmma_m8n8k4_kernel<<<1, 32>>>(dA, dB, dC, dD, K);
  }
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(double), cudaMemcpyDeviceToHost));

  CUDA_CHECK(cudaFree(dA));
  CUDA_CHECK(cudaFree(dB));
  CUDA_CHECK(cudaFree(dC));
  CUDA_CHECK(cudaFree(dD));

  int exact = 0;
  int mismatches = 0;
  double max_err = 0.0;
  for (int i = 0; i < 64; ++i) {
    double err = std::fabs(hD[i] - hRef[i]);
    if (err > max_err) max_err = err;
    if (f64_bits(hD[i]) == f64_bits(hRef[i])) {
      exact++;
    } else if (integer_valued || neg_ctrl || err > 1e-11) {
      mismatches++;
    }
  }
  return {name, K, 64, exact, mismatches, max_err};
}

int main(int argc, char** argv) {
  std::string out_path = (argc > 1) ? argv[1] : "a100_dmma_gather_litmus.json";

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  // 1. DMMA tests (exact integer-valued K=4,16,64 + fractional K=4,16 + negative control)
  std::vector<DmmaResult> dmma_results;
  dmma_results.push_back(run_dmma_case("dmma_f64_exact_int_k4", 4, true, false, 1001));
  dmma_results.push_back(run_dmma_case("dmma_f64_exact_int_k16", 16, true, false, 1002));
  dmma_results.push_back(run_dmma_case("dmma_f64_exact_int_k64", 64, true, false, 1003));
  dmma_results.push_back(run_dmma_case("dmma_f64_fractional_k4", 4, false, false, 1004));
  dmma_results.push_back(run_dmma_case("dmma_f64_fractional_k16", 16, false, false, 1005));
  DmmaResult dmma_neg = run_dmma_case("neg_ctrl_dmma_swapped_a_lanes_k4", 4, true, true, 1006);

  // 2. Indirect gather + colliding atomic scatter-add + non-atomic negative control
  const int N_TOKENS = 65536;
  const int EXTENT = 64;  // Heavy collision factor: ~1024 updates per destination slot
  std::mt19937 rng(20261216);
  std::uniform_int_distribution<int32_t> idx_dist(0, EXTENT - 1);
  std::uniform_int_distribution<int32_t> val_dist(-500, 500);

  std::vector<int32_t> hSrc(EXTENT), hIdx(N_TOKENS), hVal(N_TOKENS);
  std::vector<int32_t> hGatherOut(N_TOKENS, 0), hGatherRef(N_TOKENS, 0);
  std::vector<int32_t> hScatterAtomic(EXTENT, 0), hScatterNonAtomic(EXTENT, 0), hScatterRef(EXTENT, 0);

  for (int i = 0; i < EXTENT; ++i) hSrc[i] = val_dist(rng) * 7 + i;
  for (int i = 0; i < N_TOKENS; ++i) {
    hIdx[i] = idx_dist(rng);
    hVal[i] = val_dist(rng);
    hGatherRef[i] = hSrc[hIdx[i]];
    hScatterRef[hIdx[i]] += hVal[i];
  }

  int32_t *dSrc = nullptr, *dIdx = nullptr, *dVal = nullptr, *dGatherOut = nullptr;
  int32_t *dScatterAtomic = nullptr, *dScatterNonAtomic = nullptr;
  CUDA_CHECK(cudaMalloc(&dSrc, EXTENT * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dIdx, N_TOKENS * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dVal, N_TOKENS * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dGatherOut, N_TOKENS * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dScatterAtomic, EXTENT * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dScatterNonAtomic, EXTENT * sizeof(int32_t)));

  CUDA_CHECK(cudaMemcpy(dSrc, hSrc.data(), EXTENT * sizeof(int32_t), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dIdx, hIdx.data(), N_TOKENS * sizeof(int32_t), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dVal, hVal.data(), N_TOKENS * sizeof(int32_t), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemset(dScatterAtomic, 0, EXTENT * sizeof(int32_t)));
  CUDA_CHECK(cudaMemset(dScatterNonAtomic, 0, EXTENT * sizeof(int32_t)));

  int block = 256;
  int grid = (N_TOKENS + block - 1) / block;
  indirect_gather_kernel<<<grid, block>>>(dSrc, dIdx, dGatherOut, N_TOKENS, EXTENT);
  indirect_scatter_add_atomic_kernel<<<grid, block>>>(dIdx, dVal, dScatterAtomic, N_TOKENS, EXTENT);
  indirect_scatter_add_nonatomic_negctrl<<<grid, block>>>(dIdx, dVal, dScatterNonAtomic, N_TOKENS, EXTENT);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());

  CUDA_CHECK(cudaMemcpy(hGatherOut.data(), dGatherOut, N_TOKENS * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(hScatterAtomic.data(), dScatterAtomic, EXTENT * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(hScatterNonAtomic.data(), dScatterNonAtomic, EXTENT * sizeof(int32_t), cudaMemcpyDeviceToHost));

  int gather_mismatches = 0;
  for (int i = 0; i < N_TOKENS; ++i) {
    if (hGatherOut[i] != hGatherRef[i]) gather_mismatches++;
  }
  int scatter_atomic_mismatches = 0;
  int scatter_nonatomic_mismatches = 0;
  for (int i = 0; i < EXTENT; ++i) {
    if (hScatterAtomic[i] != hScatterRef[i]) scatter_atomic_mismatches++;
    if (hScatterNonAtomic[i] != hScatterRef[i]) scatter_nonatomic_mismatches++;
  }

  // 3. Varlen cu_seqlens segmented reduction test
  const int NUM_SEQS = 32;
  std::vector<int32_t> hCuSeq(NUM_SEQS + 1, 0);
  std::uniform_int_distribution<int> len_dist(0, 512);
  for (int b = 0; b < NUM_SEQS; ++b) {
    hCuSeq[b + 1] = hCuSeq[b] + len_dist(rng);
  }
  int total_tokens = hCuSeq[NUM_SEQS];
  std::vector<int32_t> hTokens(total_tokens);
  for (int i = 0; i < total_tokens; ++i) hTokens[i] = val_dist(rng);
  std::vector<int32_t> hVarlenRef(NUM_SEQS, 0), hVarlenOut(NUM_SEQS, 0);
  for (int b = 0; b < NUM_SEQS; ++b) {
    for (int t = hCuSeq[b]; t < hCuSeq[b + 1]; ++t) hVarlenRef[b] += hTokens[t];
  }

  int32_t *dTokens = nullptr, *dCuSeq = nullptr, *dVarlenOut = nullptr;
  CUDA_CHECK(cudaMalloc(&dTokens, std::max(1, total_tokens) * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dCuSeq, (NUM_SEQS + 1) * sizeof(int32_t)));
  CUDA_CHECK(cudaMalloc(&dVarlenOut, NUM_SEQS * sizeof(int32_t)));
  if (total_tokens > 0) {
    CUDA_CHECK(cudaMemcpy(dTokens, hTokens.data(), total_tokens * sizeof(int32_t), cudaMemcpyHostToDevice));
  }
  CUDA_CHECK(cudaMemcpy(dCuSeq, hCuSeq.data(), (NUM_SEQS + 1) * sizeof(int32_t), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemset(dVarlenOut, 0, NUM_SEQS * sizeof(int32_t)));
  varlen_segment_sum_kernel<<<NUM_SEQS, 128>>>(dTokens, dCuSeq, dVarlenOut, NUM_SEQS);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(hVarlenOut.data(), dVarlenOut, NUM_SEQS * sizeof(int32_t), cudaMemcpyDeviceToHost));

  int varlen_mismatches = 0;
  for (int b = 0; b < NUM_SEQS; ++b) {
    if (hVarlenOut[b] != hVarlenRef[b]) varlen_mismatches++;
  }

  CUDA_CHECK(cudaFree(dSrc));
  CUDA_CHECK(cudaFree(dIdx));
  CUDA_CHECK(cudaFree(dVal));
  CUDA_CHECK(cudaFree(dGatherOut));
  CUDA_CHECK(cudaFree(dScatterAtomic));
  CUDA_CHECK(cudaFree(dScatterNonAtomic));
  CUDA_CHECK(cudaFree(dTokens));
  CUDA_CHECK(cudaFree(dCuSeq));
  CUDA_CHECK(cudaFree(dVarlenOut));

  bool all_pos_pass = (gather_mismatches == 0) && (scatter_atomic_mismatches == 0) &&
                      (varlen_mismatches == 0);
  for (const auto& r : dmma_results) {
    if (r.mismatches != 0) all_pos_pass = false;
  }
  bool neg_controls_triggered = (dmma_neg.mismatches > 0) && (scatter_nonatomic_mismatches > 0);

  std::ofstream jf(out_path);
  jf << "{\n";
  jf << "  \"schema\": \"kcert.track-d-a100-litmus/v1\",\n";
  jf << "  \"device\": {\n";
  jf << "    \"name\": \"" << prop.name << "\",\n";
  jf << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  jf << "    \"sm_count\": " << prop.multiProcessorCount << "\n";
  jf << "  },\n";
  jf << "  \"dmma_m8n8k4_f64\": [\n";
  for (size_t i = 0; i < dmma_results.size(); ++i) {
    const auto& r = dmma_results[i];
    jf << "    {\"name\": \"" << r.name << "\", \"k\": " << r.k
       << ", \"total_cells\": " << r.total_cells
       << ", \"exact_bit_matches\": " << r.exact_bit_matches
       << ", \"mismatches\": " << r.mismatches
       << ", \"max_abs_err\": " << r.max_abs_err << "}"
       << (i + 1 < dmma_results.size() ? "," : "") << "\n";
  }
  jf << "  ],\n";
  jf << "  \"dmma_negative_control\": {\n";
  jf << "    \"name\": \"" << dmma_neg.name << "\",\n";
  jf << "    \"k\": " << dmma_neg.k << ",\n";
  jf << "    \"total_cells\": " << dmma_neg.total_cells << ",\n";
  jf << "    \"exact_bit_matches\": " << dmma_neg.exact_bit_matches << ",\n";
  jf << "    \"mismatches\": " << dmma_neg.mismatches << ",\n";
  jf << "    \"expected_failure_observed\": " << (dmma_neg.mismatches > 0 ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"indirect_gather\": {\n";
  jf << "    \"tokens\": " << N_TOKENS << ",\n";
  jf << "    \"extent\": " << EXTENT << ",\n";
  jf << "    \"mismatches\": " << gather_mismatches << ",\n";
  jf << "    \"passed\": " << (gather_mismatches == 0 ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"indirect_scatter_add_atomic\": {\n";
  jf << "    \"tokens\": " << N_TOKENS << ",\n";
  jf << "    \"extent\": " << EXTENT << ",\n";
  jf << "    \"mismatches\": " << scatter_atomic_mismatches << ",\n";
  jf << "    \"passed\": " << (scatter_atomic_mismatches == 0 ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"indirect_scatter_nonatomic_negative_control\": {\n";
  jf << "    \"tokens\": " << N_TOKENS << ",\n";
  jf << "    \"extent\": " << EXTENT << ",\n";
  jf << "    \"corrupted_buckets\": " << scatter_nonatomic_mismatches << ",\n";
  jf << "    \"expected_failure_observed\": " << (scatter_nonatomic_mismatches > 0 ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"varlen_cu_seqlens\": {\n";
  jf << "    \"num_sequences\": " << NUM_SEQS << ",\n";
  jf << "    \"total_tokens\": " << total_tokens << ",\n";
  jf << "    \"mismatches\": " << varlen_mismatches << ",\n";
  jf << "    \"passed\": " << (varlen_mismatches == 0 ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"passed\": " << ((all_pos_pass && neg_controls_triggered) ? "true" : "false") << "\n";
  jf << "}\n";
  jf.close();

  std::printf("A100 DMMA + Indirect Gather/Scatter-Add + Varlen Litmus:\n");
  for (const auto& r : dmma_results) {
    std::printf("  %-34s k=%2d exact_bits=%2d/%2d mismatches=%d max_err=%.3e\n",
                r.name.c_str(), r.k, r.exact_bit_matches, r.total_cells, r.mismatches, r.max_abs_err);
  }
  std::printf("  %-34s k=%2d mismatches=%d/%d (negative control)\n",
              dmma_neg.name.c_str(), dmma_neg.k, dmma_neg.mismatches, dmma_neg.total_cells);
  std::printf("  indirect_gather:                  %d/%d exact (mismatches=%d)\n",
              N_TOKENS - gather_mismatches, N_TOKENS, gather_mismatches);
  std::printf("  indirect_scatter_add_atomic:      %d/%d exact (mismatches=%d)\n",
              EXTENT - scatter_atomic_mismatches, EXTENT, scatter_atomic_mismatches);
  std::printf("  indirect_scatter_nonatomic_neg:   %d/%d buckets corrupted (lost updates!)\n",
              scatter_nonatomic_mismatches, EXTENT);
  std::printf("  varlen_cu_seqlens:                %d/%d sequences exact (total_tokens=%d)\n",
              NUM_SEQS - varlen_mismatches, NUM_SEQS, total_tokens);
  std::printf("Wrote %s (passed=%s)\n", out_path.c_str(),
              (all_pos_pass && neg_controls_triggered) ? "true" : "false");

  return (all_pos_pass && neg_controls_triggered) ? 0 : 1;
}
