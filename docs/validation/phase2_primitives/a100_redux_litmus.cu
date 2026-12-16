// Reproducible A100 (sm_80) litmus for PTX redux.sync.{add,min,max}.{u32,s32}
// Validating src/spec/target/PtxReduxSync.v (a100_redux_sync_conformance).
//
// Build & run on A100:
//   nvcc -arch=sm_80 -O3 a100_redux_litmus.cu -o a100_redux_litmus && ./a100_redux_litmus
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <limits>
#include <algorithm>

static __global__ void redux_kernel(
    const uint32_t* __restrict__ in,
    uint32_t* __restrict__ out_add_u32,
    uint32_t* __restrict__ out_min_u32,
    uint32_t* __restrict__ out_max_u32,
    uint32_t* __restrict__ out_add_s32,
    uint32_t* __restrict__ out_min_s32,
    uint32_t* __restrict__ out_max_s32,
    int num_warps) {
  int idx = blockIdx.x * blockDim.x + threadIdx.x;
  int warp = idx / 32;
  if (warp >= num_warps) return;
  uint32_t v = in[idx];
  uint32_t r_add_u, r_min_u, r_max_u;
  int32_t sv = static_cast<int32_t>(v);
  int32_t r_add_s, r_min_s, r_max_s;
  asm volatile("redux.sync.add.u32 %0, %1, 0xffffffff;" : "=r"(r_add_u) : "r"(v));
  asm volatile("redux.sync.min.u32 %0, %1, 0xffffffff;" : "=r"(r_min_u) : "r"(v));
  asm volatile("redux.sync.max.u32 %0, %1, 0xffffffff;" : "=r"(r_max_u) : "r"(v));
  asm volatile("redux.sync.add.s32 %0, %1, 0xffffffff;" : "=r"(r_add_s) : "r"(sv));
  asm volatile("redux.sync.min.s32 %0, %1, 0xffffffff;" : "=r"(r_min_s) : "r"(sv));
  asm volatile("redux.sync.max.s32 %0, %1, 0xffffffff;" : "=r"(r_max_s) : "r"(sv));
  out_add_u32[idx] = r_add_u;
  out_min_u32[idx] = r_min_u;
  out_max_u32[idx] = r_max_u;
  out_add_s32[idx] = static_cast<uint32_t>(r_add_s);
  out_min_s32[idx] = static_cast<uint32_t>(r_min_s);
  out_max_s32[idx] = static_cast<uint32_t>(r_max_s);
}

static uint32_t splitmix32(uint64_t& state) {
  uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return static_cast<uint32_t>(z ^ (z >> 31));
}

#define CUDA_CHECK(call) do {                                             \
  cudaError_t err__ = (call);                                             \
  if (err__ != cudaSuccess) {                                             \
    std::fprintf(stderr, "CUDA error %s at line %d\n",                    \
                 cudaGetErrorString(err__), __LINE__);                    \
    std::exit(1);                                                         \
  }                                                                       \
} while (0)

int main() {
  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  constexpr int kEdgeWarps = 12;
  constexpr int kRandWarps = 4096;
  constexpr int kNumWarps = kEdgeWarps + kRandWarps;
  constexpr int kTotal = kNumWarps * 32;

  std::vector<uint32_t> h_in(kTotal, 0);
  auto set_warp = [&](int w, auto fn) {
    for (int l = 0; l < 32; ++l) h_in[w * 32 + l] = fn(l);
  };

  // 12 adversarial edge warps
  set_warp(0, [](int) { return 0u; });
  set_warp(1, [](int) { return 0xffffffffu; });
  set_warp(2, [](int) { return 0x7fffffffu; });
  set_warp(3, [](int) { return 0x80000000u; });
  set_warp(4, [](int l) { return l == 0 ? 0x7fffffffu : (l == 1 ? 1u : 0u); });
  set_warp(5, [](int l) { return l == 0 ? 0xffffffffu : (l == 1 ? 1u : 0u); });
  set_warp(6, [](int l) { return l == 0 ? 0x80000000u : (l == 1 ? 0xffffffffu : 0u); });
  set_warp(7, [](int l) { return (l & 1) ? 0x7fffffffu : 0x80000000u; });
  set_warp(8, [](int l) { return (l & 1) ? 0xffffffffu : 0u; });
  set_warp(9, [](int l) { return static_cast<uint32_t>(-1 - l * 1000000); });
  set_warp(10, [](int l) { return 1u << l; });
  // Warp 11: explicit INT_MIN / 0xffffffff signed-vs-unsigned contrast warp
  set_warp(11, [](int l) {
    if (l == 0) return 0x80000000u;  // INT_MIN (s32), 2^31 (u32)
    if (l == 1) return 0xffffffffu;  // -1 (s32), UINT_MAX (u32)
    if (l == 2) return 0x7fffffffu;  // INT_MAX (s32), 2^31-1 (u32)
    if (l == 3) return 0x00000001u;  // +1 (s32), 1 (u32)
    return static_cast<uint32_t>(l + 10);
  });

  const uint32_t interesting[] = {
      0u, 1u, 2u, 0x7fffffffu, 0x80000000u, 0x80000001u, 0xfffffffeu, 0xffffffffu
  };
  uint64_t rng = 0x20261216a100ULL;
  for (int w = kEdgeWarps; w < kNumWarps; ++w) {
    for (int l = 0; l < 32; ++l) {
      uint32_t r = splitmix32(rng);
      if ((w & 7) == 0 && (r & 3) == 0) {
        h_in[w * 32 + l] = interesting[splitmix32(rng) & 7];
      } else {
        h_in[w * 32 + l] = r;
      }
    }
  }

  uint32_t *d_in = nullptr, *d_au = nullptr, *d_minu = nullptr, *d_maxu = nullptr;
  uint32_t *d_as = nullptr, *d_mins = nullptr, *d_maxs = nullptr;
  size_t bytes = static_cast<size_t>(kTotal) * sizeof(uint32_t);
  CUDA_CHECK(cudaMalloc(&d_in, bytes));
  CUDA_CHECK(cudaMalloc(&d_au, bytes));
  CUDA_CHECK(cudaMalloc(&d_minu, bytes));
  CUDA_CHECK(cudaMalloc(&d_maxu, bytes));
  CUDA_CHECK(cudaMalloc(&d_as, bytes));
  CUDA_CHECK(cudaMalloc(&d_mins, bytes));
  CUDA_CHECK(cudaMalloc(&d_maxs, bytes));
  CUDA_CHECK(cudaMemcpy(d_in, h_in.data(), bytes, cudaMemcpyHostToDevice));

  int threads = 256;
  int blocks = (kTotal + threads - 1) / threads;
  redux_kernel<<<blocks, threads>>>(d_in, d_au, d_minu, d_maxu, d_as, d_mins, d_maxs, kNumWarps);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());

  std::vector<uint32_t> h_au(kTotal), h_minu(kTotal), h_maxu(kTotal);
  std::vector<uint32_t> h_as(kTotal), h_mins(kTotal), h_maxs(kTotal);
  CUDA_CHECK(cudaMemcpy(h_au.data(), d_au, bytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_minu.data(), d_minu, bytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_maxu.data(), d_maxu, bytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_as.data(), d_as, bytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_mins.data(), d_mins, bytes, cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(h_maxs.data(), d_maxs, bytes, cudaMemcpyDeviceToHost));

  uint64_t mm_au = 0, mm_minu = 0, mm_maxu = 0, mm_as = 0, mm_mins = 0, mm_maxs = 0;
  uint64_t uniform_mm = 0;

  for (int w = 0; w < kNumWarps; ++w) {
    uint32_t sum_u = 0;
    uint32_t min_u = std::numeric_limits<uint32_t>::max();
    uint32_t max_u = 0;
    int32_t min_s = std::numeric_limits<int32_t>::max();
    int32_t max_s = std::numeric_limits<int32_t>::min();
    for (int l = 0; l < 32; ++l) {
      uint32_t x = h_in[w * 32 + l];
      int32_t sx = static_cast<int32_t>(x);
      sum_u += x;
      min_u = std::min(min_u, x);
      max_u = std::max(max_u, x);
      min_s = std::min(min_s, sx);
      max_s = std::max(max_s, sx);
    }
    int base = w * 32;
    for (int l = 0; l < 32; ++l) {
      if (h_au[base + l] != sum_u) ++mm_au;
      if (h_minu[base + l] != min_u) ++mm_minu;
      if (h_maxu[base + l] != max_u) ++mm_maxu;
      if (h_as[base + l] != sum_u) ++mm_as;
      if (h_mins[base + l] != static_cast<uint32_t>(min_s)) ++mm_mins;
      if (h_maxs[base + l] != static_cast<uint32_t>(max_s)) ++mm_maxs;
      if (h_au[base + l] != h_au[base] || h_minu[base + l] != h_minu[base] ||
          h_maxu[base + l] != h_maxu[base] || h_as[base + l] != h_as[base] ||
          h_mins[base + l] != h_mins[base] || h_maxs[base + l] != h_maxs[base]) {
        ++uniform_mm;
      }
    }
  }

  // Negative control on warp 11 (contains INT_MIN=0x80000000, -1=0xffffffff, INT_MAX=0x7fffffff, 1):
  // s32 min is 0x80000000 vs u32 min 0x00000001; s32 max is 0x7fffffff vs u32 max 0xffffffff.
  uint64_t neg_min_s32_vs_u32 = 0, neg_max_s32_vs_u32 = 0;
  for (int l = 0; l < 32; ++l) {
    int idx = 11 * 32 + l;
    if (h_mins[idx] != h_minu[idx]) ++neg_min_s32_vs_u32;
    if (h_maxs[idx] != h_maxu[idx]) ++neg_max_s32_vs_u32;
  }

  uint64_t total_mm = mm_au + mm_minu + mm_maxu + mm_as + mm_mins + mm_maxs + uniform_mm;
  bool passed = (total_mm == 0) && (neg_min_s32_vs_u32 == 32) && (neg_max_s32_vs_u32 == 32);

  std::printf("{\n");
  std::printf("  \"device\": \"%s\",\n", prop.name);
  std::printf("  \"sm_arch\": \"sm_%d%d\",\n", prop.major, prop.minor);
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
  std::printf("    \"warp_uniformity_mismatches\": %llu,\n", (unsigned long long)uniform_mm);
  std::printf("    \"total_mismatches\": %llu,\n", (unsigned long long)total_mm);
  std::printf("    \"negative_controls\": {\n");
  std::printf("      \"s32_vs_u32_min_mismatches_on_int_min_and_all_ones\": %llu,\n", (unsigned long long)neg_min_s32_vs_u32);
  std::printf("      \"s32_vs_u32_max_mismatches_on_int_min_and_all_ones\": %llu\n", (unsigned long long)neg_max_s32_vs_u32);
  std::printf("    },\n");
  std::printf("    \"passed\": %s\n", passed ? "true" : "false");
  std::printf("  }\n");
  std::printf("}\n");

  cudaFree(d_in); cudaFree(d_au); cudaFree(d_minu); cudaFree(d_maxu);
  cudaFree(d_as); cudaFree(d_mins); cudaFree(d_maxs);
  return passed ? 0 : 1;
}
