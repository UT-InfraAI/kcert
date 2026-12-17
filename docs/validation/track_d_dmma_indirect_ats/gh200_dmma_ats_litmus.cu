// Track D Hopper / Grace-Hopper GH200 (sm_90a) Hardware Litmus:
// 1. Hopper FP64 Tensor Core mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64
//    exact warp fragment lane maps (A: 8x4, B: 4x8, C/D: 8x8) vs CPU reference
//    + negative control with swapped A lane indices.
// 2. Grace-Hopper NVLink-C2C Coherent CPU<->GPU ATS (ScopeSys) Message Passing
//    over unified cudaMallocManaged / host-pinned coherent memory:
//    - CPU -> GPU: host writes payload + release store flag -> GPU ld.acquire.sys.global.u32
//    - GPU -> CPU: GPU writes payload + st.release.sys.global.u32 -> host acquire load
//    - GPU -> CPU fence variant: GPU writes payload + fence.acq_rel.sys + st.relaxed.sys.global.u32
//
// Compile-verify for GH200 (sm_90a):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false \
//        gh200_dmma_ats_litmus.cu -o /tmp/gh200_dmma_ats_litmus

#include <cuda_runtime.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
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

__device__ __forceinline__ uint32_t ld_acquire_sys_u32(const uint32_t* addr) {
  uint32_t v;
  asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(addr) : "memory");
  return v;
}

__device__ __forceinline__ void st_release_sys_u32(uint32_t* addr, uint32_t v) {
  asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(addr), "r"(v) : "memory");
}

__device__ __forceinline__ void fence_acq_rel_sys() {
  asm volatile("fence.acq_rel.sys;" ::: "memory");
}

__device__ __forceinline__ void st_relaxed_sys_u32(uint32_t* addr, uint32_t v) {
  asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: "l"(addr), "r"(v) : "memory");
}

// 1. Hopper DMMA m8n8k4.row.col.f64.f64.f64.f64 exact lane map kernel
__global__ void gh200_dmma_m8n8k4_kernel(const double* __restrict__ A,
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

// Negative control: swapped A lane map
__global__ void gh200_dmma_m8n8k4_swapped_negctrl(const double* __restrict__ A,
                                                  const double* __restrict__ B,
                                                  const double* __restrict__ C,
                                                  double* __restrict__ D,
                                                  int K) {
  int lane = threadIdx.x & 31;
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

// 2. GH200 NVLink-C2C ATS bidirectional CPU<->GPU ScopeSys message-passing kernel
// Protocol for each round r = 1..rounds:
//   - CPU writes payload_cpu2gpu[0..3] with expected pattern(r), releases flag_cpu2gpu = r
//   - GPU spins ld.acquire.sys.global.u32 on flag_cpu2gpu until == r, checks payload_cpu2gpu[0..3],
//     writes payload_gpu2cpu[0..3] with transform(r), then publishes flag_gpu2cpu = r via
//     st.release.sys (even rounds) or fence.acq_rel.sys + st.relaxed.sys (odd rounds).
//   - CPU spins acquire-load on flag_gpu2cpu until == r, checks payload_gpu2cpu[0..3].
__global__ void gh200_ats_sys_pingpong_kernel(uint64_t* payload_cpu2gpu,
                                              uint32_t* flag_cpu2gpu,
                                              uint64_t* payload_gpu2cpu,
                                              uint32_t* flag_gpu2cpu,
                                              uint32_t* gpu_stale_count,
                                              int rounds) {
  if (blockIdx.x != 0 || threadIdx.x != 0) return;
  uint32_t stale = 0;
  for (int r = 1; r <= rounds; ++r) {
    uint32_t target = static_cast<uint32_t>(r);
    while (ld_acquire_sys_u32(flag_cpu2gpu) < target) {
    }
    for (int j = 0; j < 4; ++j) {
      uint64_t expected = (static_cast<uint64_t>(r) << 32) ^ (0xA5A50000ULL + static_cast<uint64_t>(j));
      if (payload_cpu2gpu[j] != expected) {
        stale++;
      }
      payload_gpu2cpu[j] = expected ^ 0x5555FFFF0000AAAAULL;
    }
    if ((r & 1) == 0) {
      st_release_sys_u32(flag_gpu2cpu, target);
    } else {
      fence_acq_rel_sys();
      st_relaxed_sys_u32(flag_gpu2cpu, target);
    }
  }
  *gpu_stale_count = stale;
}

int main(int argc, char** argv) {
  std::string out_path = (argc > 1) ? argv[1] : "gh200_dmma_ats_litmus.json";

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  // Part 1: DMMA m8n8k4 verification
  const int K = 16;
  std::mt19937_64 rng(9001);
  std::uniform_int_distribution<int> idist(-32, 32);
  std::vector<double> hA(8 * K), hB(K * 8), hC(64), hD(64), hDNeg(64), hRef(64);
  for (auto& v : hA) v = static_cast<double>(idist(rng));
  for (auto& v : hB) v = static_cast<double>(idist(rng));
  for (auto& v : hC) v = static_cast<double>(idist(rng));
  for (int r = 0; r < 8; ++r) {
    for (int c = 0; c < 8; ++c) {
      double acc = hC[r * 8 + c];
      for (int k = 0; k < K; ++k) acc = std::fma(hA[r * K + k], hB[k * 8 + c], acc);
      hRef[r * 8 + c] = acc;
    }
  }

  double *dA = nullptr, *dB = nullptr, *dC = nullptr, *dD = nullptr, *dDNeg = nullptr;
  CUDA_CHECK(cudaMalloc(&dA, hA.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dB, hB.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dC, hC.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dD, hD.size() * sizeof(double)));
  CUDA_CHECK(cudaMalloc(&dDNeg, hDNeg.size() * sizeof(double)));
  CUDA_CHECK(cudaMemcpy(dA, hA.data(), hA.size() * sizeof(double), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dB, hB.data(), hB.size() * sizeof(double), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(dC, hC.data(), hC.size() * sizeof(double), cudaMemcpyHostToDevice));

  gh200_dmma_m8n8k4_kernel<<<1, 32>>>(dA, dB, dC, dD, K);
  gh200_dmma_m8n8k4_swapped_negctrl<<<1, 32>>>(dA, dB, dC, dDNeg, K);
  CUDA_CHECK(cudaGetLastError());
  CUDA_CHECK(cudaDeviceSynchronize());
  CUDA_CHECK(cudaMemcpy(hD.data(), dD, hD.size() * sizeof(double), cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(hDNeg.data(), dDNeg, hDNeg.size() * sizeof(double), cudaMemcpyDeviceToHost));

  int dmma_mismatches = 0, dmma_neg_mismatches = 0;
  for (int i = 0; i < 64; ++i) {
    if (f64_bits(hD[i]) != f64_bits(hRef[i])) dmma_mismatches++;
    if (f64_bits(hDNeg[i]) != f64_bits(hRef[i])) dmma_neg_mismatches++;
  }

  CUDA_CHECK(cudaFree(dA));
  CUDA_CHECK(cudaFree(dB));
  CUDA_CHECK(cudaFree(dC));
  CUDA_CHECK(cudaFree(dD));
  CUDA_CHECK(cudaFree(dDNeg));

  // Part 2: GH200 NVLink-C2C ATS ScopeSys CPU<->GPU ping-pong over unified memory
  const int ROUNDS = 4096;
  const bool ats_supported = (prop.concurrentManagedAccess != 0) &&
                             (prop.directManagedMemAccessFromHost != 0);
  uint32_t cpu_stale = 0;
  uint32_t gpu_stale_val = 0;
  if (ats_supported) {
    uint64_t* payload_cpu2gpu = nullptr;
    uint64_t* payload_gpu2cpu = nullptr;
    uint32_t* flag_cpu2gpu = nullptr;
    uint32_t* flag_gpu2cpu = nullptr;
    uint32_t* gpu_stale = nullptr;
    CUDA_CHECK(cudaMallocManaged(&payload_cpu2gpu, 4 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMallocManaged(&payload_gpu2cpu, 4 * sizeof(uint64_t)));
    CUDA_CHECK(cudaMallocManaged(&flag_cpu2gpu, sizeof(uint32_t)));
    CUDA_CHECK(cudaMallocManaged(&flag_gpu2cpu, sizeof(uint32_t)));
    CUDA_CHECK(cudaMallocManaged(&gpu_stale, sizeof(uint32_t)));
    *flag_cpu2gpu = 0;
    *flag_gpu2cpu = 0;
    *gpu_stale = 0;

    cudaStream_t stream = nullptr;
    CUDA_CHECK(cudaStreamCreate(&stream));
    gh200_ats_sys_pingpong_kernel<<<1, 1, 0, stream>>>(
        payload_cpu2gpu, flag_cpu2gpu, payload_gpu2cpu, flag_gpu2cpu, gpu_stale, ROUNDS);
    CUDA_CHECK(cudaGetLastError());

    for (int r = 1; r <= ROUNDS; ++r) {
      uint32_t target = static_cast<uint32_t>(r);
      for (int j = 0; j < 4; ++j) {
        payload_cpu2gpu[j] = (static_cast<uint64_t>(r) << 32) ^ (0xA5A50000ULL + static_cast<uint64_t>(j));
      }
      __atomic_store_n(flag_cpu2gpu, target, __ATOMIC_RELEASE);
      if ((r & 1) == 0) {
        // Even rounds: GPU st.release.sys -> CPU acquire load (SwRelAcq)
        while (__atomic_load_n(flag_gpu2cpu, __ATOMIC_ACQUIRE) < target) {
        }
      } else {
        // Odd rounds: GPU fence.acq_rel.sys + st.relaxed.sys -> CPU relaxed load + acq_rel fence (SwFenceFence)
        while (__atomic_load_n(flag_gpu2cpu, __ATOMIC_RELAXED) < target) {
        }
        __atomic_thread_fence(__ATOMIC_ACQ_REL);
      }
      for (int j = 0; j < 4; ++j) {
        uint64_t expected =
            ((static_cast<uint64_t>(r) << 32) ^ (0xA5A50000ULL + static_cast<uint64_t>(j))) ^
            0x5555FFFF0000AAAAULL;
        if (payload_gpu2cpu[j] != expected) {
          cpu_stale++;
        }
      }
    }
    CUDA_CHECK(cudaStreamSynchronize(stream));
    CUDA_CHECK(cudaStreamDestroy(stream));

    gpu_stale_val = *gpu_stale;
    CUDA_CHECK(cudaFree(payload_cpu2gpu));
    CUDA_CHECK(cudaFree(payload_gpu2cpu));
    CUDA_CHECK(cudaFree(flag_cpu2gpu));
    CUDA_CHECK(cudaFree(flag_gpu2cpu));
    CUDA_CHECK(cudaFree(gpu_stale));
  }

  bool passed = (dmma_mismatches == 0) && (dmma_neg_mismatches > 0) &&
                ats_supported && (cpu_stale == 0) && (gpu_stale_val == 0);

  std::ofstream jf(out_path);
  jf << "{\n";
  jf << "  \"schema\": \"kcert.track-d-gh200-litmus/v1\",\n";
  jf << "  \"device\": {\n";
  jf << "    \"name\": \"" << prop.name << "\",\n";
  jf << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  jf << "    \"sm_count\": " << prop.multiProcessorCount << ",\n";
  jf << "    \"concurrent_managed_access\": " << prop.concurrentManagedAccess << ",\n";
  jf << "    \"direct_managed_mem_access_from_host\": " << prop.directManagedMemAccessFromHost << ",\n";
  jf << "    \"pageable_memory_access\": " << prop.pageableMemoryAccess << "\n";
  jf << "  },\n";
  jf << "  \"dmma_m8n8k4_f64\": {\"k\": " << K << ", \"mismatches\": " << dmma_mismatches
     << ", \"neg_ctrl_mismatches\": " << dmma_neg_mismatches << "},\n";
  jf << "  \"ats_sys_pingpong\": {\"ats_supported\": " << (ats_supported ? "true" : "false")
     << ", \"rounds\": " << (ats_supported ? ROUNDS : 0)
     << ", \"cpu_stale_reads\": " << cpu_stale
     << ", \"gpu_stale_reads\": " << gpu_stale_val << "},\n";
  jf << "  \"passed\": " << (passed ? "true" : "false") << "\n";
  jf << "}\n";
  jf.close();

  std::printf("GH200 DMMA + NVLink-C2C ATS Litmus: dmma_mismatches=%d neg=%d cpu_stale=%u gpu_stale=%u passed=%s\n",
              dmma_mismatches, dmma_neg_mismatches, cpu_stale, gpu_stale_val, passed ? "true" : "false");
  return passed ? 0 : 1;
}
