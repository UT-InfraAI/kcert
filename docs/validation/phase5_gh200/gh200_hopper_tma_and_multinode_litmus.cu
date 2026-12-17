// Phase 5B: Hopper / GH200 (sm_90a) TMA GMEM Store Visibility (ClauseTmaAsyncSys)
// & Grace-Hopper NVLink-C2C Cross-Device .sys Coherency Litmus Harness
//
// Validates:
//   1. gh200_capability_probe:
//        Device attributes (sm_90a, SMs, HBM3, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED,
//        CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH, CU_DEVICE_ATTRIBUTE_PAGEABLE_MEMORY_ACCESS,
//        CUDA driver & runtime versions).
//   2. tma_gmem_store_sys_pass (Positive Control for ClauseTmaAsyncSys):
//        Producer CTA fills 4 KB (1024 x u32) SMEM tile -> bar.sync 0 ->
//        fence.proxy.async.shared::cta -> cp.async.bulk.global.shared::cta.bulk_group ->
//        cp.async.bulk.commit_group -> cp.async.bulk.wait_group 0 ->
//        fence.proxy.async.global -> bar.sync 0 -> st.release.sys.global.u32.
//        Consumer CTA on a different SM spins on ld.acquire.sys.global.u32 and
//        verifies all 1024 words across 32,768 trials.
//   3. neg_missing_tma_wait_group (Negative Control 1 for ClauseTmaAsyncSys):
//        Exact mirror omitting cp.async.bulk.wait_group 0 before st.release.sys.
//   4. neg_missing_tma_proxy_fence (Negative Control 2 for ClauseTmaAsyncSys):
//        (a) Missing fence.proxy.async.global between wait_group 0 and st.release.sys.
//        (b) Missing fence.proxy.async.shared::cta between generic SMEM store and TMA bulk store.
//   5. gh200_c2c_gpu_tma_to_grace_cpu_sys (Grace-Hopper NVLink-C2C Cross-Device .sys):
//        GH200 GPU TMA bulk store + wait_group 0 + fence.proxy.async.global +
//        st.release.sys.global.u32 -> Grace ARM64 CPU std::atomic_ref::load(acquire)
//        (ARM64 ldar) verifying all 1024 words across 4,096 rounds.
//
// Build (Hopper sm_90a, C++20):
//   nvcc -O3 -arch=sm_90a -std=c++20 gh200_hopper_tma_and_multinode_litmus.cu -lcuda -o gh200_litmus

#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cuda.h>
#include <cuda_runtime.h>
#include <string>
#include <thread>
#include <vector>

#define CUDA_CHECK(call)                                                      \
  do {                                                                        \
    cudaError_t err__ = (call);                                               \
    if (err__ != cudaSuccess) {                                               \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,        \
              cudaGetErrorString(err__));                                     \
      std::exit(1);                                                           \
    }                                                                         \
  } while (0)

#define CU_CHECK(call)                                                        \
  do {                                                                        \
    CUresult res__ = (call);                                                  \
    if (res__ != CUDA_SUCCESS) {                                              \
      const char* msg__ = nullptr;                                            \
      cuGetErrorString(res__, &msg__);                                        \
      fprintf(stderr, "CUDA driver error at %s:%d: %s (%d)\n", __FILE__,      \
              __LINE__, msg__ ? msg__ : "unknown", (int)res__);               \
      std::exit(1);                                                           \
    }                                                                         \
  } while (0)

static constexpr uint32_t TILE_WORDS = 1024;
static constexpr uint32_t TILE_BYTES = TILE_WORDS * sizeof(uint32_t); // 4096 bytes (128B aligned)
static constexpr uint32_t CTA_THREADS = 128;
static constexpr uint32_t NUM_PAIRS = 16;
static constexpr uint32_t GPU_ROUNDS = 2048;   // 16 * 2048 = 32,768 trials
static constexpr uint32_t C2C_ROUNDS = 4096;   // 4,096 GPU->Grace CPU rounds
static constexpr uint64_t WATCHDOG_CYCLES = 8000000000ULL; // ~4-5s on GH200

__host__ __device__ static inline uint32_t expected_word(uint32_t pair_id,
                                                         uint32_t round,
                                                         uint32_t idx) {
  uint32_t x = (pair_id + 1u) * 0x9E3779B1u ^ (round * 0x85EBCA77u) ^ (idx * 0xC2B2AE3Du);
  x ^= x >> 16;
  x *= 0x7FEB352Du;
  x ^= x >> 15;
  return x | 1u; // never 0
}

__device__ static inline uint32_t get_smid() {
  uint32_t smid;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  return smid;
}

__device__ static inline uint32_t ld_acq_sys_u32(const uint32_t* ptr) {
  uint32_t val;
  asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr) : "memory");
  return val;
}

__device__ static inline void st_rel_sys_u32(uint32_t* ptr, uint32_t val) {
  asm volatile("st.release.sys.global.u32 [%0], %1;" : : "l"(ptr), "r"(val) : "memory");
}

__device__ static inline uint32_t ld_global_weak_u32(const uint32_t* ptr) {
  uint32_t val;
  asm volatile("ld.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr) : "memory");
  return val;
}

__device__ static inline void fence_proxy_async_shared_cta() {
  asm volatile("fence.proxy.async.shared::cta;" : : : "memory");
}

__device__ static inline void fence_proxy_async_global() {
  asm volatile("fence.proxy.async.global;" : : : "memory");
}

__device__ static inline void tma_bulk_store_s2g(void* gmem_dst, const void* smem_src, uint32_t bytes) {
  uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_src));
  asm volatile(
      "cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;\n"
      :
      : "l"(gmem_dst), "r"(smem_addr), "r"(bytes)
      : "memory");
}

__device__ static inline void tma_commit_group() {
  asm volatile("cp.async.bulk.commit_group;" : : : "memory");
}

__device__ static inline void tma_wait_group_0() {
  asm volatile("cp.async.bulk.wait_group 0;" : : : "memory");
}

__device__ static inline bool spin_wait_sys_ge(const uint32_t* sig, uint32_t target) {
  uint64_t t0 = clock64();
  while (ld_acq_sys_u32(sig) < target) {
    if ((clock64() - t0) > WATCHDOG_CYCLES) {
      return false;
    }
  }
  return true;
}

enum TmaTestMode : int {
  MODE_PASS = 0,
  MODE_NEG_MISSING_WAIT_GROUP = 1,
  MODE_NEG_MISSING_ASYNC_GLOBAL_FENCE = 2,
  MODE_NEG_MISSING_ASYNC_SMEM_FENCE = 3,
  MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE = 4,
};

struct PairStats {
  uint64_t stale_words;
  uint64_t stale_trials;
  uint64_t completed_trials;
  uint32_t timeouts;
  uint32_t prod_smid;
  uint32_t cons_smid;
};

// Templated so nvcc emits distinct, zero-branch SASS per positive/negative control!
template <int MODE, uint32_t WORDS>
__global__ void kernel_tma_gmem_store_litmus(
    uint32_t* __restrict__ tiles,       // [NUM_PAIRS * WORDS], 128B aligned
    uint32_t* __restrict__ sig_prod,    // [NUM_PAIRS * 32] (128B stride)
    uint32_t* __restrict__ sig_ack,     // [NUM_PAIRS * 32] (128B stride)
    PairStats* __restrict__ stats,      // [NUM_PAIRS]
    uint32_t rounds) {
  constexpr uint32_t BYTES = WORDS * sizeof(uint32_t);
  constexpr bool SKIP_WAIT = (MODE == MODE_NEG_MISSING_WAIT_GROUP ||
                              MODE == MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE);
  constexpr bool SKIP_GLOBAL_FENCE = (MODE == MODE_NEG_MISSING_ASYNC_GLOBAL_FENCE ||
                                      MODE == MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE);
  __shared__ alignas(128) uint32_t smem_tile[WORDS];
  __shared__ uint32_t smem_status;
  __shared__ uint32_t smem_round_mismatches;

  const uint32_t pair_id = blockIdx.x >> 1;
  const bool is_producer = ((blockIdx.x & 1u) == 0u);
  const uint32_t tid = threadIdx.x;

  uint32_t* tile = tiles + static_cast<size_t>(pair_id) * WORDS;
  uint32_t* prod_sig = sig_prod + static_cast<size_t>(pair_id) * 32u;
  uint32_t* ack_sig = sig_ack + static_cast<size_t>(pair_id) * 32u;

  if (tid == 0) {
    if (is_producer) {
      stats[pair_id].prod_smid = get_smid();
    } else {
      stats[pair_id].cons_smid = get_smid();
    }
  }

  if (is_producer) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      if (r > 1) {
        if (tid == 0) {
          smem_status = spin_wait_sys_ge(ack_sig, r - 1) ? 1u : 0u;
          if constexpr (SKIP_WAIT) {
            // Drain previous round ONLY after consumer already checked & acked
            // so SMEM overwrite in round r does not confound the GMEM wait race.
            tma_wait_group_0();
          }
        }
        __syncthreads();
        if (smem_status == 0u) {
          if (tid == 0) atomicAdd(&stats[pair_id].timeouts, 1u);
          return;
        }
      }

      // 1. Generic-proxy writes to SMEM tile
      for (uint32_t i = tid; i < WORDS; i += CTA_THREADS) {
        smem_tile[i] = expected_word(pair_id, r, i);
      }

      // 2. Intra-CTA barrier + SMEM generic->async proxy fence
      __syncthreads();
      if constexpr (MODE != MODE_NEG_MISSING_ASYNC_SMEM_FENCE) {
        fence_proxy_async_shared_cta();
      }

      // 3. TMA bulk store SMEM -> GMEM + commit + wait_group + async.global fence
      if (tid == 0) {
        tma_bulk_store_s2g(tile, smem_tile, BYTES);
        tma_commit_group();
        if constexpr (!SKIP_WAIT) {
          tma_wait_group_0();
        }
        if constexpr (!SKIP_GLOBAL_FENCE) {
          fence_proxy_async_global();
        }
        if constexpr (MODE == MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE) {
          // Immediately publish .sys release with zero TMA wait or async.global fence
          st_rel_sys_u32(prod_sig, r);
        }
      }

      // 4. Intra-CTA settlement + .sys release signal
      if constexpr (MODE != MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE) {
        __syncthreads();
        if (tid == 0) {
          st_rel_sys_u32(prod_sig, r);
        }
      }
    }
    if constexpr (SKIP_WAIT) {
      if (tid == 0) tma_wait_group_0();
    }
  } else {
    uint64_t local_stale_words = 0;
    uint64_t local_stale_trials = 0;
    uint64_t local_completed = 0;

    for (uint32_t r = 1; r <= rounds; ++r) {
      if (tid == 0) {
        smem_status = spin_wait_sys_ge(prod_sig, r) ? 1u : 0u;
        smem_round_mismatches = 0u;
      }
      __syncthreads();
      if (smem_status == 0u) {
        if (tid == 0) atomicAdd(&stats[pair_id].timeouts, 1u);
        break;
      }

      uint32_t thread_bad = 0;
      for (uint32_t i = tid; i < WORDS; i += CTA_THREADS) {
        uint32_t got = ld_global_weak_u32(tile + i);
        uint32_t exp = expected_word(pair_id, r, i);
        if (got != exp) {
          thread_bad++;
        }
      }
      if (thread_bad > 0) {
        atomicAdd(&smem_round_mismatches, thread_bad);
      }
      __syncthreads();

      if (tid == 0) {
        if (smem_round_mismatches > 0) {
          local_stale_words += smem_round_mismatches;
          local_stale_trials += 1;
        }
        local_completed += 1;
        st_rel_sys_u32(ack_sig, r);
      }
    }

    if (tid == 0) {
      stats[pair_id].stale_words = local_stale_words;
      stats[pair_id].stale_trials = local_stale_trials;
      stats[pair_id].completed_trials = local_completed;
    }
  }
}

// Grace-Hopper NVLink-C2C Producer Kernel:
// TMA bulk store from GH200 SMEM -> coherent Grace-accessible memory + .sys release
__global__ void kernel_c2c_tma_producer(
    uint32_t* __restrict__ coherent_tile,
    uint32_t* __restrict__ sig_gpu_to_cpu,
    uint32_t* __restrict__ sig_cpu_to_gpu,
    uint32_t* __restrict__ d_timeouts,
    uint32_t rounds) {
  __shared__ alignas(128) uint32_t smem_tile[TILE_WORDS];
  __shared__ uint32_t smem_ok;
  const uint32_t tid = threadIdx.x;

  for (uint32_t r = 1; r <= rounds; ++r) {
    if (r > 1) {
      if (tid == 0) {
        smem_ok = spin_wait_sys_ge(sig_cpu_to_gpu, r - 1) ? 1u : 0u;
      }
      __syncthreads();
      if (smem_ok == 0u) {
        if (tid == 0) atomicAdd(d_timeouts, 1u);
        return;
      }
    }

    for (uint32_t i = tid; i < TILE_WORDS; i += CTA_THREADS) {
      smem_tile[i] = expected_word(99u, r, i);
    }

    __syncthreads();
    fence_proxy_async_shared_cta();

    if (tid == 0) {
      tma_bulk_store_s2g(coherent_tile, smem_tile, TILE_BYTES);
      tma_commit_group();
      tma_wait_group_0();
      fence_proxy_async_global();
    }

    __syncthreads();
    if (tid == 0) {
      st_rel_sys_u32(sig_gpu_to_cpu, r);
    }
  }
}

struct LitmusSummary {
  const char* name;
  uint32_t tile_words;
  uint64_t total_trials;
  uint64_t total_words;
  uint64_t stale_trials;
  uint64_t stale_words;
  uint32_t timeouts;
  uint32_t cross_sm_pairs;
  double elapsed_ms;
};

template <int MODE, uint32_t WORDS>
static LitmusSummary run_gpu_tma_litmus(const char* name,
                                        uint32_t* d_tiles,
                                        uint32_t* d_sig_prod,
                                        uint32_t* d_sig_ack,
                                        PairStats* d_stats) {
  CUDA_CHECK(cudaMemset(d_tiles, 0, sizeof(uint32_t) * NUM_PAIRS * WORDS));
  CUDA_CHECK(cudaMemset(d_sig_prod, 0, sizeof(uint32_t) * NUM_PAIRS * 32));
  CUDA_CHECK(cudaMemset(d_sig_ack, 0, sizeof(uint32_t) * NUM_PAIRS * 32));
  CUDA_CHECK(cudaMemset(d_stats, 0, sizeof(PairStats) * NUM_PAIRS));

  uint32_t rounds = GPU_ROUNDS;
  void* args[] = {&d_tiles, &d_sig_prod, &d_sig_ack, &d_stats, &rounds};

  auto t0 = std::chrono::steady_clock::now();
  CUDA_CHECK(cudaLaunchCooperativeKernel(
      reinterpret_cast<void*>(kernel_tma_gmem_store_litmus<MODE, WORDS>),
      dim3(NUM_PAIRS * 2), dim3(CTA_THREADS), args, 0, 0));
  CUDA_CHECK(cudaDeviceSynchronize());
  auto t1 = std::chrono::steady_clock::now();

  std::vector<PairStats> h_stats(NUM_PAIRS);
  CUDA_CHECK(cudaMemcpy(h_stats.data(), d_stats, sizeof(PairStats) * NUM_PAIRS,
                        cudaMemcpyDeviceToHost));

  LitmusSummary out{};
  out.name = name;
  out.tile_words = WORDS;
  out.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
  for (uint32_t p = 0; p < NUM_PAIRS; ++p) {
    out.total_trials += h_stats[p].completed_trials;
    out.total_words += h_stats[p].completed_trials * WORDS;
    out.stale_trials += h_stats[p].stale_trials;
    out.stale_words += h_stats[p].stale_words;
    out.timeouts += h_stats[p].timeouts;
    if (h_stats[p].prod_smid != h_stats[p].cons_smid) {
      out.cross_sm_pairs++;
    }
  }
  return out;
}

struct C2CSummary {
  const char* backing_mode;
  uint64_t completed_rounds;
  uint64_t total_words;
  uint64_t stale_rounds;
  uint64_t stale_words;
  uint32_t gpu_timeouts;
  uint32_t cpu_timeouts;
  double elapsed_ms;
  double us_per_round;
};

static C2CSummary run_c2c_tma_to_grace_cpu() {
  C2CSummary res{};
  res.backing_mode = "cudaMallocManaged_grace_preferred";

  uint32_t* tile = nullptr;
  uint32_t* sigs = nullptr; // [0] = gpu->cpu, [32] = cpu->gpu (128B separated)
  uint32_t* d_timeouts = nullptr;

  CUDA_CHECK(cudaMallocManaged(&tile, TILE_BYTES));
  CUDA_CHECK(cudaMallocManaged(&sigs, 64 * sizeof(uint32_t)));
  CUDA_CHECK(cudaMalloc(&d_timeouts, sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(d_timeouts, 0, sizeof(uint32_t)));

  // Hint preferred location on Grace CPU so physical pages reside in Grace LPDDR5X
  // and GH200 TMA stores traverse NVLink-C2C coherently.
  cudaMemAdvise(tile, TILE_BYTES, cudaMemAdviseSetPreferredLocation, cudaCpuDeviceId);
  cudaMemAdvise(sigs, 64 * sizeof(uint32_t), cudaMemAdviseSetPreferredLocation, cudaCpuDeviceId);

  std::memset(tile, 0, TILE_BYTES);
  std::memset(sigs, 0, 64 * sizeof(uint32_t));

  uint32_t* sig_gpu_to_cpu = sigs + 0;
  uint32_t* sig_cpu_to_gpu = sigs + 32;

  cudaStream_t stream;
  CUDA_CHECK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));

  auto t0 = std::chrono::steady_clock::now();
  kernel_c2c_tma_producer<<<1, CTA_THREADS, 0, stream>>>(
      tile, sig_gpu_to_cpu, sig_cpu_to_gpu, d_timeouts, C2C_ROUNDS);
  CUDA_CHECK(cudaGetLastError());

  // Grace ARM64 CPU consumer using C++20 std::atomic_ref::load(acquire) (ARM64 ldar)
  std::atomic_ref<uint32_t> rx_sig(*sig_gpu_to_cpu);
  std::atomic_ref<uint32_t> tx_ack(*sig_cpu_to_gpu);

  for (uint32_t r = 1; r <= C2C_ROUNDS; ++r) {
    auto spin_t0 = std::chrono::steady_clock::now();
    bool ok = false;
    while (true) {
      if (rx_sig.load(std::memory_order_acquire) >= r) {
        ok = true;
        break;
      }
      auto now = std::chrono::steady_clock::now();
      if (std::chrono::duration<double>(now - spin_t0).count() > 10.0) {
        break;
      }
    }
    if (!ok) {
      res.cpu_timeouts++;
      break;
    }

    uint64_t bad = 0;
    for (uint32_t i = 0; i < TILE_WORDS; ++i) {
      uint32_t got = tile[i];
      uint32_t exp = expected_word(99u, r, i);
      if (got != exp) {
        bad++;
      }
    }
    if (bad > 0) {
      res.stale_words += bad;
      res.stale_rounds++;
    }
    res.completed_rounds++;
    res.total_words += TILE_WORDS;

    tx_ack.store(r, std::memory_order_release);
  }

  CUDA_CHECK(cudaStreamSynchronize(stream));
  auto t1 = std::chrono::steady_clock::now();

  CUDA_CHECK(cudaMemcpy(&res.gpu_timeouts, d_timeouts, sizeof(uint32_t), cudaMemcpyDeviceToHost));
  res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
  res.us_per_round = (res.completed_rounds > 0)
                         ? (res.elapsed_ms * 1000.0 / static_cast<double>(res.completed_rounds))
                         : 0.0;

  CUDA_CHECK(cudaStreamDestroy(stream));
  CUDA_CHECK(cudaFree(d_timeouts));
  CUDA_CHECK(cudaFree(sigs));
  CUDA_CHECK(cudaFree(tile));
  return res;
}

static void print_litmus_json(const LitmusSummary& s, bool comma) {
  printf("    {\n");
  printf("      \"name\": \"%s\",\n", s.name);
  printf("      \"tile_bytes\": %u,\n", s.tile_words * (uint32_t)sizeof(uint32_t));
  printf("      \"tile_words\": %u,\n", s.tile_words);
  printf("      \"num_pairs\": %u,\n", NUM_PAIRS);
  printf("      \"cross_sm_pairs\": %u,\n", s.cross_sm_pairs);
  printf("      \"total_trials\": %llu,\n", (unsigned long long)s.total_trials);
  printf("      \"total_words\": %llu,\n", (unsigned long long)s.total_words);
  printf("      \"stale_trials\": %llu,\n", (unsigned long long)s.stale_trials);
  printf("      \"stale_words\": %llu,\n", (unsigned long long)s.stale_words);
  printf("      \"timeouts\": %u,\n", s.timeouts);
  printf("      \"elapsed_ms\": %.3f\n", s.elapsed_ms);
  printf("    }%s\n", comma ? "," : "");
}

int main() {
  CU_CHECK(cuInit(0));
  CUDA_CHECK(cudaSetDevice(0));

  CUdevice cu_dev = 0;
  CU_CHECK(cuDeviceGet(&cu_dev, 0));

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

  int driver_ver = 0, runtime_ver = 0;
  CUDA_CHECK(cudaDriverGetVersion(&driver_ver));
  CUDA_CHECK(cudaRuntimeGetVersion(&runtime_ver));

  int attr_multicast = 0;
  int attr_coop = 0;
  int attr_pageable = 0;
  int attr_concurrent_managed = 0;
  int attr_direct_managed_host = 0;
  int attr_host_native_atomic = 0;

  CU_CHECK(cuDeviceGetAttribute(&attr_multicast, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, cu_dev));
  CU_CHECK(cuDeviceGetAttribute(&attr_coop, CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH, cu_dev));
  CU_CHECK(cuDeviceGetAttribute(&attr_pageable, CU_DEVICE_ATTRIBUTE_PAGEABLE_MEMORY_ACCESS, cu_dev));
  CU_CHECK(cuDeviceGetAttribute(&attr_concurrent_managed, CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS, cu_dev));
  CU_CHECK(cuDeviceGetAttribute(&attr_direct_managed_host, CU_DEVICE_ATTRIBUTE_DIRECT_MANAGED_MEM_ACCESS_FROM_HOST, cu_dev));
  CU_CHECK(cuDeviceGetAttribute(&attr_host_native_atomic, CU_DEVICE_ATTRIBUTE_HOST_NATIVE_ATOMIC_SUPPORTED, cu_dev));

  uint32_t* d_tiles = nullptr;
  uint32_t* d_sig_prod = nullptr;
  uint32_t* d_sig_ack = nullptr;
  PairStats* d_stats = nullptr;

  CUDA_CHECK(cudaMalloc(&d_tiles, sizeof(uint32_t) * NUM_PAIRS * (TILE_WORDS * 4)));
  CUDA_CHECK(cudaMalloc(&d_sig_prod, sizeof(uint32_t) * NUM_PAIRS * 32));
  CUDA_CHECK(cudaMalloc(&d_sig_ack, sizeof(uint32_t) * NUM_PAIRS * 32));
  CUDA_CHECK(cudaMalloc(&d_stats, sizeof(PairStats) * NUM_PAIRS));

  LitmusSummary t_pass = run_gpu_tma_litmus<MODE_PASS, TILE_WORDS>(
      "tma_gmem_store_sys_pass", d_tiles, d_sig_prod, d_sig_ack, d_stats);
  LitmusSummary t_neg_wait = run_gpu_tma_litmus<MODE_NEG_MISSING_WAIT_GROUP, TILE_WORDS>(
      "neg_missing_tma_wait_group", d_tiles, d_sig_prod, d_sig_ack, d_stats);
  LitmusSummary t_neg_global_fence = run_gpu_tma_litmus<MODE_NEG_MISSING_ASYNC_GLOBAL_FENCE, TILE_WORDS>(
      "neg_missing_tma_proxy_fence_global", d_tiles, d_sig_prod, d_sig_ack, d_stats);
  LitmusSummary t_neg_smem_fence = run_gpu_tma_litmus<MODE_NEG_MISSING_ASYNC_SMEM_FENCE, TILE_WORDS>(
      "neg_missing_tma_proxy_fence_smem", d_tiles, d_sig_prod, d_sig_ack, d_stats);
  LitmusSummary t_neg_wait_and_fence_4k = run_gpu_tma_litmus<MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE, TILE_WORDS>(
      "neg_missing_tma_wait_and_global_fence_4k", d_tiles, d_sig_prod, d_sig_ack, d_stats);
  LitmusSummary t_neg_wait_and_fence_16k = run_gpu_tma_litmus<MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE, TILE_WORDS * 4>(
      "neg_missing_tma_wait_and_global_fence_16k", d_tiles, d_sig_prod, d_sig_ack, d_stats);

  C2CSummary t_c2c = run_c2c_tma_to_grace_cpu();

  CUDA_CHECK(cudaFree(d_stats));
  CUDA_CHECK(cudaFree(d_sig_ack));
  CUDA_CHECK(cudaFree(d_sig_prod));
  CUDA_CHECK(cudaFree(d_tiles));

  printf("{\n");
  printf("  \"gh200_capability_probe\": {\n");
  printf("    \"device_name\": \"%s\",\n", prop.name);
  printf("    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
  printf("    \"sm_count\": %d,\n", prop.multiProcessorCount);
  printf("    \"total_global_mem_bytes\": %llu,\n", (unsigned long long)prop.totalGlobalMem);
  printf("    \"l2_cache_bytes\": %d,\n", prop.l2CacheSize);
  printf("    \"cuda_driver_version\": %d,\n", driver_ver);
  printf("    \"cuda_runtime_version\": %d,\n", runtime_ver);
  printf("    \"CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED\": %d,\n", attr_multicast);
  printf("    \"CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH\": %d,\n", attr_coop);
  printf("    \"CU_DEVICE_ATTRIBUTE_PAGEABLE_MEMORY_ACCESS\": %d,\n", attr_pageable);
  printf("    \"CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS\": %d,\n", attr_concurrent_managed);
  printf("    \"CU_DEVICE_ATTRIBUTE_DIRECT_MANAGED_MEM_ACCESS_FROM_HOST\": %d,\n", attr_direct_managed_host);
  printf("    \"CU_DEVICE_ATTRIBUTE_HOST_NATIVE_ATOMIC_SUPPORTED\": %d\n", attr_host_native_atomic);
  printf("  },\n");
  printf("  \"tma_gmem_litmus\": [\n");
  print_litmus_json(t_pass, true);
  print_litmus_json(t_neg_wait, true);
  print_litmus_json(t_neg_global_fence, true);
  print_litmus_json(t_neg_smem_fence, true);
  print_litmus_json(t_neg_wait_and_fence_4k, true);
  print_litmus_json(t_neg_wait_and_fence_16k, false);
  printf("  ],\n");
  printf("  \"gh200_c2c_gpu_tma_to_grace_cpu_sys\": {\n");
  printf("    \"backing_mode\": \"%s\",\n", t_c2c.backing_mode);
  printf("    \"tile_bytes\": %u,\n", TILE_BYTES);
  printf("    \"tile_words\": %u,\n", TILE_WORDS);
  printf("    \"completed_rounds\": %llu,\n", (unsigned long long)t_c2c.completed_rounds);
  printf("    \"total_words\": %llu,\n", (unsigned long long)t_c2c.total_words);
  printf("    \"stale_rounds\": %llu,\n", (unsigned long long)t_c2c.stale_rounds);
  printf("    \"stale_words\": %llu,\n", (unsigned long long)t_c2c.stale_words);
  printf("    \"gpu_timeouts\": %u,\n", t_c2c.gpu_timeouts);
  printf("    \"cpu_timeouts\": %u,\n", t_c2c.cpu_timeouts);
  printf("    \"elapsed_ms\": %.3f,\n", t_c2c.elapsed_ms);
  printf("    \"us_per_round\": %.3f\n", t_c2c.us_per_round);
  printf("  }\n");
  printf("}\n");

  return 0;
}
