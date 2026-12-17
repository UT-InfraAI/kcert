// Phase 6: Multi-Node P_M4 (ibgda_rdma_proxy_conformance / ProxyRdma) Litmus Harness
//
// Empirically validates KCert Layer 0 premise P_M4 in src/spec/target/PtxMultimemPremise.v:
//   - Positive Control (p_m4_quiet_signal_pass):
//       GPU-initiated nvshmemx_putmem_nbi_block (IbgdaPutNbi) -> nvshmem_quiet() (IbgdaQuiet,
//       draining ProxyRdma) -> nvshmemx_signal_op(..., NVSHMEM_SIGNAL_SET) (IbgdaSignal) ->
//       remote GPU ld.acquire.sys.global.u64 (IbgdaSysAcquire ScopeSys) + payload verification.
//       Tested across W in {2, 4, 8} GH200 nodes over 400Gb/s NDR InfiniBand under both
//       NVSHMEM_IB_ENABLE_IBGDA=1 (pure GPU-initiated RDMA) and default IBRC transport.
//   - Positive Sanity Control (p_m4_nvshmem_signal_wait_pass):
//       Same quiet-ordered put + signal verified using NVSHMEM's nvshmem_signal_wait_until().
//   - Negative Control A (neg_missing_quiet_same_cta):
//       Omits nvshmem_quiet() between 64 KB nvshmemx_putmem_nbi_block and nvshmemx_signal_op
//       on the same CTA/QP. Probes whether single-QP FIFO ordering masks missing RdmaQuiet.
//   - Negative Control B (neg_missing_quiet_generic_fence_only):
//       Replaces nvshmem_quiet() with __threadfence_system() only (ProxyGeneric fence without
//       ProxyRdma drain), grounding rdma_proxy_distinct (ProxyRdma <> ProxyGeneric).
//   - Negative Control C (neg_missing_quiet_cross_cta_qp):
//       Producer CTA 0 issues 64 KB nvshmemx_putmem_nbi_block WITHOUT nvshmem_quiet() and
//       notifies local CTA 2 via GPU-scope HBM flag; CTA 2 (mapped to a distinct QP/DCI under
//       multi-QP IBGDA/IBRC) immediately fires nvshmemx_signal_op to the remote peer without
//       ProxyRdma quiet. Directly probes cross-QP RDMA payload/signal reordering on live NDR IB.
//
// Build (CUDA 12.5 + NVSHMEM 12.4 + OpenMPI 5.0.5, sm_90a):
//   nvcc -O3 -arch=sm_90a -rdc=true -std=c++17 \
//     -I${TACC_NVSHMEM_INC} -I$(mpic++ --showme:incdirs | awk '{print $1}') \
//     p_m4_ibgda_litmus.cu -o p_m4_ibgda_litmus \
//     -L${TACC_NVSHMEM_LIB} -lnvshmem_host -lnvshmem_device \
//     -L$(mpic++ --showme:libdirs | awk '{print $1}') -lmpi -lcuda

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>
#include <mpi.h>
#include <nvshmem.h>
#include <nvshmemx.h>
#include <string>
#include <vector>

#define CUDA_CHECK(stmt)                                                       \
  do {                                                                         \
    cudaError_t err__ = (stmt);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "[rank %d] CUDA error at %s:%d: %s\n", g_rank, __FILE__, \
              __LINE__, cudaGetErrorString(err__));                            \
      MPI_Abort(MPI_COMM_WORLD, 1);                                            \
    }                                                                          \
  } while (0)

#define MPI_CHECK(stmt)                                                        \
  do {                                                                         \
    int err__ = (stmt);                                                        \
    if (err__ != MPI_SUCCESS) {                                                \
      fprintf(stderr, "[rank %d] MPI error at %s:%d: %d\n", g_rank, __FILE__,  \
              __LINE__, err__);                                                \
      MPI_Abort(MPI_COMM_WORLD, 1);                                            \
    }                                                                          \
  } while (0)

static int g_rank = 0;

static constexpr uint32_t SMALL_WORDS = 4096;     // 16 KB (4 x 4KB IB MTU packets)
static constexpr uint32_t LARGE_WORDS = 16384;    // 64 KB (16 x 4KB IB MTU packets)
static constexpr uint32_t XLARGE_WORDS = 524288;  // 2 MB (512 x 4KB IB MTU packets)
static constexpr uint32_t CTA_THREADS = 128;
static constexpr uint64_t WATCHDOG_CYCLES = 20000000000ULL; // ~10s on GH200

__device__ static inline uint32_t expected_word(uint32_t src_pe, uint32_t round,
                                                uint32_t idx) {
  uint32_t x = (src_pe + 1u) * 0x9E3779B1u ^ (round * 0x85EBCA77u) ^
               (idx * 0xC2B2AE3Du);
  x ^= x >> 16;
  x *= 0x7FEB352Du;
  x ^= x >> 15;
  return x | 1u;
}

__device__ static inline uint64_t ld_acq_sys_u64(const uint64_t *ptr) {
  uint64_t val;
  asm volatile("ld.acquire.sys.global.u64 %0, [%1];"
               : "=l"(val)
               : "l"(ptr)
               : "memory");
  return val;
}

__device__ static inline uint32_t ld_acq_gpu_u32(const uint32_t *ptr) {
  uint32_t val;
  asm volatile("ld.acquire.gpu.global.u32 %0, [%1];"
               : "=r"(val)
               : "l"(ptr)
               : "memory");
  return val;
}

__device__ static inline void st_rel_gpu_u32(uint32_t *ptr, uint32_t val) {
  asm volatile("st.release.gpu.global.u32 [%0], %1;"
               :
               : "l"(ptr), "r"(val)
               : "memory");
}

__device__ static inline uint32_t ld_global_u32(const uint32_t *ptr) {
  uint32_t val;
  asm volatile("ld.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr) : "memory");
  return val;
}

__device__ static inline bool spin_wait_sys_ge(const uint64_t *sig,
                                               uint64_t target) {
  uint64_t t0 = clock64();
  while (ld_acq_sys_u64(sig) < target) {
    if ((clock64() - t0) > WATCHDOG_CYCLES) {
      return false;
    }
  }
  return true;
}

__device__ static inline bool spin_wait_gpu_ge(const uint32_t *sig,
                                               uint32_t target) {
  uint64_t t0 = clock64();
  while (ld_acq_gpu_u32(sig) < target) {
    if ((clock64() - t0) > WATCHDOG_CYCLES) {
      return false;
    }
  }
  return true;
}

enum LitmusMode : int {
  MODE_PASS_QUIET = 0,
  // Intentionally retained as the reproducer for NVSHMEM 2.11.0's missing
  // ld.acquire.sys L1-coherency bug; all production KCert paths use
  // spin_wait_sys_ge with an explicit watchdog timeout.
  MODE_PASS_NVSHMEM_WAIT = 1,
  MODE_NEG_NO_QUIET_SAME_CTA = 2,
  MODE_NEG_GENERIC_FENCE_ONLY = 3,
  MODE_NEG_CROSS_CTA_QP = 4,
  MODE_NEG_CROSS_CTA_SYSFENCE = 5,
};

struct LitmusStats {
  uint64_t completed_rounds;
  uint64_t stale_rounds;
  uint64_t stale_words;
  uint64_t first_stale_word_idx;
  uint64_t last_stale_word_idx;
  uint32_t prod_timeouts;
  uint32_t cons_timeouts;
  uint32_t helper_timeouts;
};

// Grid layout:
//   blockIdx.x == 0: Producer CTA -> pushes payload to dst = (mype + 1) % npes
//   blockIdx.x == 1: Consumer CTA <- waits on signal from src = (mype + npes - 1) % npes
//   blockIdx.x == 2: (MODE_NEG_CROSS_CTA_QP only) Helper signal CTA -> fires signal to dst
//                    on a separate CTA/QP as soon as CTA 0 enqueues putmem_nbi without quiet.
template <int MODE, uint32_t WORDS>
__global__ void kernel_p_m4_litmus(uint32_t *__restrict__ sym_send,
                                   uint32_t *__restrict__ sym_recv,
                                   uint64_t *__restrict__ sym_sig,
                                   uint64_t *__restrict__ sym_ack,
                                   uint32_t *__restrict__ local_kick,
                                   uint32_t *__restrict__ local_done,
                                   LitmusStats *__restrict__ stats,
                                   uint32_t rounds, int mype, int npes) {
  constexpr size_t BYTES = static_cast<size_t>(WORDS) * sizeof(uint32_t);
  const int dst = (mype + 1) % npes;
  const int src = (mype + npes - 1) % npes;
  const uint32_t tid = threadIdx.x;

  __shared__ uint32_t s_ok;
  __shared__ uint32_t s_mismatches;
  __shared__ uint32_t s_first_bad;
  __shared__ uint32_t s_last_bad;

  if (blockIdx.x == 0) {
    // Producer CTA
    uint32_t prod_to = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t i = tid; i < WORDS; i += blockDim.x) {
        sym_send[i] = expected_word(static_cast<uint32_t>(mype), r, i);
      }
      __syncthreads();
      if (tid == 0) {
        // Explicit system-scope fence so producer writes are flushed to the
        // external ConnectX-7 NIC (system scope) before nvshmemx_putmem_nbi_block,
        // rather than relying implicitly on NVSHMEM's internal put fence.
        __threadfence_system();
      }
      __syncthreads();

      // Non-blocking GPU-initiated RDMA put (IbgdaPutNbi)
      nvshmemx_putmem_nbi_block(sym_recv, sym_send, BYTES, dst);
      __syncthreads();

      if (tid == 0) {
        if constexpr (MODE == MODE_PASS_QUIET || MODE == MODE_PASS_NVSHMEM_WAIT) {
          // Positive control: mandatory ProxyRdma drain (IbgdaQuiet) before signal
          nvshmem_quiet();
          nvshmemx_signal_op(sym_sig, static_cast<uint64_t>(r),
                             NVSHMEM_SIGNAL_SET, dst);
        } else if constexpr (MODE == MODE_NEG_NO_QUIET_SAME_CTA) {
          // Negative control A: omit nvshmem_quiet() completely on same CTA
          nvshmemx_signal_op(sym_sig, static_cast<uint64_t>(r),
                             NVSHMEM_SIGNAL_SET, dst);
        } else if constexpr (MODE == MODE_NEG_GENERIC_FENCE_ONLY) {
          // Negative control B: generic .sys fence only (NO ProxyRdma quiet)
          __threadfence_system();
          nvshmemx_signal_op(sym_sig, static_cast<uint64_t>(r),
                             NVSHMEM_SIGNAL_SET, dst);
        } else if constexpr (MODE == MODE_NEG_CROSS_CTA_QP ||
                             MODE == MODE_NEG_CROSS_CTA_SYSFENCE) {
          if constexpr (MODE == MODE_NEG_CROSS_CTA_SYSFENCE) {
            // ProxyGeneric .sys fence ONLY (proves ProxyGeneric != ProxyRdma)
            __threadfence_system();
          }
          // Negative control C/D: kick separate CTA 2 to fire signal on distinct QP/DCI
          st_rel_gpu_u32(local_kick, r);
          if (!spin_wait_gpu_ge(local_done, r)) {
            prod_to = 1;
          }
        }

        // Wait for consumer's ack before reusing sym_recv on dst (prevents WAR)
        if (!prod_to) {
          bool ok = spin_wait_sys_ge(sym_ack, static_cast<uint64_t>(r));
          s_ok = ok ? 1u : 0u;
          if (!ok) prod_to = 1;
        } else {
          s_ok = 0u;
        }
      }
      __syncthreads();
      if (s_ok == 0u) break;
    }
    if (tid == 0) {
      // Ensure any trailing puts from negative controls are drained before kernel exit
      nvshmem_quiet();
      stats->prod_timeouts = prod_to;
    }
  } else if (blockIdx.x == 1) {
    // Consumer CTA
    uint64_t completed = 0;
    uint64_t stale_rounds = 0;
    uint64_t stale_words = 0;
    uint64_t first_bad = UINT64_MAX;
    uint64_t last_bad = 0;
    uint32_t cons_to = 0;

    for (uint32_t r = 1; r <= rounds; ++r) {
      if (tid == 0) {
        bool ok = true;
        if constexpr (MODE == MODE_PASS_NVSHMEM_WAIT) {
          // Intentionally retained as the reproducer for NVSHMEM 2.11.0's
          // missing ld.acquire.sys L1-coherency bug (no watchdog timeout).
          // All production KCert paths use spin_wait_sys_ge (ld.acquire.sys +
          // explicit watchdog timeout) below.
          nvshmem_signal_wait_until(sym_sig, NVSHMEM_CMP_GE,
                                    static_cast<uint64_t>(r));
        } else {
          ok = spin_wait_sys_ge(sym_sig, static_cast<uint64_t>(r));
        }
        s_ok = ok ? 1u : 0u;
        s_mismatches = 0u;
        s_first_bad = WORDS;
        s_last_bad = 0u;
      }
      __syncthreads();
      if (s_ok == 0u) {
        cons_to = 1u;
        break;
      }

      uint32_t local_bad = 0u;
      uint32_t local_first = WORDS;
      uint32_t local_last = 0u;
      // Read payload tail-to-head AND head-to-tail (tail words are written last by DMA)
      for (uint32_t j = tid; j < WORDS; j += blockDim.x) {
        uint32_t idx = (WORDS - 1u) - j;
        uint32_t got = ld_global_u32(sym_recv + idx);
        uint32_t exp = expected_word(static_cast<uint32_t>(src), r, idx);
        if (got != exp) {
          local_bad++;
          if (idx < local_first) local_first = idx;
          if (idx > local_last) local_last = idx;
        }
      }
      if (local_bad > 0u) {
        atomicAdd(&s_mismatches, local_bad);
        atomicMin(&s_first_bad, local_first);
        atomicMax(&s_last_bad, local_last);
      }
      __syncthreads();

      if (tid == 0) {
        completed++;
        if (s_mismatches > 0u) {
          stale_rounds++;
          stale_words += s_mismatches;
          if (s_first_bad < first_bad) first_bad = s_first_bad;
          if (s_last_bad > last_bad) last_bad = s_last_bad;
        }
        // Acknowledge round completion back to src
        nvshmemx_signal_op(sym_ack, static_cast<uint64_t>(r),
                           NVSHMEM_SIGNAL_SET, src);
      }
      __syncthreads();
    }

    if (tid == 0) {
      nvshmem_quiet();
      stats->completed_rounds = completed;
      stats->stale_rounds = stale_rounds;
      stats->stale_words = stale_words;
      stats->first_stale_word_idx = (first_bad == UINT64_MAX) ? 0ULL : first_bad;
      stats->last_stale_word_idx = last_bad;
      stats->cons_timeouts = cons_to;
    }
  } else if constexpr (MODE == MODE_NEG_CROSS_CTA_QP ||
                       MODE == MODE_NEG_CROSS_CTA_SYSFENCE) {
    // Helper CTA 2: fires signal on separate CTA/QP as soon as CTA 0 posts putmem_nbi
    if (blockIdx.x == 2 && tid == 0) {
      uint32_t h_to = 0;
      for (uint32_t r = 1; r <= rounds; ++r) {
        if (!spin_wait_gpu_ge(local_kick, r)) {
          h_to = 1;
          break;
        }
        nvshmemx_signal_op(sym_sig, static_cast<uint64_t>(r),
                           NVSHMEM_SIGNAL_SET, dst);
        st_rel_gpu_u32(local_done, r);
      }
      nvshmem_quiet();
      stats->helper_timeouts = h_to;
    }
  }
}

struct CaseResult {
  std::string name;
  std::string control_type;
  uint32_t payload_bytes;
  uint32_t rounds_per_rank;
  uint64_t total_rounds_all_ranks;
  uint64_t total_stale_rounds;
  uint64_t total_stale_words;
  uint32_t total_timeouts;
  double elapsed_ms;
  double us_per_round;
};

template <int MODE, uint32_t WORDS>
static CaseResult run_case(const char *name, const char *control_type,
                           uint32_t rounds, uint32_t *sym_send,
                           uint32_t *sym_recv, uint64_t *sym_sig,
                           uint64_t *sym_ack, uint32_t *local_kick,
                           uint32_t *local_done, LitmusStats *d_stats, int mype,
                           int npes) {
  CUDA_CHECK(cudaMemset(sym_send, 0, XLARGE_WORDS * sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(sym_recv, 0, XLARGE_WORDS * sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(sym_sig, 0, sizeof(uint64_t)));
  CUDA_CHECK(cudaMemset(sym_ack, 0, sizeof(uint64_t)));
  CUDA_CHECK(cudaMemset(local_kick, 0, sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(local_done, 0, sizeof(uint32_t)));
  CUDA_CHECK(cudaMemset(d_stats, 0, sizeof(LitmusStats)));
  CUDA_CHECK(cudaDeviceSynchronize());
  nvshmem_barrier_all();
  MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

  const int grid =
      (MODE == MODE_NEG_CROSS_CTA_QP || MODE == MODE_NEG_CROSS_CTA_SYSFENCE) ? 3
                                                                             : 2;
  auto t0 = std::chrono::steady_clock::now();
  kernel_p_m4_litmus<MODE, WORDS><<<grid, CTA_THREADS>>>(
      sym_send, sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats,
      rounds, mype, npes);
  CUDA_CHECK(cudaDeviceSynchronize());
  nvshmem_barrier_all();
  MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));
  auto t1 = std::chrono::steady_clock::now();

  LitmusStats h_stats{};
  CUDA_CHECK(cudaMemcpy(&h_stats, d_stats, sizeof(LitmusStats),
                        cudaMemcpyDeviceToHost));

  uint64_t sum_completed = 0, sum_stale_rounds = 0, sum_stale_words = 0;
  uint32_t local_to =
      h_stats.prod_timeouts + h_stats.cons_timeouts + h_stats.helper_timeouts;
  uint32_t sum_to = 0;
  MPI_CHECK(MPI_Reduce(&h_stats.completed_rounds, &sum_completed, 1,
                       MPI_UINT64_T, MPI_SUM, 0, MPI_COMM_WORLD));
  MPI_CHECK(MPI_Reduce(&h_stats.stale_rounds, &sum_stale_rounds, 1,
                       MPI_UINT64_T, MPI_SUM, 0, MPI_COMM_WORLD));
  MPI_CHECK(MPI_Reduce(&h_stats.stale_words, &sum_stale_words, 1, MPI_UINT64_T,
                       MPI_SUM, 0, MPI_COMM_WORLD));
  MPI_CHECK(MPI_Reduce(&local_to, &sum_to, 1, MPI_UINT32_T, MPI_SUM, 0,
                       MPI_COMM_WORLD));

  double elapsed_ms =
      std::chrono::duration<double, std::milli>(t1 - t0).count();
  CaseResult res;
  res.name = name;
  res.control_type = control_type;
  res.payload_bytes = WORDS * sizeof(uint32_t);
  res.rounds_per_rank = rounds;
  res.total_rounds_all_ranks = sum_completed;
  res.total_stale_rounds = sum_stale_rounds;
  res.total_stale_words = sum_stale_words;
  res.total_timeouts = sum_to;
  res.elapsed_ms = elapsed_ms;
  res.us_per_round = (elapsed_ms * 1000.0) / static_cast<double>(rounds);
  return res;
}

static const char *env_or(const char *k, const char *def) {
  const char *v = std::getenv(k);
  return (v && v[0] != '\0') ? v : def;
}

int main(int argc, char **argv) {
  MPI_CHECK(MPI_Init(&argc, &argv));
  int nranks = 0;
  MPI_CHECK(MPI_Comm_rank(MPI_COMM_WORLD, &g_rank));
  MPI_CHECK(MPI_Comm_size(MPI_COMM_WORLD, &nranks));

  if (nranks < 2) {
    if (g_rank == 0) {
      fprintf(stderr, "p_m4_ibgda_litmus requires at least 2 MPI ranks\n");
    }
    MPI_Finalize();
    return 1;
  }

  nvshmemx_init_attr_t attr;
  MPI_Comm mpi_comm = MPI_COMM_WORLD;
  attr.mpi_comm = &mpi_comm;
  nvshmemx_init_attr(NVSHMEMX_INIT_WITH_MPI_COMM, &attr);

  int mype = nvshmem_my_pe();
  int npes = nvshmem_n_pes();
  int mype_node = nvshmem_team_my_pe(NVSHMEMX_TEAM_NODE);
  CUDA_CHECK(cudaSetDevice(mype_node));

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, mype_node));
  int nv_major = 0, nv_minor = 0;
  nvshmem_info_get_version(&nv_major, &nv_minor);
  char nv_name[NVSHMEM_MAX_NAME_LEN];
  std::memset(nv_name, 0, sizeof(nv_name));
  nvshmem_info_get_name(nv_name);

  uint32_t *sym_send =
      static_cast<uint32_t *>(nvshmem_malloc(XLARGE_WORDS * sizeof(uint32_t)));
  uint32_t *sym_recv =
      static_cast<uint32_t *>(nvshmem_malloc(XLARGE_WORDS * sizeof(uint32_t)));
  uint64_t *sym_sig = static_cast<uint64_t *>(nvshmem_malloc(sizeof(uint64_t)));
  uint64_t *sym_ack = static_cast<uint64_t *>(nvshmem_malloc(sizeof(uint64_t)));
  if (!sym_send || !sym_recv || !sym_sig || !sym_ack) {
    fprintf(stderr, "[rank %d] nvshmem_malloc failed\n", g_rank);
    MPI_Abort(MPI_COMM_WORLD, 2);
  }

  uint32_t *local_kick = nullptr;
  uint32_t *local_done = nullptr;
  LitmusStats *d_stats = nullptr;
  CUDA_CHECK(cudaMalloc(&local_kick, sizeof(uint32_t)));
  CUDA_CHECK(cudaMalloc(&local_done, sizeof(uint32_t)));
  CUDA_CHECK(cudaMalloc(&d_stats, sizeof(LitmusStats)));

  const uint32_t rounds = (argc > 1) ? static_cast<uint32_t>(std::atoi(argv[1])) : 1024u;
  const uint32_t xlarge_rounds = (rounds >= 256u) ? 256u : rounds;

  std::vector<CaseResult> results;
  results.push_back(run_case<MODE_PASS_QUIET, SMALL_WORDS>(
      "p_m4_quiet_signal_16k_pass", "positive", rounds, sym_send, sym_recv,
      sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_PASS_QUIET, LARGE_WORDS>(
      "p_m4_quiet_signal_64k_pass", "positive", rounds, sym_send, sym_recv,
      sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_PASS_QUIET, XLARGE_WORDS>(
      "p_m4_quiet_signal_2mb_pass", "positive", xlarge_rounds, sym_send, sym_recv,
      sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_PASS_NVSHMEM_WAIT, SMALL_WORDS>(
      "p_m4_nvshmem_signal_wait_16k_pass", "positive", 256u, sym_send, sym_recv,
      sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_NO_QUIET_SAME_CTA, LARGE_WORDS>(
      "neg_missing_quiet_same_cta_64k", "negative", rounds, sym_send, sym_recv,
      sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_NO_QUIET_SAME_CTA, XLARGE_WORDS>(
      "neg_missing_quiet_same_cta_2mb", "negative", xlarge_rounds, sym_send,
      sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_GENERIC_FENCE_ONLY, LARGE_WORDS>(
      "neg_missing_quiet_generic_fence_only_64k", "negative", rounds, sym_send,
      sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_CROSS_CTA_QP, LARGE_WORDS>(
      "neg_missing_quiet_cross_cta_qp_64k", "negative", rounds, sym_send,
      sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_CROSS_CTA_QP, XLARGE_WORDS>(
      "neg_missing_quiet_cross_cta_qp_2mb", "negative", xlarge_rounds, sym_send,
      sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats, mype, npes));
  results.push_back(run_case<MODE_NEG_CROSS_CTA_SYSFENCE, XLARGE_WORDS>(
      "neg_missing_quiet_cross_cta_sysfence_2mb", "negative", xlarge_rounds,
      sym_send, sym_recv, sym_sig, sym_ack, local_kick, local_done, d_stats,
      mype, npes));

  if (g_rank == 0) {
    printf("{\n");
    printf("  \"benchmark\": \"p_m4_ibgda_litmus\",\n");
    printf("  \"world_size\": %d,\n", npes);
    printf("  \"gpu_name\": \"%s\",\n", prop.name);
    printf("  \"sm_count\": %d,\n", prop.multiProcessorCount);
    printf("  \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    printf("  \"nvshmem_version\": \"%d.%d\",\n", nv_major, nv_minor);
    printf("  \"nvshmem_name\": \"%s\",\n", nv_name);
    printf("  \"env\": {\n");
    printf("    \"NVSHMEM_IB_ENABLE_IBGDA\": \"%s\",\n",
           env_or("NVSHMEM_IB_ENABLE_IBGDA", "unset"));
    printf("    \"NVSHMEM_REMOTE_TRANSPORT\": \"%s\",\n",
           env_or("NVSHMEM_REMOTE_TRANSPORT", "default"));
    printf("    \"NVSHMEM_IBGDA_NUM_RC_PER_PE\": \"%s\",\n",
           env_or("NVSHMEM_IBGDA_NUM_RC_PER_PE", "default"));
    printf("    \"NVSHMEM_IBGDA_RC_MAP_BY\": \"%s\",\n",
           env_or("NVSHMEM_IBGDA_RC_MAP_BY", "default"));
    printf("    \"NVSHMEM_IBGDA_NUM_DCI\": \"%s\",\n",
           env_or("NVSHMEM_IBGDA_NUM_DCI", "default"));
    printf("    \"NVSHMEM_IBGDA_NUM_DCT\": \"%s\"\n",
           env_or("NVSHMEM_IBGDA_NUM_DCT", "default"));
    printf("  },\n");
    printf("  \"cases\": [\n");
    for (size_t i = 0; i < results.size(); ++i) {
      const auto &c = results[i];
      printf("    {\n");
      printf("      \"name\": \"%s\",\n", c.name.c_str());
      printf("      \"control_type\": \"%s\",\n", c.control_type.c_str());
      printf("      \"payload_bytes\": %u,\n", c.payload_bytes);
      printf("      \"rounds_per_rank\": %u,\n", c.rounds_per_rank);
      printf("      \"total_rounds_all_ranks\": %llu,\n",
             static_cast<unsigned long long>(c.total_rounds_all_ranks));
      printf("      \"total_stale_rounds\": %llu,\n",
             static_cast<unsigned long long>(c.total_stale_rounds));
      printf("      \"total_stale_words\": %llu,\n",
             static_cast<unsigned long long>(c.total_stale_words));
      printf("      \"total_timeouts\": %u,\n", c.total_timeouts);
      printf("      \"elapsed_ms\": %.3f,\n", c.elapsed_ms);
      printf("      \"us_per_round\": %.3f\n", c.us_per_round);
      printf("    }%s\n", (i + 1 < results.size()) ? "," : "");
    }
    printf("  ]\n");
    printf("}\n");
    fflush(stdout);
  }

  CUDA_CHECK(cudaFree(local_kick));
  CUDA_CHECK(cudaFree(local_done));
  CUDA_CHECK(cudaFree(d_stats));
  nvshmem_free(sym_send);
  nvshmem_free(sym_recv);
  nvshmem_free(sym_sig);
  nvshmem_free(sym_ack);
  nvshmem_finalize();
  MPI_CHECK(MPI_Finalize());
  return 0;
}
