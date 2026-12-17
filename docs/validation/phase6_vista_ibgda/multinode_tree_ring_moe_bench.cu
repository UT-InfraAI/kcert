// Phase 6: 2/4/8-GPU GH200 Multi-Node NVSHMEM vs NCCL 12.4 Scaling Benchmark
//
// Implements KCert's verified Layer 1 collective protocols directly on NVSHMEM
// GPU-initiated RDMA primitives (putmem_nbi + nvshmem_quiet + signal_op + .sys acquire)
// and compares latency, bus bandwidth, and numerical accuracy head-to-head against
// NCCL 12.4 across W in {2, 4, 8} GH200 nodes over 400Gb/s NDR InfiniBand:
//   1. Hypercube Tree AllReduce (TreeCollectiveProtocol.v):
//        W = 2^k, k = log2(W) rounds, peer = g ^ (1 << s), 4KB / 64KB / 1MB / 16MB f32.
//   2. Push Ring AllGather (RingCollectiveProtocol.v):
//        W - 1 ring push rounds, next = (g + 1) % W, 64KB / 1MB / 16MB f32.
//   3. MoE Expert-Parallel All-to-All (MoEAllToAllProtocol.v):
//        Variable-length skewed token dispatch with monotonic prefix-sum disjoint
//        destination offsets (moe_alltoall_disjoint_slices), H = 4096 f32,
//        avg 4 / 16 / 64 tokens per expert per rank vs ncclGroupStart/Send/Recv.
//
// Build (CUDA 12.5 + NVSHMEM 12.4 + NCCL 12.4 + OpenMPI 5.0.5, sm_90a):
//   nvcc -O3 -arch=sm_90a -rdc=true -std=c++17 \
//     -I${TACC_NVSHMEM_INC} -I${TACC_NCCL_INC} \
//     -I$(mpic++ --showme:incdirs | awk '{print $1}') \
//     multinode_tree_ring_moe_bench.cu -o multinode_tree_ring_moe_bench \
//     -L${TACC_NVSHMEM_LIB} -lnvshmem_host -lnvshmem_device \
//     -L${TACC_NCCL_LIB} -lnccl \
//     -L$(mpic++ --showme:libdirs | awk '{print $1}') -lmpi -lcuda

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>
#include <mpi.h>
#include <nccl.h>
#include <nvshmem.h>
#include <nvshmemx.h>
#include <string>
#include <vector>

static int g_rank = 0;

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

#define NCCL_CHECK(stmt)                                                       \
  do {                                                                         \
    ncclResult_t err__ = (stmt);                                               \
    if (err__ != ncclSuccess) {                                                \
      fprintf(stderr, "[rank %d] NCCL error at %s:%d: %s\n", g_rank, __FILE__, \
              __LINE__, ncclGetErrorString(err__));                            \
      MPI_Abort(MPI_COMM_WORLD, 1);                                            \
    }                                                                          \
  } while (0)

static constexpr int MAX_W = 16;
static constexpr int MAX_K = 4;       // supports up to W = 16
static constexpr int MAX_CTAS = 16;
static constexpr int CTA_THREADS = 256;
static constexpr size_t MAX_ELEMS = 4 * 1024 * 1024; // 16 MB in float32

__device__ static inline uint64_t ld_acq_sys_u64(const uint64_t *ptr) {
  uint64_t val;
  asm volatile("ld.acquire.sys.global.u64 %0, [%1];"
               : "=l"(val)
               : "l"(ptr)
               : "memory");
  return val;
}

__device__ static inline void st_rel_sys_u64(uint64_t *ptr, uint64_t val) {
  asm volatile("st.release.sys.global.u64 [%0], %1;"
               :
               : "l"(ptr), "l"(val)
               : "memory");
}

__device__ static inline void spin_wait_sys_ge(const uint64_t *sig,
                                               uint64_t target) {
  while (ld_acq_sys_u64(sig) < target) {
  }
}

// ============================================================================
// 1. Hypercube Tree AllReduce (TreeCollectiveProtocol.v)
//    - 2 banks (iter & 1) guarantee zero cross-iteration WAR races by hypercube
//      causal transitivity without host barriers.
//    - Per-round receive slots sym_recv[bank][round] eliminate cross-round WAR.
// ============================================================================
__global__ void kernel_tree_allreduce(
    const float *__restrict__ src_in,
    float *__restrict__ sym_work,      // [2 * MAX_ELEMS] (ping-pong per call)
    float *__restrict__ sym_recv,      // [2 * MAX_K * MAX_ELEMS]
    float *__restrict__ dst_out,
    uint64_t *__restrict__ sym_sig,    // [2 * MAX_K * MAX_CTAS]
    size_t n_elems, int mype, int k_rounds, int bank, uint64_t epoch) {
  const int cta = blockIdx.x;
  const int nctas = gridDim.x;
  const int tid = threadIdx.x;

  const size_t chunk = (n_elems + nctas - 1) / nctas;
  const size_t start = static_cast<size_t>(cta) * chunk;
  const size_t end = (start + chunk < n_elems) ? (start + chunk) : n_elems;
  if (start >= end) return;
  const size_t count = end - start;
  const size_t bytes = count * sizeof(float);

  float *work0 = sym_work;
  float *work1 = sym_work + MAX_ELEMS;

  // Phase 0: stage initial local input into slot[0]
  for (size_t i = start + tid; i < end; i += blockDim.x) {
    work0[i] = src_in[i];
  }
  __syncthreads();
  // Explicit system-scope fence so producer writes are flushed to the external
  // ConnectX-7 NIC (system scope) before nvshmemx_putmem_nbi_block.
  if (tid == 0) __threadfence_system();
  __syncthreads();

  for (int s = 0; s < k_rounds; ++s) {
    const int peer = mype ^ (1 << s);
    float *cur = (s & 1) ? work1 : work0;
    float *nxt = (s & 1) ? work0 : work1;
    float *recv_slot =
        sym_recv + (static_cast<size_t>(bank) * MAX_K + s) * MAX_ELEMS;
    uint64_t *sig_slot = sym_sig + (bank * MAX_K + s) * MAX_CTAS + cta;

    // Push our subcube slice to hypercube neighbor's disjoint round receive slot
    nvshmemx_putmem_nbi_block(recv_slot + start, cur + start, bytes, peer);
    __syncthreads();
    if (tid == 0) {
      // Mandatory P_M4 ProxyRdma drain before signaling peer
      nvshmem_quiet();
      nvshmemx_signal_op(sig_slot, epoch, NVSHMEM_SIGNAL_SET, peer);
      // .sys acquire wait for neighbor's slice
      spin_wait_sys_ge(sig_slot, epoch);
    }
    __syncthreads();

    // Elementwise sum into next round's slot (or final output on last round)
    float *out_ptr = (s + 1 == k_rounds) ? dst_out : nxt;
    for (size_t i = start + tid; i < end; i += blockDim.x) {
      out_ptr[i] = cur[i] + recv_slot[i];
    }
    __syncthreads();
    // Explicit system-scope fence so reduced writes are flushed to the external
    // ConnectX-7 NIC (system scope) before the next round's nvshmemx_putmem_nbi_block.
    if (tid == 0 && (s + 1 < k_rounds)) __threadfence_system();
    __syncthreads();
  }
}

// ============================================================================
// 2. Push Ring AllGather (RingCollectiveProtocol.v)
//    - Each rank owns shard_elems = total_elems / W.
//    - Step 0..W-2: push shard src = (g + W - step) % W to next = (g + 1) % W
//      at slot src, quiet, signal next, acquire prev.
// ============================================================================
__global__ void kernel_ring_allgather(
    const float *__restrict__ src_shard,
    float *__restrict__ sym_buf,       // [2 * MAX_ELEMS]
    float *__restrict__ dst_out,
    uint64_t *__restrict__ sym_sig,    // [2 * MAX_W * MAX_CTAS]
    size_t shard_elems, int mype, int npes, int bank, uint64_t epoch) {
  const int cta = blockIdx.x;
  const int nctas = gridDim.x;
  const int tid = threadIdx.x;

  const size_t chunk = (shard_elems + nctas - 1) / nctas;
  const size_t start = static_cast<size_t>(cta) * chunk;
  const size_t end =
      (start + chunk < shard_elems) ? (start + chunk) : shard_elems;
  if (start >= end) return;
  const size_t count = end - start;
  const size_t bytes = count * sizeof(float);

  float *buf = sym_buf + static_cast<size_t>(bank) * MAX_ELEMS;
  const int next = (mype + 1) % npes;

  // Phase 0: copy own shard into slot[mype]
  float *my_slot = buf + static_cast<size_t>(mype) * shard_elems;
  for (size_t i = start + tid; i < end; i += blockDim.x) {
    my_slot[i] = src_shard[i];
  }
  __syncthreads();
  // Explicit system-scope fence so producer writes are flushed to the external
  // ConnectX-7 NIC (system scope) before nvshmemx_putmem_nbi_block.
  if (tid == 0) __threadfence_system();
  __syncthreads();

  for (int step = 0; step < npes - 1; ++step) {
    const int src_shard_id = (mype + npes - step) % npes;
    float *slot = buf + static_cast<size_t>(src_shard_id) * shard_elems;
    uint64_t *sig_slot = sym_sig + (bank * MAX_W + step) * MAX_CTAS + cta;

    nvshmemx_putmem_nbi_block(slot + start, slot + start, bytes, next);
    __syncthreads();
    if (tid == 0) {
      nvshmem_quiet();
      nvshmemx_signal_op(sig_slot, epoch, NVSHMEM_SIGNAL_SET, next);
      spin_wait_sys_ge(sig_slot, epoch);
    }
    __syncthreads();
  }

  // Copy all W shards for this CTA's chunk to dst_out
  for (int r = 0; r < npes; ++r) {
    const size_t base = static_cast<size_t>(r) * shard_elems;
    for (size_t i = start + tid; i < end; i += blockDim.x) {
      dst_out[base + i] = buf[base + i];
    }
  }
}

// ============================================================================
// 3. MoE Expert-Parallel All-to-All (MoEAllToAllProtocol.v)
//    - Grid has W CTAs: CTA d pushes rank mype's variable-length slice
//      [send_off[d], send_off[d] + send_len[d]) directly into peer d's
//      monotonic prefix-sum disjoint receive slice [remote_dst_off[d], ...).
//    - Guarantees zero cross-GPU WAW push races (moe_alltoall_disjoint_slices).
// ============================================================================
struct MoePlanDevice {
  size_t send_off[MAX_W];       // offset in my sym_send for expert d (in floats)
  size_t send_len[MAX_W];       // elements I send to expert d (in floats)
  size_t remote_dst_off[MAX_W]; // offset in expert d's sym_recv for my slice (in floats)
};

__global__ void kernel_moe_alltoall(
    const float *__restrict__ sym_send,
    float *__restrict__ sym_recv,      // [2 * max_recv_elems]
    uint64_t *__restrict__ sym_sig,    // [2 * MAX_W]
    MoePlanDevice plan, size_t max_recv_elems, int mype, int npes, int bank,
    uint64_t epoch) {
  const int peer = blockIdx.x;
  if (peer >= npes) return;
  const int tid = threadIdx.x;

  float *recv_bank = sym_recv + static_cast<size_t>(bank) * max_recv_elems;
  const size_t s_off = plan.send_off[peer];
  const size_t s_len = plan.send_len[peer];
  const size_t d_off = plan.remote_dst_off[peer];

  if (peer == mype) {
    // Local expert self-dispatch
    for (size_t i = tid; i < s_len; i += blockDim.x) {
      recv_bank[d_off + i] = sym_send[s_off + i];
    }
    __syncthreads();
    if (tid == 0) {
      st_rel_sys_u64(sym_sig + bank * MAX_W + mype, epoch);
    }
  } else {
    if (s_len > 0) {
      nvshmemx_putmem_nbi_block(recv_bank + d_off, sym_send + s_off,
                                s_len * sizeof(float), peer);
    }
    __syncthreads();
    if (tid == 0) {
      nvshmem_quiet();
      // Signal peer at slot [bank * MAX_W + mype]
      nvshmemx_signal_op(sym_sig + bank * MAX_W + mype, epoch,
                         NVSHMEM_SIGNAL_SET, peer);
    }
  }
  __syncthreads();

  // Wait for incoming slice from rank `peer` (CTA `peer` waits for sender `peer`)
  if (tid == 0) {
    spin_wait_sys_ge(sym_sig + bank * MAX_W + peer, epoch);
  }
}

struct BenchEntry {
  std::string collective;
  std::string label;
  size_t msg_bytes;
  int ctas;
  double nvshmem_us;
  double nvshmem_busbw_gbps;
  double nvshmem_max_err;
  double nccl_us;
  double nccl_busbw_gbps;
  double nccl_max_err;
  double speedup_vs_nccl;
};

static const char *env_or(const char *k, const char *def) {
  const char *v = std::getenv(k);
  return (v && v[0] != '\0') ? v : def;
}

static int choose_ctas(size_t bytes) {
  if (bytes <= 64 * 1024) return 1;
  if (bytes <= 1024 * 1024) return 8;
  return 16;
}

int main(int argc, char **argv) {
  MPI_CHECK(MPI_Init(&argc, &argv));
  int nranks = 0;
  MPI_CHECK(MPI_Comm_rank(MPI_COMM_WORLD, &g_rank));
  MPI_CHECK(MPI_Comm_size(MPI_COMM_WORLD, &nranks));

  if (nranks < 2 || nranks > MAX_W) {
    if (g_rank == 0) {
      fprintf(stderr, "Expected 2 <= nranks <= %d, got %d\n", MAX_W, nranks);
    }
    MPI_Finalize();
    return 1;
  }

  // Initialize NVSHMEM over MPI_COMM_WORLD
  nvshmemx_init_attr_t attr;
  MPI_Comm mpi_comm = MPI_COMM_WORLD;
  attr.mpi_comm = &mpi_comm;
  nvshmemx_init_attr(NVSHMEMX_INIT_WITH_MPI_COMM, &attr);
  int mype = nvshmem_my_pe();
  int npes = nvshmem_n_pes();
  int mype_node = nvshmem_team_my_pe(NVSHMEMX_TEAM_NODE);
  CUDA_CHECK(cudaSetDevice(mype_node));

  // Initialize NCCL 12.4 on exact same MPI ranks
  ncclUniqueId nccl_id;
  if (g_rank == 0) NCCL_CHECK(ncclGetUniqueId(&nccl_id));
  MPI_CHECK(MPI_Bcast(&nccl_id, sizeof(nccl_id), MPI_BYTE, 0, MPI_COMM_WORLD));
  ncclComm_t nccl_comm;
  NCCL_CHECK(ncclCommInitRank(&nccl_comm, nranks, nccl_id, g_rank));

  cudaStream_t stream;
  CUDA_CHECK(cudaStreamCreate(&stream));
  cudaEvent_t ev0, ev1;
  CUDA_CHECK(cudaEventCreate(&ev0));
  CUDA_CHECK(cudaEventCreate(&ev1));

  cudaDeviceProp prop{};
  CUDA_CHECK(cudaGetDeviceProperties(&prop, mype_node));
  int nccl_ver = 0;
  NCCL_CHECK(ncclGetVersion(&nccl_ver));
  int nv_major = 0, nv_minor = 0;
  nvshmem_info_get_version(&nv_major, &nv_minor);

  // Allocate symmetric + device buffers
  float *d_in = nullptr;
  float *d_out_nv = nullptr;
  float *d_out_nccl = nullptr;
  CUDA_CHECK(cudaMalloc(&d_in, MAX_ELEMS * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_out_nv, MAX_ELEMS * sizeof(float)));
  CUDA_CHECK(cudaMalloc(&d_out_nccl, MAX_ELEMS * sizeof(float)));

  float *sym_work = static_cast<float *>(
      nvshmem_malloc(2 * MAX_ELEMS * sizeof(float)));
  float *sym_recv = static_cast<float *>(
      nvshmem_malloc(2 * MAX_K * MAX_ELEMS * sizeof(float)));
  uint64_t *sym_sig = static_cast<uint64_t *>(
      nvshmem_malloc(2 * MAX_W * MAX_CTAS * sizeof(uint64_t)));

  // MoE buffers: up to 96 tokens/pair * W pairs * 4096 floats
  constexpr size_t MOE_H = 4096;
  const size_t max_moe_elems = static_cast<size_t>(npes) * 96 * MOE_H;
  float *sym_moe_send =
      static_cast<float *>(nvshmem_malloc(max_moe_elems * sizeof(float)));
  float *sym_moe_recv =
      static_cast<float *>(nvshmem_malloc(2 * max_moe_elems * sizeof(float)));
  float *d_moe_nccl_recv = nullptr;
  CUDA_CHECK(cudaMalloc(&d_moe_nccl_recv, max_moe_elems * sizeof(float)));

  if (!sym_work || !sym_recv || !sym_sig || !sym_moe_send || !sym_moe_recv) {
    fprintf(stderr, "[rank %d] nvshmem_malloc failed\n", g_rank);
    MPI_Abort(MPI_COMM_WORLD, 2);
  }

  std::vector<float> h_in(MAX_ELEMS);
  std::vector<float> h_ref(MAX_ELEMS);
  std::vector<float> h_out(MAX_ELEMS);

  std::vector<BenchEntry> entries;
  uint64_t global_epoch = 1;

  // ==========================================================================
  // 1. Hypercube Tree AllReduce (W = 2^k)
  // ==========================================================================
  if ((npes & (npes - 1)) == 0) {
    int k_rounds = 0;
    while ((1 << k_rounds) < npes) k_rounds++;

    const size_t ar_sizes[] = {4 * 1024, 64 * 1024, 1024 * 1024,
                               16 * 1024 * 1024};
    const char *ar_labels[] = {"4KB", "64KB", "1MB", "16MB"};

    for (int si = 0; si < 4; ++si) {
      const size_t bytes = ar_sizes[si];
      const size_t elems = bytes / sizeof(float);
      const int ctas = choose_ctas(bytes);
      const int warmup = (bytes >= 16 * 1024 * 1024) ? 5 : 15;
      const int iters = (bytes >= 16 * 1024 * 1024) ? 20 : 60;

      for (size_t i = 0; i < elems; ++i) {
        h_in[i] = static_cast<float>(((mype + 1) * 7 + (i % 97)) % 31) * 0.125f;
      }
      CUDA_CHECK(cudaMemcpy(d_in, h_in.data(), bytes, cudaMemcpyHostToDevice));
      MPI_CHECK(MPI_Allreduce(h_in.data(), h_ref.data(), static_cast<int>(elems),
                              MPI_FLOAT, MPI_SUM, MPI_COMM_WORLD));

      // Reset signals for clean start
      CUDA_CHECK(cudaMemset(sym_sig, 0, 2 * MAX_W * MAX_CTAS * sizeof(uint64_t)));
      CUDA_CHECK(cudaDeviceSynchronize());
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      // Warmup NVSHMEM
      for (int it = 0; it < warmup; ++it) {
        int bank = it & 1;
        uint64_t ep = global_epoch++;
        kernel_tree_allreduce<<<ctas, CTA_THREADS, 0, stream>>>(
            d_in, sym_work, sym_recv, d_out_nv, sym_sig, elems, mype, k_rounds,
            bank, ep);
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      // Timed NVSHMEM
      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        int bank = (warmup + it) & 1;
        uint64_t ep = global_epoch++;
        kernel_tree_allreduce<<<ctas, CTA_THREADS, 0, stream>>>(
            d_in, sym_work, sym_recv, d_out_nv, sym_sig, elems, mype, k_rounds,
            bank, ep);
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nv_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nv_ms, ev0, ev1));
      double local_nv_us = (static_cast<double>(nv_ms) * 1000.0) / iters;
      double max_nv_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nv_us, &max_nv_us, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      // Verify NVSHMEM numerical accuracy
      CUDA_CHECK(cudaMemcpy(h_out.data(), d_out_nv, bytes, cudaMemcpyDeviceToHost));
      double local_err = 0.0;
      for (size_t i = 0; i < elems; ++i) {
        double e = std::fabs(static_cast<double>(h_out[i]) -
                             static_cast<double>(h_ref[i]));
        if (e > local_err) local_err = e;
      }
      double nv_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_err, &nv_max_err, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      // Warmup NCCL
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));
      for (int it = 0; it < warmup; ++it) {
        NCCL_CHECK(ncclAllReduce(d_in, d_out_nccl, elems, ncclFloat, ncclSum,
                                 nccl_comm, stream));
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      // Timed NCCL
      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        NCCL_CHECK(ncclAllReduce(d_in, d_out_nccl, elems, ncclFloat, ncclSum,
                                 nccl_comm, stream));
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nccl_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nccl_ms, ev0, ev1));
      double local_nccl_us = (static_cast<double>(nccl_ms) * 1000.0) / iters;
      double max_nccl_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nccl_us, &max_nccl_us, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      CUDA_CHECK(
          cudaMemcpy(h_out.data(), d_out_nccl, bytes, cudaMemcpyDeviceToHost));
      double nccl_local_err = 0.0;
      for (size_t i = 0; i < elems; ++i) {
        double e = std::fabs(static_cast<double>(h_out[i]) -
                             static_cast<double>(h_ref[i]));
        if (e > nccl_local_err) nccl_local_err = e;
      }
      double nccl_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&nccl_local_err, &nccl_max_err, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      double factor = 2.0 * static_cast<double>(npes - 1) / static_cast<double>(npes);
      double nv_busbw = (static_cast<double>(bytes) / (max_nv_us * 1e-6)) * factor / 1e9;
      double nccl_busbw = (static_cast<double>(bytes) / (max_nccl_us * 1e-6)) * factor / 1e9;

      entries.push_back({"hypercube_tree_allreduce", ar_labels[si], bytes, ctas,
                         max_nv_us, nv_busbw, nv_max_err, max_nccl_us,
                         nccl_busbw, nccl_max_err, max_nccl_us / max_nv_us});
    }
  }

  // ==========================================================================
  // 2. Push Ring AllGather (RingCollectiveProtocol.v)
  // ==========================================================================
  {
    const size_t ag_sizes[] = {64 * 1024, 1024 * 1024, 16 * 1024 * 1024};
    const char *ag_labels[] = {"64KB", "1MB", "16MB"};

    for (int si = 0; si < 3; ++si) {
      const size_t total_bytes = ag_sizes[si];
      const size_t total_elems = total_bytes / sizeof(float);
      if (total_elems % static_cast<size_t>(npes) != 0) {
        if (g_rank == 0) {
          fprintf(stderr,
                  "Error: push_ring_allgather size %s (%zu float elements) is "
                  "not evenly divisible by npes=%d\n",
                  ag_labels[si], total_elems, npes);
          fflush(stderr);
        }
        MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));
        MPI_Abort(MPI_COMM_WORLD, 1);
      }
      const size_t shard_elems = total_elems / static_cast<size_t>(npes);
      const size_t shard_bytes = shard_elems * sizeof(float);
      const int ctas = choose_ctas(shard_bytes);
      const int warmup = (total_bytes >= 16 * 1024 * 1024) ? 5 : 15;
      const int iters = (total_bytes >= 16 * 1024 * 1024) ? 20 : 60;

      for (size_t i = 0; i < shard_elems; ++i) {
        h_in[i] = static_cast<float>((mype + 1) * 1000 + (i % 503)) * 0.25f;
      }
      CUDA_CHECK(
          cudaMemcpy(d_in, h_in.data(), shard_bytes, cudaMemcpyHostToDevice));
      MPI_CHECK(MPI_Allgather(h_in.data(), static_cast<int>(shard_elems),
                              MPI_FLOAT, h_ref.data(),
                              static_cast<int>(shard_elems), MPI_FLOAT,
                              MPI_COMM_WORLD));

      CUDA_CHECK(cudaMemset(sym_sig, 0, 2 * MAX_W * MAX_CTAS * sizeof(uint64_t)));
      CUDA_CHECK(cudaDeviceSynchronize());
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      for (int it = 0; it < warmup; ++it) {
        int bank = it & 1;
        uint64_t ep = global_epoch++;
        kernel_ring_allgather<<<ctas, CTA_THREADS, 0, stream>>>(
            d_in, sym_work, d_out_nv, sym_sig, shard_elems, mype, npes, bank,
            ep);
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        int bank = (warmup + it) & 1;
        uint64_t ep = global_epoch++;
        kernel_ring_allgather<<<ctas, CTA_THREADS, 0, stream>>>(
            d_in, sym_work, d_out_nv, sym_sig, shard_elems, mype, npes, bank,
            ep);
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nv_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nv_ms, ev0, ev1));
      double local_nv_us = (static_cast<double>(nv_ms) * 1000.0) / iters;
      double max_nv_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nv_us, &max_nv_us, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      CUDA_CHECK(cudaMemcpy(h_out.data(), d_out_nv, total_bytes,
                            cudaMemcpyDeviceToHost));
      double local_err = 0.0;
      for (size_t i = 0; i < total_elems; ++i) {
        double e = std::fabs(static_cast<double>(h_out[i]) -
                             static_cast<double>(h_ref[i]));
        if (e > local_err) local_err = e;
      }
      double nv_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_err, &nv_max_err, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));
      for (int it = 0; it < warmup; ++it) {
        NCCL_CHECK(ncclAllGather(d_in, d_out_nccl, shard_elems, ncclFloat,
                                 nccl_comm, stream));
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        NCCL_CHECK(ncclAllGather(d_in, d_out_nccl, shard_elems, ncclFloat,
                                 nccl_comm, stream));
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nccl_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nccl_ms, ev0, ev1));
      double local_nccl_us = (static_cast<double>(nccl_ms) * 1000.0) / iters;
      double max_nccl_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nccl_us, &max_nccl_us, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      CUDA_CHECK(cudaMemcpy(h_out.data(), d_out_nccl, total_bytes,
                            cudaMemcpyDeviceToHost));
      double nccl_local_err = 0.0;
      for (size_t i = 0; i < total_elems; ++i) {
        double e = std::fabs(static_cast<double>(h_out[i]) -
                             static_cast<double>(h_ref[i]));
        if (e > nccl_local_err) nccl_local_err = e;
      }
      double nccl_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&nccl_local_err, &nccl_max_err, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      double factor = static_cast<double>(npes - 1) / static_cast<double>(npes);
      double nv_busbw =
          (static_cast<double>(total_bytes) / (max_nv_us * 1e-6)) * factor / 1e9;
      double nccl_busbw =
          (static_cast<double>(total_bytes) / (max_nccl_us * 1e-6)) * factor / 1e9;

      entries.push_back({"push_ring_allgather", ag_labels[si], total_bytes, ctas,
                         max_nv_us, nv_busbw, nv_max_err, max_nccl_us,
                         nccl_busbw, nccl_max_err, max_nccl_us / max_nv_us});
    }
  }

  // ==========================================================================
  // 3. MoE Expert-Parallel All-to-All (MoEAllToAllProtocol.v)
  //    Skewed variable-length token counts with monotonic prefix-sum offsets.
  // ==========================================================================
  {
    const int avg_tokens[] = {4, 16, 64};
    const char *moe_labels[] = {"4tok_x_4096f32", "16tok_x_4096f32",
                                "64tok_x_4096f32"};

    for (int si = 0; si < 3; ++si) {
      const int avg = avg_tokens[si];
      // Deterministic skewed routing table: tok_lens[d][s] = tokens sent from s to d
      // Range: [avg/2, 3*avg/2], balanced across experts so total per rank == avg * W
      int tok_lens[MAX_W][MAX_W];
      size_t dst_offs[MAX_W][MAX_W];
      size_t send_offs[MAX_W][MAX_W];
      for (int d = 0; d < npes; ++d) {
        size_t off = 0;
        for (int s = 0; s < npes; ++s) {
          int skew = ((s * 3 + d * 5) % 3) - 1; // -1, 0, +1
          int t = avg + skew * (avg / 2);
          if (t < 1) t = 1;
          tok_lens[d][s] = t;
          dst_offs[d][s] = off * MOE_H;
          off += static_cast<size_t>(t);
        }
      }
      for (int s = 0; s < npes; ++s) {
        size_t off = 0;
        for (int d = 0; d < npes; ++d) {
          send_offs[s][d] = off * MOE_H;
          off += static_cast<size_t>(tok_lens[d][s]);
        }
      }

      MoePlanDevice plan{};
      size_t my_send_elems = 0;
      size_t my_recv_elems = 0;
      std::vector<int> mpi_scounts(npes), mpi_sdispls(npes);
      std::vector<int> mpi_rcounts(npes), mpi_rdispls(npes);
      for (int p = 0; p < npes; ++p) {
        plan.send_off[p] = send_offs[mype][p];
        plan.send_len[p] = static_cast<size_t>(tok_lens[p][mype]) * MOE_H;
        plan.remote_dst_off[p] = dst_offs[p][mype];
        my_send_elems += plan.send_len[p];
        my_recv_elems += static_cast<size_t>(tok_lens[mype][p]) * MOE_H;

        mpi_scounts[p] = static_cast<int>(plan.send_len[p]);
        mpi_sdispls[p] = static_cast<int>(plan.send_off[p]);
        mpi_rcounts[p] = static_cast<int>(static_cast<size_t>(tok_lens[mype][p]) * MOE_H);
        mpi_rdispls[p] = static_cast<int>(dst_offs[mype][p]);
      }

      std::vector<float> h_moe_send(my_send_elems);
      std::vector<float> h_moe_ref(my_recv_elems);
      std::vector<float> h_moe_out(my_recv_elems);
      for (int d = 0; d < npes; ++d) {
        size_t base = plan.send_off[d];
        size_t len = plan.send_len[d];
        for (size_t i = 0; i < len; ++i) {
          h_moe_send[base + i] =
              static_cast<float>((mype + 1) * 100 + d * 7 + (i % 29)) * 0.25f;
        }
      }

      CUDA_CHECK(cudaMemcpy(sym_moe_send, h_moe_send.data(),
                            my_send_elems * sizeof(float),
                            cudaMemcpyHostToDevice));
      MPI_CHECK(MPI_Alltoallv(h_moe_send.data(), mpi_scounts.data(),
                              mpi_sdispls.data(), MPI_FLOAT, h_moe_ref.data(),
                              mpi_rcounts.data(), mpi_rdispls.data(), MPI_FLOAT,
                              MPI_COMM_WORLD));

      const int warmup = (avg >= 64) ? 5 : 15;
      const int iters = (avg >= 64) ? 20 : 60;

      CUDA_CHECK(cudaMemset(sym_sig, 0, 2 * MAX_W * MAX_CTAS * sizeof(uint64_t)));
      CUDA_CHECK(cudaDeviceSynchronize());
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      int last_bank = 0;
      for (int it = 0; it < warmup; ++it) {
        int bank = it & 1;
        uint64_t ep = global_epoch++;
        kernel_moe_alltoall<<<npes, CTA_THREADS, 0, stream>>>(
            sym_moe_send, sym_moe_recv, sym_sig, plan, max_moe_elems, mype,
            npes, bank, ep);
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      nvshmem_barrier_all();
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        int bank = (warmup + it) & 1;
        last_bank = bank;
        uint64_t ep = global_epoch++;
        kernel_moe_alltoall<<<npes, CTA_THREADS, 0, stream>>>(
            sym_moe_send, sym_moe_recv, sym_sig, plan, max_moe_elems, mype,
            npes, bank, ep);
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nv_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nv_ms, ev0, ev1));
      double local_nv_us = (static_cast<double>(nv_ms) * 1000.0) / iters;
      double max_nv_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nv_us, &max_nv_us, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      CUDA_CHECK(cudaMemcpy(h_moe_out.data(),
                            sym_moe_recv + static_cast<size_t>(last_bank) * max_moe_elems,
                            my_recv_elems * sizeof(float),
                            cudaMemcpyDeviceToHost));
      double local_err = 0.0;
      for (size_t i = 0; i < my_recv_elems; ++i) {
        double e = std::fabs(static_cast<double>(h_moe_out[i]) -
                             static_cast<double>(h_moe_ref[i]));
        if (e > local_err) local_err = e;
      }
      double nv_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_err, &nv_max_err, 1, MPI_DOUBLE, MPI_MAX,
                              MPI_COMM_WORLD));

      // NCCL grouped Send/Recv All-to-All baseline
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));
      for (int it = 0; it < warmup; ++it) {
        NCCL_CHECK(ncclGroupStart());
        for (int p = 0; p < npes; ++p) {
          NCCL_CHECK(ncclSend(sym_moe_send + plan.send_off[p], plan.send_len[p],
                              ncclFloat, p, nccl_comm, stream));
          NCCL_CHECK(ncclRecv(d_moe_nccl_recv + dst_offs[mype][p],
                              static_cast<size_t>(tok_lens[mype][p]) * MOE_H,
                              ncclFloat, p, nccl_comm, stream));
        }
        NCCL_CHECK(ncclGroupEnd());
      }
      CUDA_CHECK(cudaStreamSynchronize(stream));
      MPI_CHECK(MPI_Barrier(MPI_COMM_WORLD));

      CUDA_CHECK(cudaEventRecord(ev0, stream));
      for (int it = 0; it < iters; ++it) {
        NCCL_CHECK(ncclGroupStart());
        for (int p = 0; p < npes; ++p) {
          NCCL_CHECK(ncclSend(sym_moe_send + plan.send_off[p], plan.send_len[p],
                              ncclFloat, p, nccl_comm, stream));
          NCCL_CHECK(ncclRecv(d_moe_nccl_recv + dst_offs[mype][p],
                              static_cast<size_t>(tok_lens[mype][p]) * MOE_H,
                              ncclFloat, p, nccl_comm, stream));
        }
        NCCL_CHECK(ncclGroupEnd());
      }
      CUDA_CHECK(cudaEventRecord(ev1, stream));
      CUDA_CHECK(cudaEventSynchronize(ev1));
      float nccl_ms = 0.0f;
      CUDA_CHECK(cudaEventElapsedTime(&nccl_ms, ev0, ev1));
      double local_nccl_us = (static_cast<double>(nccl_ms) * 1000.0) / iters;
      double max_nccl_us = 0.0;
      MPI_CHECK(MPI_Allreduce(&local_nccl_us, &max_nccl_us, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      CUDA_CHECK(cudaMemcpy(h_moe_out.data(), d_moe_nccl_recv,
                            my_recv_elems * sizeof(float),
                            cudaMemcpyDeviceToHost));
      double nccl_local_err = 0.0;
      for (size_t i = 0; i < my_recv_elems; ++i) {
        double e = std::fabs(static_cast<double>(h_moe_out[i]) -
                             static_cast<double>(h_moe_ref[i]));
        if (e > nccl_local_err) nccl_local_err = e;
      }
      double nccl_max_err = 0.0;
      MPI_CHECK(MPI_Allreduce(&nccl_local_err, &nccl_max_err, 1, MPI_DOUBLE,
                              MPI_MAX, MPI_COMM_WORLD));

      // Average per-rank bytes across world (for BusBW = avg_bytes * (W-1)/W / time)
      double my_bytes = static_cast<double>(my_send_elems * sizeof(float));
      double sum_bytes = 0.0;
      MPI_CHECK(MPI_Allreduce(&my_bytes, &sum_bytes, 1, MPI_DOUBLE, MPI_SUM,
                              MPI_COMM_WORLD));
      double avg_bytes = sum_bytes / static_cast<double>(npes);
      double factor = static_cast<double>(npes - 1) / static_cast<double>(npes);
      double nv_busbw = (avg_bytes / (max_nv_us * 1e-6)) * factor / 1e9;
      double nccl_busbw = (avg_bytes / (max_nccl_us * 1e-6)) * factor / 1e9;

      entries.push_back({"moe_alltoall", moe_labels[si],
                         static_cast<size_t>(avg_bytes), npes, max_nv_us,
                         nv_busbw, nv_max_err, max_nccl_us, nccl_busbw,
                         nccl_max_err, max_nccl_us / max_nv_us});
    }
  }

  if (g_rank == 0) {
    printf("{\n");
    printf("  \"benchmark\": \"multinode_tree_ring_moe_bench\",\n");
    printf("  \"world_size\": %d,\n", npes);
    printf("  \"gpu_name\": \"%s\",\n", prop.name);
    printf("  \"sm_count\": %d,\n", prop.multiProcessorCount);
    printf("  \"nvshmem_version\": \"%d.%d\",\n", nv_major, nv_minor);
    printf("  \"nccl_version\": %d,\n", nccl_ver);
    printf("  \"env\": {\n");
    printf("    \"NVSHMEM_IB_ENABLE_IBGDA\": \"%s\",\n",
           env_or("NVSHMEM_IB_ENABLE_IBGDA", "unset"));
    printf("    \"NVSHMEM_REMOTE_TRANSPORT\": \"%s\"\n",
           env_or("NVSHMEM_REMOTE_TRANSPORT", "default"));
    printf("  },\n");
    printf("  \"results\": [\n");
    for (size_t i = 0; i < entries.size(); ++i) {
      const auto &e = entries[i];
      printf("    {\n");
      printf("      \"collective\": \"%s\",\n", e.collective.c_str());
      printf("      \"label\": \"%s\",\n", e.label.c_str());
      printf("      \"msg_bytes\": %zu,\n", e.msg_bytes);
      printf("      \"nvshmem_ctas\": %d,\n", e.ctas);
      printf("      \"nvshmem_us\": %.3f,\n", e.nvshmem_us);
      printf("      \"nvshmem_busbw_gbps\": %.3f,\n", e.nvshmem_busbw_gbps);
      printf("      \"nvshmem_max_err\": %.6e,\n", e.nvshmem_max_err);
      printf("      \"nccl_us\": %.3f,\n", e.nccl_us);
      printf("      \"nccl_busbw_gbps\": %.3f,\n", e.nccl_busbw_gbps);
      printf("      \"nccl_max_err\": %.6e,\n", e.nccl_max_err);
      printf("      \"speedup_vs_nccl\": %.3f\n", e.speedup_vs_nccl);
      printf("    }%s\n", (i + 1 < entries.size()) ? "," : "");
    }
    printf("  ]\n");
    printf("}\n");
    fflush(stdout);
  }

  CUDA_CHECK(cudaEventDestroy(ev0));
  CUDA_CHECK(cudaEventDestroy(ev1));
  CUDA_CHECK(cudaStreamDestroy(stream));
  NCCL_CHECK(ncclCommDestroy(nccl_comm));
  CUDA_CHECK(cudaFree(d_in));
  CUDA_CHECK(cudaFree(d_out_nv));
  CUDA_CHECK(cudaFree(d_out_nccl));
  CUDA_CHECK(cudaFree(d_moe_nccl_recv));
  nvshmem_free(sym_work);
  nvshmem_free(sym_recv);
  nvshmem_free(sym_sig);
  nvshmem_free(sym_moe_send);
  nvshmem_free(sym_moe_recv);
  nvshmem_finalize();
  MPI_CHECK(MPI_Finalize());
  return 0;
}
