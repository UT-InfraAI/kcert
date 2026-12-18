// Phase 5A Live 2x A100 NV12 Multi-GPU Collective & P_M1/P_M2 Litmus Harness
//
// Validates live on 2x NVIDIA A100 80GB PCIe connected via NV12 (12 bonded NVLinks):
//   1. p2p_topology_probe         : P2P access, native atomic support, SM counts, CUDA versions
//   2. mp_sys_cross_gpu_u32       : Positive control for P_M1 ClauseGenericSys
//                                   (st.release.sys / ld.acquire.sys over NV12; pull, push, split-push)
//   3. neg_gpu_scope_cross_gpu    : Negative control for ScopeGpu vs ScopeSys across GPUs
//                                   (st.release.gpu / ld.acquire.gpu; pull, push, split-push)
//   4. neg_unsettled_cta_release  : Negative control for Trap 1 (missing CGpuSettle before .sys release;
//                                   live reproduction of Rocq unsettled_release_stale_counterexample)
//   5. twoshot_allreduce_2gpu     : End-to-end Two-Shot NVLink AllReduce + P_M2 cross-launch launch_gen
//                                   (16 back-to-back cooperative launches, NO host reset of signals)
//   6. pipelined_gemm_rs_2gpu     : End-to-end Tile-Pipelined GEMM + ReduceScatter across T=64 tiles
//                                   (SettleCta bar.sync 0 + per-tile .sys channels, ZERO grid barrier)
//   7. neg_missing_exit_bracket   : Negative control for Trap 4 (missing collective exit bracket;
//                                   live reproduction of Rocq missing_exit_bracket_fault_counterexample)
//   8. atom_add_sys_cross_gpu_f32 : Concurrent cross-GPU atom.sys.global.add.f32 vs Higham gamma(K-1)
//
// Build (sm_80):
//   /usr/local/cuda-13.0/bin/nvcc -O3 -arch=sm_80 -o /tmp/a100_nvlink_collective_litmus \
//       a100_nvlink_collective_litmus.cu
//
// Safety: Every spin loop carries a bounded clock64() watchdog so no kernel can hang.

#include <cuda_runtime.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "CUDA error %d (%s) at %s:%d\n", (int)err__,             \
              cudaGetErrorString(err__), __FILE__, __LINE__);                  \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

// ---------------------------------------------------------------------------
// Inline PTX primitives (aligned 32-bit global accesses & scoped operations)
// ---------------------------------------------------------------------------

static __device__ __forceinline__ void st_plain_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

static __device__ __forceinline__ uint32_t ld_plain_ca_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

static __device__ __forceinline__ void st_release_gpu_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

static __device__ __forceinline__ uint32_t ld_acquire_gpu_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

static __device__ __forceinline__ void st_release_sys_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

static __device__ __forceinline__ uint32_t ld_acquire_sys_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

static __device__ __forceinline__ void fence_acq_rel_gpu() {
  asm volatile("fence.acq_rel.gpu;" ::: "memory");
}

static __device__ __forceinline__ void fence_acq_rel_sys() {
  asm volatile("fence.acq_rel.sys;" ::: "memory");
}

static __device__ __forceinline__ uint32_t atom_add_release_gpu_u32(uint32_t* p, uint32_t v) {
  uint32_t old;
  asm volatile("atom.release.gpu.global.add.u32 %0, [%1], %2;"
               : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ float atom_add_sys_f32(float* p, float v) {
  float old;
  asm volatile("atom.sys.global.add.f32 %0, [%1], %2;"
               : "=f"(old) : "l"(p), "f"(v) : "memory");
  return old;
}

static __device__ __forceinline__ void busy_delay_cycles(uint64_t cycles) {
  uint64_t t0 = clock64();
  while ((clock64() - t0) < cycles) {
  }
}

// Watchdog constants (~1.41 GHz A100 SM clock):
// 2.0s for positive controls, 0.5s for negative controls.
static constexpr uint64_t POS_TIMEOUT_CYCLES = 2800000000ULL;
static constexpr uint64_t NEG_TIMEOUT_CYCLES = 700000000ULL;

static __device__ __forceinline__ bool wait_acquire_sys_ge(
    const uint32_t* flag, uint32_t target, uint64_t max_cycles) {
  uint64_t t0 = clock64();
  while (ld_acquire_sys_u32(flag) < target) {
    if ((clock64() - t0) > max_cycles) return false;
  }
  return true;
}

static __device__ __forceinline__ bool wait_acquire_gpu_ge(
    const uint32_t* flag, uint32_t target, uint64_t max_cycles) {
  uint64_t t0 = clock64();
  while (ld_acquire_gpu_u32(flag) < target) {
    if ((clock64() - t0) > max_cycles) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Test 2: mp_sys_cross_gpu_u32 (Positive Control for P_M1 ClauseGenericSys)
// Supports pull (payload+ready on GPU 0), push (payload+ready on GPU 1),
// and split-push (payload on GPU 1, ready on GPU 0).
// ---------------------------------------------------------------------------
static constexpr uint32_t MP_WORDS = 8;
static constexpr uint32_t MP_WORD_STRIDE = 1024;  // 4 KB stride across DRAM/L2 slices
static constexpr uint32_t MP_PAIR_STRIDE = MP_WORDS * MP_WORD_STRIDE;

__global__ void kernel_mp_sys_producer(
    uint32_t* payload_base, uint32_t* ready_flags, uint32_t* ack_flags,
    unsigned long long* timeouts, uint32_t rounds, uint32_t salt) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  uint32_t* payload = payload_base + pair * MP_PAIR_STRIDE;
  uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = ack_flags + pair * 32;

  for (uint32_t r = 1; r <= rounds; ++r) {
    for (uint32_t w = 0; w < MP_WORDS; ++w) {
      uint32_t val = (r << 10) ^ (pair << 4) ^ w ^ salt;
      st_plain_u32(payload + w * MP_WORD_STRIDE, val);
    }
    st_release_sys_u32(ready, r);
    if (!wait_acquire_sys_ge(ack, r, POS_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      return;
    }
  }
}

__global__ void kernel_mp_sys_consumer(
    const uint32_t* payload_base, const uint32_t* ready_flags, uint32_t* ack_flags,
    unsigned long long* mismatches, unsigned long long* timeouts,
    uint32_t rounds, uint32_t salt) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  const uint32_t* payload = payload_base + pair * MP_PAIR_STRIDE;
  const uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = ack_flags + pair * 32;

  // Warm consumer L1 cache before round 1.
  uint32_t warm = 0;
  for (uint32_t w = 0; w < MP_WORDS; ++w) {
    warm ^= ld_plain_ca_u32(payload + w * MP_WORD_STRIDE);
  }
  if (warm == 0xFFFFFFFFu) atomicAdd(mismatches, 0ULL);

  unsigned long long local_err = 0;
  for (uint32_t r = 1; r <= rounds; ++r) {
    if (!wait_acquire_sys_ge(ready, r, POS_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      if (local_err > 0) atomicAdd(mismatches, local_err);
      return;
    }
    for (uint32_t w = 0; w < MP_WORDS; ++w) {
      uint32_t got = ld_plain_ca_u32(payload + w * MP_WORD_STRIDE);
      uint32_t exp = (r << 10) ^ (pair << 4) ^ w ^ salt;
      if (got != exp) local_err++;
    }
    st_release_sys_u32(ack, r);
  }
  if (local_err > 0) atomicAdd(mismatches, local_err);
}

// ---------------------------------------------------------------------------
// Test 3: neg_gpu_scope_cross_gpu (Negative Control: .gpu scope across GPUs)
// Exact mirror of Test 2 using st.release.gpu / ld.acquire.gpu instead of .sys.
// Tested on Pull, Push, and Split-Push (payload remote GPU 1, flag local GPU 0)
// to probe cross-GPU L2/NVLink visibility without MEMBAR.ALL.SYS.
// ---------------------------------------------------------------------------
static constexpr uint32_t NEG_GPU_WORDS = 16;
static constexpr uint32_t NEG_GPU_WORD_STRIDE = 1024;  // 4 KB stride across L2 partitions
static constexpr uint32_t NEG_GPU_PAIR_STRIDE = NEG_GPU_WORDS * NEG_GPU_WORD_STRIDE;

__global__ void kernel_neg_gpu_producer(
    uint32_t* payload_base, uint32_t* ready_flags, uint32_t* ack_flags,
    unsigned long long* timeouts, uint32_t rounds, uint32_t salt) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  uint32_t* payload = payload_base + pair * NEG_GPU_PAIR_STRIDE;
  uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = ack_flags + pair * 32;

  for (uint32_t r = 1; r <= rounds; ++r) {
    for (uint32_t w = 0; w < NEG_GPU_WORDS; ++w) {
      uint32_t val = (r << 10) ^ (pair << 5) ^ w ^ salt;
      st_plain_u32(payload + w * NEG_GPU_WORD_STRIDE, val);
    }
    // Deliberately WRONG scope across GPUs: .gpu instead of .sys!
    st_release_gpu_u32(ready, r);
    if (!wait_acquire_gpu_ge(ack, r, NEG_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      return;
    }
  }
}

__global__ void kernel_neg_gpu_consumer(
    const uint32_t* payload_base, const uint32_t* ready_flags, uint32_t* ack_flags,
    unsigned long long* mismatches, unsigned long long* timeouts,
    uint32_t rounds, uint32_t salt) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  const uint32_t* payload = payload_base + pair * NEG_GPU_PAIR_STRIDE;
  const uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = ack_flags + pair * 32;

  uint32_t warm = 0;
  for (uint32_t w = 0; w < NEG_GPU_WORDS; ++w) {
    warm ^= ld_plain_ca_u32(payload + w * NEG_GPU_WORD_STRIDE);
  }
  if (warm == 0xFFFFFFFFu) atomicAdd(mismatches, 0ULL);

  unsigned long long local_err = 0;
  for (uint32_t r = 1; r <= rounds; ++r) {
    // Deliberately WRONG scope across GPUs: .gpu instead of .sys!
    if (!wait_acquire_gpu_ge(ready, r, NEG_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      if (local_err > 0) atomicAdd(mismatches, local_err);
      return;
    }
    for (uint32_t w = 0; w < NEG_GPU_WORDS; ++w) {
      uint32_t got = ld_plain_ca_u32(payload + w * NEG_GPU_WORD_STRIDE);
      uint32_t exp = (r << 10) ^ (pair << 5) ^ w ^ salt;
      if (got != exp) local_err++;
    }
    st_release_gpu_u32(ack, r);
  }
  if (local_err > 0) atomicAdd(mismatches, local_err);
}

// ---------------------------------------------------------------------------
// Test 4: neg_unsettled_cta_release (Trap 1 — Missing CGpuSettle)
// GPU 0 runs 2 CTAs per group:
//   - CTA 0 (even blockIdx.x): writes its own slice then IMMEDIATELY executes
//     st.release.sys.global.u32 WITHOUT settling CTA 1!
//   - CTA 1 (odd blockIdx.x): incurs realistic SM skew delay (~4000 cycles)
//     then writes CTA 1's payload slice.
// GPU 1 acquires CTA 0's .sys signal and reads both slices over NVLink.
// Reproduces Rocq unsettled_release_stale_counterexample on live silicon.
// ---------------------------------------------------------------------------
static constexpr uint32_t UNSETTLED_WORDS = 8;

__global__ void kernel_neg_unsettled_producer(
    uint32_t* payload_cta0, uint32_t* payload_cta1,
    uint32_t* ready_flags, uint32_t* ack_flags,
    uint32_t* cta1_done_flags, uint32_t* next_round_flags,
    unsigned long long* timeouts, uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t grp = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;

  uint32_t* p0 = payload_cta0 + grp * (UNSETTLED_WORDS * 32);
  uint32_t* p1 = payload_cta1 + grp * (UNSETTLED_WORDS * 32);
  uint32_t* ready = ready_flags + grp * 32;
  uint32_t* ack = ack_flags + grp * 32;
  uint32_t* cta1_done = cta1_done_flags + grp * 32;
  uint32_t* next_round = next_round_flags + grp * 32;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      // Write CTA 0's own slice
      for (uint32_t w = 0; w < UNSETTLED_WORDS; ++w) {
        st_plain_u32(p0 + w * 32, (r << 10) ^ (grp << 4) ^ w ^ 0x11110000u);
      }
      // BUG (Trap 1): release .sys signal WITHOUT CGpuSettle covering CTA 1!
      st_release_sys_u32(ready, r);

      // Wait for consumer ack AND CTA 1 completion ONLY AFTER release & read,
      // to cleanly advance to round r+1 without masking the Trap 1 bug in round r.
      if (!wait_acquire_sys_ge(ack, r, POS_TIMEOUT_CYCLES)) {
        atomicAdd(timeouts, 1ULL);
        st_release_gpu_u32(next_round, rounds + 1);
        return;
      }
      if (!wait_acquire_gpu_ge(cta1_done, r, POS_TIMEOUT_CYCLES)) {
        atomicAdd(timeouts, 1ULL);
        st_release_gpu_u32(next_round, rounds + 1);
        return;
      }
      st_release_gpu_u32(next_round, r);
    }
  } else {
    for (uint32_t r = 1; r <= rounds; ++r) {
      if (r > 1) {
        if (!wait_acquire_gpu_ge(next_round, r - 1, POS_TIMEOUT_CYCLES)) {
          atomicAdd(timeouts, 1ULL);
          return;
        }
        if (ld_acquire_gpu_u32(next_round) > rounds) return;
      }
      // Simulate normal inter-CTA skew across SMs (~4000 cycles ~ 2.8 us)
      busy_delay_cycles(4000ULL);
      for (uint32_t w = 0; w < UNSETTLED_WORDS; ++w) {
        st_plain_u32(p1 + w * 32, (r << 10) ^ (grp << 4) ^ w ^ 0x22220000u);
      }
      st_release_gpu_u32(cta1_done, r);
    }
  }
}

__global__ void kernel_neg_unsettled_consumer(
    const uint32_t* payload_cta0, const uint32_t* payload_cta1,
    const uint32_t* ready_flags, uint32_t* ack_flags,
    unsigned long long* cta0_mismatches, unsigned long long* cta1_mismatches,
    unsigned long long* timeouts, uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t grp = blockIdx.x;
  const uint32_t* p0 = payload_cta0 + grp * (UNSETTLED_WORDS * 32);
  const uint32_t* p1 = payload_cta1 + grp * (UNSETTLED_WORDS * 32);
  const uint32_t* ready = ready_flags + grp * 32;
  uint32_t* ack = ack_flags + grp * 32;

  unsigned long long err0 = 0;
  unsigned long long err1 = 0;
  for (uint32_t r = 1; r <= rounds; ++r) {
    if (!wait_acquire_sys_ge(ready, r, POS_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      break;
    }
    for (uint32_t w = 0; w < UNSETTLED_WORDS; ++w) {
      uint32_t got0 = ld_plain_ca_u32(p0 + w * 32);
      uint32_t exp0 = (r << 10) ^ (grp << 4) ^ w ^ 0x11110000u;
      if (got0 != exp0) err0++;

      uint32_t got1 = ld_plain_ca_u32(p1 + w * 32);
      uint32_t exp1 = (r << 10) ^ (grp << 4) ^ w ^ 0x22220000u;
      if (got1 != exp1) err1++;
    }
    st_release_sys_u32(ack, r);
  }
  if (err0 > 0) atomicAdd(cta0_mismatches, err0);
  if (err1 > 0) atomicAdd(cta1_mismatches, err1);
}

// ---------------------------------------------------------------------------
// Test 5: twoshot_allreduce_2gpu (End-to-End Two-Shot AllReduce + P_M2 launch_gen)
// Implements exact verified TwoShotAllReduceProtocol across 16 back-to-back
// cooperative launches on the SAME symmetric signal buffers (NO host reset!).
// ---------------------------------------------------------------------------
static __device__ __forceinline__ bool settle_grid_monotonic(
    uint32_t* grid_arrived, uint32_t* grid_gen,
    uint32_t num_ctas, uint32_t target_gen, unsigned long long* timeouts) {
  __syncthreads();  // bar.sync 0: settle CTA threads
  __shared__ uint32_t ok_flag;
  if (threadIdx.x == 0) {
    fence_acq_rel_gpu();
    uint32_t prev = atom_add_release_gpu_u32(grid_arrived, 1u);
    if (prev + 1u == target_gen * num_ctas) {
      st_release_gpu_u32(grid_gen, target_gen);
      ok_flag = 1u;
    } else {
      bool ok = wait_acquire_gpu_ge(grid_gen, target_gen, POS_TIMEOUT_CYCLES);
      ok_flag = ok ? 1u : 0u;
      if (!ok) atomicAdd(timeouts, 1ULL);
    }
  }
  __syncthreads();
  return ok_flag != 0u;
}

static __device__ __host__ __forceinline__ uint32_t twoshot_input_u32(
    uint32_t launch_gen, uint32_t rank, uint32_t idx) {
  uint32_t h = (idx * 2654435761u) ^ ((launch_gen + 1u) * 2246822519u) ^ ((rank + 1u) * 0x9E3779B9u);
  h ^= (h >> 15);
  return h & 0x0FFFFFFFu;  // avoid u32 wrap ambiguity while keeping rich 28-bit entropy
}

static __device__ __host__ __forceinline__ float twoshot_input_f32(
    uint32_t launch_gen, uint32_t rank, uint32_t idx) {
  uint32_t h = twoshot_input_u32(launch_gen, rank, idx);
  int32_t signed_v = static_cast<int32_t>(h & 0xFFFFu) - 32768 + ((rank == 0) ? 401 : -197);
  // Single float multiply (no fused FMA ambiguity between host and sm_80 device)
  return static_cast<float>(signed_v) * 0.0003125f;
}

__global__ void kernel_twoshot_allreduce_2gpu(
    uint32_t rank, uint32_t launch_gen, uint32_t N,
    uint32_t* in_u32_self, const uint32_t* in_u32_peer,
    uint32_t* rs_u32_self, const uint32_t* rs_u32_peer,
    uint32_t* out_u32_hist,
    float* in_f32_self, const float* in_f32_peer,
    float* rs_f32_self, const float* rs_f32_peer,
    float* out_f32_hist,
    uint32_t* sig_self, const uint32_t* sig_peer,
    uint32_t* grid_arrived, uint32_t* grid_gen,
    unsigned long long* timeouts) {
  const uint32_t num_ctas = gridDim.x;
  const uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
  const uint32_t stride = num_ctas * blockDim.x;
  const uint32_t half = N / 2;

  // Strictly increasing P_M2 shifted epochs per launch_gen:
  const uint32_t ep_phase0 = 3u * launch_gen + 1u;
  const uint32_t ep_phase1 = 3u * launch_gen + 2u;
  const uint32_t ep_exit   = 3u * launch_gen + 3u;
  const uint32_t gbase     = 3u * launch_gen;

  // Phase 0: Local Produce into symmetric input buffers
  for (uint32_t i = tid; i < N; i += stride) {
    in_u32_self[i] = twoshot_input_u32(launch_gen, rank, i);
    in_f32_self[i] = twoshot_input_f32(launch_gen, rank, i);
  }

  // CGpuSettle SettleGrid + CSysRelease ep_phase0
  if (!settle_grid_monotonic(grid_arrived, grid_gen, num_ctas, gbase + 1u, timeouts)) return;
  if (blockIdx.x == 0 && threadIdx.x == 0) {
    st_release_sys_u32(sig_self, ep_phase0);
  }

  // Every CTA acquires peer's ep_phase0 (ensuring every SM invalidates L1 via CCTL.IVALL)
  __shared__ uint32_t acq_ok;
  if (threadIdx.x == 0) {
    bool ok = wait_acquire_sys_ge(sig_peer, ep_phase0, POS_TIMEOUT_CYCLES);
    acq_ok = ok ? 1u : 0u;
    if (!ok) atomicAdd(timeouts, 1ULL);
  }
  __syncthreads();
  if (!acq_ok) return;

  // Phase 1: ReduceScatter — rank owns chunk [rank*half, (rank+1)*half)
  const uint32_t own_off = rank * half;
  for (uint32_t k = tid; k < half; k += stride) {
    uint32_t idx = own_off + k;
    uint32_t a_u = in_u32_self[idx];
    uint32_t b_u = in_u32_peer[idx];
    rs_u32_self[k] = a_u + b_u;

    float a_f = in_f32_self[idx];
    float b_f = in_f32_peer[idx];
    // Canonical rank0 + rank1 order
    rs_f32_self[k] = (rank == 0) ? (a_f + b_f) : (b_f + a_f);
  }

  // CGpuSettle SettleGrid + CSysRelease ep_phase1
  if (!settle_grid_monotonic(grid_arrived, grid_gen, num_ctas, gbase + 2u, timeouts)) return;
  if (blockIdx.x == 0 && threadIdx.x == 0) {
    st_release_sys_u32(sig_self, ep_phase1);
  }

  // Acquire peer's ep_phase1 on every CTA
  if (threadIdx.x == 0) {
    bool ok = wait_acquire_sys_ge(sig_peer, ep_phase1, POS_TIMEOUT_CYCLES);
    acq_ok = ok ? 1u : 0u;
    if (!ok) atomicAdd(timeouts, 1ULL);
  }
  __syncthreads();
  if (!acq_ok) return;

  // Phase 2: AllGather — copy own reduced chunk + pull peer's reduced chunk
  const uint32_t peer_off = (1u - rank) * half;
  uint32_t* out_u32 = out_u32_hist + static_cast<size_t>(launch_gen) * N;
  float* out_f32 = out_f32_hist + static_cast<size_t>(launch_gen) * N;
  for (uint32_t k = tid; k < half; k += stride) {
    out_u32[own_off + k]  = rs_u32_self[k];
    out_u32[peer_off + k] = rs_u32_peer[k];
    out_f32[own_off + k]  = rs_f32_self[k];
    out_f32[peer_off + k] = rs_f32_peer[k];
  }

  // Collective Exit Bracket: SettleGrid + CSysRelease ep_exit + CSysAcquire ep_exit
  // Guarantees peer's reads of in_self / rs_self finish BEFORE launch_gen+1 overwrites them!
  if (!settle_grid_monotonic(grid_arrived, grid_gen, num_ctas, gbase + 3u, timeouts)) return;
  if (blockIdx.x == 0 && threadIdx.x == 0) {
    st_release_sys_u32(sig_self, ep_exit);
  }
  if (threadIdx.x == 0) {
    bool ok = wait_acquire_sys_ge(sig_peer, ep_exit, POS_TIMEOUT_CYCLES);
    acq_ok = ok ? 1u : 0u;
    if (!ok) atomicAdd(timeouts, 1ULL);
  }
  __syncthreads();
}

// ---------------------------------------------------------------------------
// Test 6: pipelined_gemm_rs_2gpu (Tile-Pipelined GEMM + ReduceScatter, T=64)
// ZERO whole-GPU barrier between tiles! Uses SettleCta (bar.sync 0) +
// per-tile .sys release/acquire channels + per-tile exit bracket.
// ---------------------------------------------------------------------------
static constexpr uint32_t PIPE_TILES = 64;
static constexpr uint32_t TILE_M = 16;
static constexpr uint32_t TILE_N = 16;
static constexpr uint32_t TILE_K = 64;
static constexpr uint32_t TILE_ELEMS = TILE_M * TILE_N;  // 256
static constexpr uint32_t PIPE_CTAS = 16;
static constexpr uint32_t TILES_PER_CTA = PIPE_TILES / PIPE_CTAS;  // 4

static __device__ __host__ __forceinline__ float pipe_a_elem(
    uint32_t rank, uint32_t tile, uint32_t row, uint32_t k) {
  int32_t v = static_cast<int32_t>(((tile * 131u + row * 17u + k * 7u + rank * 29u) % 19u)) - 9;
  return static_cast<float>(v) * 0.25f;
}

static __device__ __host__ __forceinline__ float pipe_b_elem(
    uint32_t rank, uint32_t tile, uint32_t k, uint32_t col) {
  int32_t v = static_cast<int32_t>(((tile * 97u + k * 13u + col * 23u + rank * 41u) % 17u)) - 8;
  return static_cast<float>(v) * 0.25f;
}

static __device__ __host__ __forceinline__ uint32_t pipe_u32_tile_elem(
    uint32_t rank, uint32_t tile, uint32_t elem) {
  return ((tile + 1u) * 0x00100001u) ^ ((elem + 1u) * 0x00010003u) ^ ((rank + 1u) * 0x01010101u);
}

__global__ void kernel_pipelined_gemm_rs_2gpu(
    uint32_t rank,
    float* c_local_self, const float* c_local_peer,
    uint32_t* u_local_self, const uint32_t* u_local_peer,
    float* c_rs_out, uint32_t* u_rs_out,
    uint32_t* tile_sig_self, const uint32_t* tile_sig_peer,
    uint32_t* tile_exit_self, const uint32_t* tile_exit_peer,
    unsigned long long* timeouts) {
  const uint32_t elem = threadIdx.x;  // 0..255
  const uint32_t row = elem / TILE_N;
  const uint32_t col = elem % TILE_N;

  // Each CTA pipelines 4 tiles: t = blockIdx.x * 4 + s, ZERO whole-GPU barrier!
  for (uint32_t s = 0; s < TILES_PER_CTA; ++s) {
    const uint32_t t = blockIdx.x * TILES_PER_CTA + s;
    const uint32_t base = t * TILE_ELEMS;

    // 1. Local Tile GEMM compute (16x16x64) + exact u32 tile
    float acc = 0.0f;
    for (uint32_t k = 0; k < TILE_K; ++k) {
      acc += pipe_a_elem(rank, t, row, k) * pipe_b_elem(rank, t, k, col);
    }
    c_local_self[base + elem] = acc;
    u_local_self[base + elem] = pipe_u32_tile_elem(rank, t, elem);

    // 2. CGpuSettle SettleCta (bar.sync 0) + per-tile CSysRelease
    __syncthreads();
    if (threadIdx.x == 0) {
      st_release_sys_u32(tile_sig_self + t * 32, 1u);
    }

    // 3. Owner rank (t % 2) immediately acquires peer's tile t and reduces!
    // Non-owner rank does NOT block here — it pipelines directly to tile t+1!
    if ((t & 1u) == rank) {
      __shared__ uint32_t acq_ok;
      if (threadIdx.x == 0) {
        bool ok = wait_acquire_sys_ge(tile_sig_peer + t * 32, 1u, POS_TIMEOUT_CYCLES);
        acq_ok = ok ? 1u : 0u;
        if (!ok) atomicAdd(timeouts, 1ULL);
      }
      __syncthreads();
      if (!acq_ok) return;

      float self_v = c_local_self[base + elem];
      float peer_v = c_local_peer[base + elem];
      c_rs_out[base + elem] = (rank == 0) ? (self_v + peer_v) : (peer_v + self_v);
      u_rs_out[base + elem] = u_local_self[base + elem] + u_local_peer[base + elem];

      // SettleCta + per-tile exit ack so peer knows our read of tile t finished
      __syncthreads();
      if (threadIdx.x == 0) {
        st_release_sys_u32(tile_exit_self + t * 32, 1u);
      }
    }
  }

  // 4. Final per-tile Exit Bracket for all non-owned tiles produced by this CTA
  for (uint32_t s = 0; s < TILES_PER_CTA; ++s) {
    const uint32_t t = blockIdx.x * TILES_PER_CTA + s;
    if ((t & 1u) != rank) {
      if (threadIdx.x == 0) {
        if (!wait_acquire_sys_ge(tile_exit_peer + t * 32, 1u, POS_TIMEOUT_CYCLES)) {
          atomicAdd(timeouts, 1ULL);
        }
      }
      __syncthreads();
    }
  }
}

// ---------------------------------------------------------------------------
// Test 7: neg_missing_exit_bracket (Trap 4 — Missing Collective Exit Bracket)
// Rank 0 writes valid payload, signals ep=r, and WITHOUT waiting for Rank 1
// to finish reading immediately overwrites its symmetric buffer with 0xDEADBEEF!
// Reproduces Rocq missing_exit_bracket_fault_counterexample on live silicon.
// ---------------------------------------------------------------------------
static constexpr uint32_t EXIT_NEG_WORDS = 16;
static constexpr uint32_t POISON_WORD = 0xDEADBEEFu;

__global__ void kernel_neg_missing_exit_rank0(
    uint32_t* sym_buf, uint32_t* ready_flags, uint32_t* round_ack_flags,
    unsigned long long* timeouts, uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  uint32_t* buf = sym_buf + pair * (EXIT_NEG_WORDS * 32);
  uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = round_ack_flags + pair * 32;

  for (uint32_t r = 1; r <= rounds; ++r) {
    // Write valid payload for phase r
    for (uint32_t w = 0; w < EXIT_NEG_WORDS; ++w) {
      st_plain_u32(buf + w * 32, (r << 10) ^ (pair << 5) ^ w ^ 0xCAFE0000u);
    }
    st_release_sys_u32(ready, r);

    // BUG (Trap 4): NO collective exit bracket! Immediately reuse/overwrite
    // symmetric buffer with poison (modeling next phase / next launch)!
    for (uint32_t w = 0; w < EXIT_NEG_WORDS; ++w) {
      st_plain_u32(buf + w * 32, POISON_WORD);
    }
    fence_acq_rel_sys();

    // Advance to next round cleanly after Rank 1 completes its read
    if (!wait_acquire_sys_ge(ack, r, POS_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      return;
    }
  }
}

__global__ void kernel_neg_missing_exit_rank1(
    const uint32_t* sym_buf, const uint32_t* ready_flags, uint32_t* round_ack_flags,
    unsigned long long* poisoned_reads, unsigned long long* other_mismatches,
    unsigned long long* timeouts, uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x;
  const uint32_t* buf = sym_buf + pair * (EXIT_NEG_WORDS * 32);
  const uint32_t* ready = ready_flags + pair * 32;
  uint32_t* ack = round_ack_flags + pair * 32;

  unsigned long long local_poison = 0;
  unsigned long long local_other = 0;
  for (uint32_t r = 1; r <= rounds; ++r) {
    if (!wait_acquire_sys_ge(ready, r, POS_TIMEOUT_CYCLES)) {
      atomicAdd(timeouts, 1ULL);
      break;
    }
    // Realistic brief delay while Rank 1 finishes local work before remote pull
    busy_delay_cycles(2000ULL);
    for (uint32_t w = 0; w < EXIT_NEG_WORDS; ++w) {
      uint32_t got = ld_plain_ca_u32(buf + w * 32);
      uint32_t exp = (r << 10) ^ (pair << 5) ^ w ^ 0xCAFE0000u;
      if (got == POISON_WORD) {
        local_poison++;
      } else if (got != exp) {
        local_other++;
      }
    }
    st_release_sys_u32(ack, r);
  }
  if (local_poison > 0) atomicAdd(poisoned_reads, local_poison);
  if (local_other > 0) atomicAdd(other_mismatches, local_other);
}

// ---------------------------------------------------------------------------
// Test 8: atom_add_sys_cross_gpu_f32 (Cross-GPU atom.sys.global.add.f32)
// Both GPUs concurrently accumulate into a shared 4096-element NVLink buffer.
// Verified against Higham's order-independent gamma(K-1) * sum_abs envelope.
// ---------------------------------------------------------------------------
static constexpr uint32_t ATOM_ELEMS = 4096;
static constexpr uint32_t ATOM_CTAS_PER_GPU = 32;
static constexpr uint32_t ATOM_THREADS = 256;
static constexpr uint32_t ATOM_TOTAL_K = 2 * ATOM_CTAS_PER_GPU;  // 64 updates/elem

static __device__ __host__ __forceinline__ float atom_contrib_f32(
    uint32_t rank, uint32_t cta, uint32_t elem) {
  // Diverse magnitudes and alternating signs to trigger real non-associativity
  uint32_t h = (elem * 2654435761u) ^ (cta * 2246822519u) ^ ((rank + 1u) * 3266489917u);
  h ^= (h >> 16);
  float sign = ((h & 1u) == 0u) ? 1.0f : -1.0f;
  uint32_t band = (h >> 1) & 3u;
  float mant = static_cast<float>((h >> 3) & 1023u) * 0.001f + 0.125f;
  float scale = (band == 0u) ? 100.0f : (band == 1u) ? 10.0f : (band == 2u) ? 1.0f : 0.05f;
  return sign * mant * scale;
}

__global__ void kernel_atom_add_sys_f32(
    float* shared_accum, uint32_t rank, uint32_t trial_seed, float* sink_unused) {
  uint32_t tid = threadIdx.x;
  uint32_t cta = blockIdx.x;
  // Deterministic small per-CTA/trial jitter to expose cross-GPU arrival variance
  uint32_t h = (cta * 1103515245u) ^ (trial_seed * 2654435761u) ^ (rank * 0x5BD1E995u);
  busy_delay_cycles(static_cast<uint64_t>(h & 127u));

  float acc_old = 0.0f;
  for (uint32_t i = tid; i < ATOM_ELEMS; i += ATOM_THREADS) {
    float val = atom_contrib_f32(rank, cta, i);
    acc_old += atom_add_sys_f32(&shared_accum[i], val);
  }
  if (acc_old == 1.2345678e30f) {
    sink_unused[0] = acc_old;
  }
}

// ---------------------------------------------------------------------------
// Host Harness
// ---------------------------------------------------------------------------
struct MpSubResult {
  uint32_t pairs;
  uint32_t rounds;
  uint64_t total_trials;
  uint64_t words_checked;
  unsigned long long stale_reads;
  unsigned long long prod_timeouts;
  unsigned long long cons_timeouts;
};

static MpSubResult run_mp_sys_subtest(
    cudaStream_t s0, cudaStream_t s1,
    uint32_t* payload, uint32_t* ready, uint32_t* ack,
    unsigned long long* d_err, unsigned long long* d_to0, unsigned long long* d_to1,
    int ready_dev, int ack_dev,
    uint32_t pairs, uint32_t rounds, uint32_t salt) {
  CHECK_CUDA(cudaSetDevice(ready_dev));
  CHECK_CUDA(cudaMemset(ready, 0, pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaSetDevice(ack_dev));
  CHECK_CUDA(cudaMemset(ack, 0, pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemset(d_to0, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemset(d_err, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_to1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(0));
  kernel_mp_sys_producer<<<pairs, 32, 0, s0>>>(payload, ready, ack, d_to0, rounds, salt);
  CHECK_CUDA(cudaSetDevice(1));
  kernel_mp_sys_consumer<<<pairs, 32, 0, s1>>>(payload, ready, ack, d_err, d_to1, rounds, salt);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(s0));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(s1));

  MpSubResult res{};
  res.pairs = pairs;
  res.rounds = rounds;
  res.total_trials = static_cast<uint64_t>(pairs) * rounds;
  res.words_checked = res.total_trials * MP_WORDS;
  CHECK_CUDA(cudaMemcpy(&res.stale_reads, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&res.cons_timeouts, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&res.prod_timeouts, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  return res;
}

static MpSubResult run_neg_gpu_subtest(
    cudaStream_t s0, cudaStream_t s1,
    uint32_t* payload, uint32_t* ready, uint32_t* ack,
    unsigned long long* d_err, unsigned long long* d_to0, unsigned long long* d_to1,
    int payload_dev, int ready_dev, int ack_dev,
    uint32_t pairs, uint32_t rounds, uint32_t salt) {
  CHECK_CUDA(cudaSetDevice(payload_dev));
  CHECK_CUDA(cudaMemset(payload, 0, static_cast<size_t>(pairs) * NEG_GPU_PAIR_STRIDE * sizeof(uint32_t)));
  CHECK_CUDA(cudaSetDevice(ready_dev));
  CHECK_CUDA(cudaMemset(ready, 0, pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaSetDevice(ack_dev));
  CHECK_CUDA(cudaMemset(ack, 0, pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemset(d_to0, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemset(d_err, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_to1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(0));
  kernel_neg_gpu_producer<<<pairs, 32, 0, s0>>>(payload, ready, ack, d_to0, rounds, salt);
  CHECK_CUDA(cudaSetDevice(1));
  kernel_neg_gpu_consumer<<<pairs, 32, 0, s1>>>(payload, ready, ack, d_err, d_to1, rounds, salt);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(s0));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(s1));

  MpSubResult res{};
  res.pairs = pairs;
  res.rounds = rounds;
  res.total_trials = static_cast<uint64_t>(pairs) * rounds;
  res.words_checked = res.total_trials * NEG_GPU_WORDS;
  CHECK_CUDA(cudaMemcpy(&res.stale_reads, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&res.cons_timeouts, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&res.prod_timeouts, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  return res;
}

int main() {
  // -------------------------------------------------------------------------
  // Test 1: p2p_topology_probe
  // -------------------------------------------------------------------------
  int dev_count = 0;
  CHECK_CUDA(cudaGetDeviceCount(&dev_count));
  if (dev_count < 2) {
    fprintf(stderr, "ERROR: Need at least 2 CUDA GPUs, found %d\n", dev_count);
    return 1;
  }

  int driver_ver = 0, runtime_ver = 0;
  CHECK_CUDA(cudaDriverGetVersion(&driver_ver));
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));

  cudaDeviceProp prop[2];
  for (int d = 0; d < 2; ++d) {
    CHECK_CUDA(cudaGetDeviceProperties(&prop[d], d));
  }

  int can_01 = 0, can_10 = 0;
  int acc_01 = 0, acc_10 = 0;
  int atom_01 = 0, atom_10 = 0;
  int perf_01 = 0, perf_10 = 0;
  CHECK_CUDA(cudaDeviceCanAccessPeer(&can_01, 0, 1));
  CHECK_CUDA(cudaDeviceCanAccessPeer(&can_10, 1, 0));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&acc_01, cudaDevP2PAttrAccessSupported, 0, 1));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&acc_10, cudaDevP2PAttrAccessSupported, 1, 0));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&atom_01, cudaDevP2PAttrNativeAtomicSupported, 0, 1));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&atom_10, cudaDevP2PAttrNativeAtomicSupported, 1, 0));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&perf_01, cudaDevP2PAttrPerformanceRank, 0, 1));
  CHECK_CUDA(cudaDeviceGetP2PAttribute(&perf_10, cudaDevP2PAttrPerformanceRank, 1, 0));

  if (!can_01 || !can_10) {
    fprintf(stderr, "ERROR: Bidirectional P2P not supported (0->1=%d, 1->0=%d)\n", can_01, can_10);
    return 1;
  }

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaDeviceEnablePeerAccess(1, 0));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaDeviceEnablePeerAccess(0, 0));

  cudaStream_t stream[2];
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamCreateWithFlags(&stream[0], cudaStreamNonBlocking));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamCreateWithFlags(&stream[1], cudaStreamNonBlocking));

  printf("=== Test 1: p2p_topology_probe ===\n");
  printf("device_count=%d driver=%d runtime=%d\n", dev_count, driver_ver, runtime_ver);
  for (int d = 0; d < 2; ++d) {
    printf("gpu%d: name=\"%s\" cc=%d.%d sms=%d coop=%d mem_gb=%.2f\n",
           d, prop[d].name, prop[d].major, prop[d].minor,
           prop[d].multiProcessorCount, prop[d].cooperativeLaunch,
           static_cast<double>(prop[d].totalGlobalMem) / (1024.0 * 1024.0 * 1024.0));
  }
  printf("p2p_0_to_1: can_access=%d access_attr=%d native_atomic=%d perf_rank=%d\n",
         can_01, acc_01, atom_01, perf_01);
  printf("p2p_1_to_0: can_access=%d access_attr=%d native_atomic=%d perf_rank=%d\n",
         can_10, acc_10, atom_10, perf_10);

  // Common small error/timeout counters
  unsigned long long *d_to0 = nullptr, *d_to1 = nullptr, *d_err1 = nullptr, *d_err2 = nullptr;
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMalloc(&d_to0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMalloc(&d_to1, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMalloc(&d_err1, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMalloc(&d_err2, sizeof(unsigned long long)));

  // -------------------------------------------------------------------------
  // Test 2: mp_sys_cross_gpu_u32 (Positive Control for P_M1 ClauseGenericSys)
  // 32 pairs x 4096 rounds each for pull, push, and split-push = 393,216 trials
  // -------------------------------------------------------------------------
  const uint32_t mp_pairs = 32;
  const uint32_t mp_rounds_each = 4096;  // 32 * 4096 = 131,072 per mode -> 393,216 total
  uint32_t *mp_pay0 = nullptr, *mp_pay1 = nullptr;
  uint32_t *mp_rdy0 = nullptr, *mp_rdy1 = nullptr;
  uint32_t *mp_ack0 = nullptr, *mp_ack1 = nullptr;

  const size_t mp_pay_bytes = static_cast<size_t>(mp_pairs) * NEG_GPU_PAIR_STRIDE * sizeof(uint32_t);
  const size_t mp_flg_bytes = static_cast<size_t>(mp_pairs) * 32 * sizeof(uint32_t);
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMalloc(&mp_pay0, mp_pay_bytes));
  CHECK_CUDA(cudaMalloc(&mp_rdy0, mp_flg_bytes));
  CHECK_CUDA(cudaMalloc(&mp_ack0, mp_flg_bytes));
  CHECK_CUDA(cudaMemset(mp_pay0, 0, mp_pay_bytes));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMalloc(&mp_pay1, mp_pay_bytes));
  CHECK_CUDA(cudaMalloc(&mp_rdy1, mp_flg_bytes));
  CHECK_CUDA(cudaMalloc(&mp_ack1, mp_flg_bytes));
  CHECK_CUDA(cudaMemset(mp_pay1, 0, mp_pay_bytes));

  MpSubResult sys_pull = run_mp_sys_subtest(
      stream[0], stream[1], mp_pay0, mp_rdy0, mp_ack0, d_err1, d_to0, d_to1,
      0, 0, mp_pairs, mp_rounds_each, 0xA5A50000u);
  MpSubResult sys_push = run_mp_sys_subtest(
      stream[0], stream[1], mp_pay1, mp_rdy1, mp_ack1, d_err1, d_to0, d_to1,
      1, 1, mp_pairs, mp_rounds_each, 0x5A5A0000u);
  MpSubResult sys_split = run_mp_sys_subtest(
      stream[0], stream[1], mp_pay1, mp_rdy0, mp_ack1, d_err1, d_to0, d_to1,
      0, 1, mp_pairs, mp_rounds_each, 0x3C3C0000u);

  uint64_t sys_total_trials = sys_pull.total_trials + sys_push.total_trials + sys_split.total_trials;
  uint64_t sys_total_words = sys_pull.words_checked + sys_push.words_checked + sys_split.words_checked;
  unsigned long long sys_total_stale = sys_pull.stale_reads + sys_push.stale_reads + sys_split.stale_reads;
  unsigned long long sys_total_to = sys_pull.prod_timeouts + sys_pull.cons_timeouts +
                                    sys_push.prod_timeouts + sys_push.cons_timeouts +
                                    sys_split.prod_timeouts + sys_split.cons_timeouts;

  printf("\n=== Test 2: mp_sys_cross_gpu_u32 ===\n");
  printf("pull:       trials=%llu words=%llu stale=%llu timeouts=%llu\n",
         (unsigned long long)sys_pull.total_trials, (unsigned long long)sys_pull.words_checked,
         sys_pull.stale_reads, sys_pull.prod_timeouts + sys_pull.cons_timeouts);
  printf("push:       trials=%llu words=%llu stale=%llu timeouts=%llu\n",
         (unsigned long long)sys_push.total_trials, (unsigned long long)sys_push.words_checked,
         sys_push.stale_reads, sys_push.prod_timeouts + sys_push.cons_timeouts);
  printf("split_push: trials=%llu words=%llu stale=%llu timeouts=%llu\n",
         (unsigned long long)sys_split.total_trials, (unsigned long long)sys_split.words_checked,
         sys_split.stale_reads, sys_split.prod_timeouts + sys_split.cons_timeouts);
  printf("total:      trials=%llu words=%llu stale=%llu timeouts=%llu status=%s\n",
         (unsigned long long)sys_total_trials, (unsigned long long)sys_total_words,
         sys_total_stale, sys_total_to,
         (sys_total_stale == 0 && sys_total_to == 0) ? "PASS" : "FAIL");

  // -------------------------------------------------------------------------
  // Test 3: neg_gpu_scope_cross_gpu (Negative Control: .gpu scope across GPUs)
  // Tests Pull, Push, and Split-Push (payload GPU 1, ready flag GPU 0)
  // -------------------------------------------------------------------------
  const uint32_t neg_gpu_rounds = 4096;  // 32 * 4096 = 131,072 trials per placement
  MpSubResult gpu_pull = run_neg_gpu_subtest(
      stream[0], stream[1], mp_pay0, mp_rdy0, mp_ack0, d_err1, d_to0, d_to1,
      0, 0, 0, mp_pairs, neg_gpu_rounds, 0xD1110000u);
  MpSubResult gpu_push = run_neg_gpu_subtest(
      stream[0], stream[1], mp_pay1, mp_rdy1, mp_ack1, d_err1, d_to0, d_to1,
      1, 1, 1, mp_pairs, neg_gpu_rounds, 0xD2220000u);
  MpSubResult gpu_split = run_neg_gpu_subtest(
      stream[0], stream[1], mp_pay1, mp_rdy0, mp_ack1, d_err1, d_to0, d_to1,
      1, 0, 1, mp_pairs, neg_gpu_rounds, 0xD3330000u);

  printf("\n=== Test 3: neg_gpu_scope_cross_gpu ===\n");
  printf("pull:       trials=%llu words=%llu stale=%llu prod_to=%llu cons_to=%llu\n",
         (unsigned long long)gpu_pull.total_trials, (unsigned long long)gpu_pull.words_checked,
         gpu_pull.stale_reads, gpu_pull.prod_timeouts, gpu_pull.cons_timeouts);
  printf("push:       trials=%llu words=%llu stale=%llu prod_to=%llu cons_to=%llu\n",
         (unsigned long long)gpu_push.total_trials, (unsigned long long)gpu_push.words_checked,
         gpu_push.stale_reads, gpu_push.prod_timeouts, gpu_push.cons_timeouts);
  printf("split_push: trials=%llu words=%llu stale=%llu prod_to=%llu cons_to=%llu\n",
         (unsigned long long)gpu_split.total_trials, (unsigned long long)gpu_split.words_checked,
         gpu_split.stale_reads, gpu_split.prod_timeouts, gpu_split.cons_timeouts);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaFree(mp_pay0));
  CHECK_CUDA(cudaFree(mp_rdy0));
  CHECK_CUDA(cudaFree(mp_ack0));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaFree(mp_pay1));
  CHECK_CUDA(cudaFree(mp_rdy1));
  CHECK_CUDA(cudaFree(mp_ack1));

  // -------------------------------------------------------------------------
  // Test 4: neg_unsettled_cta_release (Trap 1 — Missing CGpuSettle)
  // -------------------------------------------------------------------------
  const uint32_t uns_groups = 32;
  const uint32_t uns_rounds = 1024;  // 32 * 1024 = 32,768 trials (262,144 CTA1 words)
  uint32_t *u_p0 = nullptr, *u_p1 = nullptr, *u_rdy = nullptr, *u_ack = nullptr;
  uint32_t *u_c1done = nullptr, *u_next = nullptr;
  const size_t u_p_bytes = static_cast<size_t>(uns_groups) * UNSETTLED_WORDS * 32 * sizeof(uint32_t);
  const size_t u_f_bytes = static_cast<size_t>(uns_groups) * 32 * sizeof(uint32_t);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMalloc(&u_p0, u_p_bytes));
  CHECK_CUDA(cudaMalloc(&u_p1, u_p_bytes));
  CHECK_CUDA(cudaMalloc(&u_rdy, u_f_bytes));
  CHECK_CUDA(cudaMalloc(&u_ack, u_f_bytes));
  CHECK_CUDA(cudaMalloc(&u_c1done, u_f_bytes));
  CHECK_CUDA(cudaMalloc(&u_next, u_f_bytes));
  CHECK_CUDA(cudaMemset(u_p0, 0, u_p_bytes));
  CHECK_CUDA(cudaMemset(u_p1, 0, u_p_bytes));
  CHECK_CUDA(cudaMemset(u_rdy, 0, u_f_bytes));
  CHECK_CUDA(cudaMemset(u_ack, 0, u_f_bytes));
  CHECK_CUDA(cudaMemset(u_c1done, 0, u_f_bytes));
  CHECK_CUDA(cudaMemset(u_next, 0, u_f_bytes));
  CHECK_CUDA(cudaMemset(d_to0, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemset(d_err1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_err2, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_to1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(0));
  kernel_neg_unsettled_producer<<<uns_groups * 2, 32, 0, stream[0]>>>(
      u_p0, u_p1, u_rdy, u_ack, u_c1done, u_next, d_to0, uns_rounds);
  CHECK_CUDA(cudaSetDevice(1));
  kernel_neg_unsettled_consumer<<<uns_groups, 32, 0, stream[1]>>>(
      u_p0, u_p1, u_rdy, u_ack, d_err1, d_err2, d_to1, uns_rounds);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(stream[0]));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(stream[1]));

  unsigned long long uns_err0 = 0, uns_err1 = 0, uns_to0 = 0, uns_to1 = 0;
  CHECK_CUDA(cudaMemcpy(&uns_err0, d_err1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&uns_err1, d_err2, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&uns_to1, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&uns_to0, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  printf("\n=== Test 4: neg_unsettled_cta_release ===\n");
  printf("groups=%u rounds=%u total_trials=%llu words_per_slice=%llu\n",
         uns_groups, uns_rounds,
         (unsigned long long)uns_groups * uns_rounds,
         (unsigned long long)uns_groups * uns_rounds * UNSETTLED_WORDS);
  printf("cta0_settled_mismatches=%llu cta1_unsettled_stale_reads=%llu timeouts=%llu expected_failure_observed=%s\n",
         uns_err0, uns_err1, uns_to0 + uns_to1, (uns_err1 > 0) ? "true" : "false");

  CHECK_CUDA(cudaFree(u_p0));
  CHECK_CUDA(cudaFree(u_p1));
  CHECK_CUDA(cudaFree(u_rdy));
  CHECK_CUDA(cudaFree(u_ack));
  CHECK_CUDA(cudaFree(u_c1done));
  CHECK_CUDA(cudaFree(u_next));

  // -------------------------------------------------------------------------
  // Test 5: twoshot_allreduce_2gpu (16 back-to-back cooperative launches, P_M2)
  // -------------------------------------------------------------------------
  const uint32_t TS_LAUNCHES = 16;
  const uint32_t TS_N = 65536;
  const uint32_t TS_HALF = TS_N / 2;
  const uint32_t TS_CTAS = 32;
  const uint32_t TS_THREADS = 256;

  uint32_t *ts_in_u32[2], *ts_rs_u32[2], *ts_out_u32_hist[2];
  float *ts_in_f32[2], *ts_rs_f32[2], *ts_out_f32_hist[2];
  uint32_t *ts_sig[2], *ts_garr[2], *ts_ggen[2];

  for (int d = 0; d < 2; ++d) {
    CHECK_CUDA(cudaSetDevice(d));
    int max_active = 0;
    CHECK_CUDA(cudaOccupancyMaxActiveBlocksPerMultiprocessor(
        &max_active, kernel_twoshot_allreduce_2gpu, TS_THREADS, 0));
    if (static_cast<int>(TS_CTAS) > max_active * prop[d].multiProcessorCount) {
      fprintf(stderr, "ERROR: Cooperative grid %u exceeds capacity %d on GPU %d\n",
              TS_CTAS, max_active * prop[d].multiProcessorCount, d);
      return 1;
    }
    CHECK_CUDA(cudaMalloc(&ts_in_u32[d], TS_N * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&ts_rs_u32[d], TS_HALF * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&ts_out_u32_hist[d], static_cast<size_t>(TS_LAUNCHES) * TS_N * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&ts_in_f32[d], TS_N * sizeof(float)));
    CHECK_CUDA(cudaMalloc(&ts_rs_f32[d], TS_HALF * sizeof(float)));
    CHECK_CUDA(cudaMalloc(&ts_out_f32_hist[d], static_cast<size_t>(TS_LAUNCHES) * TS_N * sizeof(float)));
    CHECK_CUDA(cudaMalloc(&ts_sig[d], 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&ts_garr[d], 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&ts_ggen[d], 32 * sizeof(uint32_t)));

    // Zero signal & grid barrier buffers ONCE before launch 0 (NEVER reset between launches!)
    CHECK_CUDA(cudaMemset(ts_sig[d], 0, 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(ts_garr[d], 0, 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(ts_ggen[d], 0, 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset((d == 0) ? d_to0 : d_to1, 0, sizeof(unsigned long long)));
    CHECK_CUDA(cudaDeviceSynchronize());
  }

  // Enqueue ALL 16 back-to-back launches on both GPUs with ZERO host sync or signal reset!
  dim3 ts_grid(TS_CTAS, 1, 1);
  dim3 ts_block(TS_THREADS, 1, 1);
  for (uint32_t gen = 0; gen < TS_LAUNCHES; ++gen) {
    uint32_t r0 = 0, r1 = 1, g = gen, n_arg = TS_N;
    void* args0[] = {
        &r0, &g, &n_arg,
        &ts_in_u32[0], &ts_in_u32[1], &ts_rs_u32[0], &ts_rs_u32[1], &ts_out_u32_hist[0],
        &ts_in_f32[0], &ts_in_f32[1], &ts_rs_f32[0], &ts_rs_f32[1], &ts_out_f32_hist[0],
        &ts_sig[0], &ts_sig[1], &ts_garr[0], &ts_ggen[0], &d_to0
    };
    void* args1[] = {
        &r1, &g, &n_arg,
        &ts_in_u32[1], &ts_in_u32[0], &ts_rs_u32[1], &ts_rs_u32[0], &ts_out_u32_hist[1],
        &ts_in_f32[1], &ts_in_f32[0], &ts_rs_f32[1], &ts_rs_f32[0], &ts_out_f32_hist[1],
        &ts_sig[1], &ts_sig[0], &ts_garr[1], &ts_ggen[1], &d_to1
    };
    CHECK_CUDA(cudaSetDevice(0));
    CHECK_CUDA(cudaLaunchCooperativeKernel(
        (void*)kernel_twoshot_allreduce_2gpu, ts_grid, ts_block, args0, 0, stream[0]));
    CHECK_CUDA(cudaSetDevice(1));
    CHECK_CUDA(cudaLaunchCooperativeKernel(
        (void*)kernel_twoshot_allreduce_2gpu, ts_grid, ts_block, args1, 0, stream[1]));
  }

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(stream[0]));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(stream[1]));

  unsigned long long ts_to0 = 0, ts_to1 = 0;
  uint32_t final_sig0 = 0, final_sig1 = 0;
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&ts_to0, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&final_sig0, ts_sig[0], sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemcpy(&ts_to1, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&final_sig1, ts_sig[1], sizeof(uint32_t), cudaMemcpyDeviceToHost));

  std::vector<uint32_t> h_u32_0(static_cast<size_t>(TS_LAUNCHES) * TS_N);
  std::vector<uint32_t> h_u32_1(static_cast<size_t>(TS_LAUNCHES) * TS_N);
  std::vector<float> h_f32_0(static_cast<size_t>(TS_LAUNCHES) * TS_N);
  std::vector<float> h_f32_1(static_cast<size_t>(TS_LAUNCHES) * TS_N);
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(h_u32_0.data(), ts_out_u32_hist[0], h_u32_0.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_f32_0.data(), ts_out_f32_hist[0], h_f32_0.size() * sizeof(float), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemcpy(h_u32_1.data(), ts_out_u32_hist[1], h_u32_1.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_f32_1.data(), ts_out_f32_hist[1], h_f32_1.size() * sizeof(float), cudaMemcpyDeviceToHost));

  const double u_f32 = std::ldexp(1.0, -24);
  const double gamma_1 = u_f32 / (1.0 - u_f32);
  uint64_t ts_u32_mismatches = 0;
  uint64_t ts_f32_exact_mismatches = 0;
  uint64_t ts_f32_higham_violations = 0;
  uint64_t ts_f32_rank_disagreements = 0;
  double ts_max_ratio = 0.0;

  for (uint32_t gen = 0; gen < TS_LAUNCHES; ++gen) {
    for (uint32_t i = 0; i < TS_N; ++i) {
      size_t off = static_cast<size_t>(gen) * TS_N + i;
      uint32_t exp_u = twoshot_input_u32(gen, 0, i) + twoshot_input_u32(gen, 1, i);
      if (h_u32_0[off] != exp_u) ts_u32_mismatches++;
      if (h_u32_1[off] != exp_u) ts_u32_mismatches++;

      float x0 = twoshot_input_f32(gen, 0, i);
      float x1 = twoshot_input_f32(gen, 1, i);
      float exp_f = x0 + x1;
      double exact = static_cast<double>(x0) + static_cast<double>(x1);
      double bound = gamma_1 * (std::fabs(static_cast<double>(x0)) + std::fabs(static_cast<double>(x1)));
      if (h_f32_0[off] != h_f32_1[off]) ts_f32_rank_disagreements++;
      for (int r = 0; r < 2; ++r) {
        float got = (r == 0) ? h_f32_0[off] : h_f32_1[off];
        if (got != exp_f) ts_f32_exact_mismatches++;
        double err = std::fabs(static_cast<double>(got) - exact);
        if (!std::isfinite(got) || err > bound) ts_f32_higham_violations++;
        if (bound > 0.0) {
          double ratio = err / bound;
          if (ratio > ts_max_ratio) ts_max_ratio = ratio;
        }
      }
    }
  }

  printf("\n=== Test 5: twoshot_allreduce_2gpu ===\n");
  printf("launches=%u elements_per_launch=%u total_rank_elements=%llu final_signals=(%u,%u)\n",
         TS_LAUNCHES, TS_N, (unsigned long long)TS_LAUNCHES * TS_N * 2ULL, final_sig0, final_sig1);
  printf("u32_mismatches=%llu f32_exact_mismatches=%llu f32_higham_violations=%llu f32_rank_disagreements=%llu max_higham_ratio=%.6e timeouts=%llu status=%s\n",
         (unsigned long long)ts_u32_mismatches,
         (unsigned long long)ts_f32_exact_mismatches,
         (unsigned long long)ts_f32_higham_violations,
         (unsigned long long)ts_f32_rank_disagreements,
         ts_max_ratio, ts_to0 + ts_to1,
         (ts_u32_mismatches == 0 && ts_f32_exact_mismatches == 0 &&
          ts_f32_higham_violations == 0 && ts_f32_rank_disagreements == 0 &&
          (ts_to0 + ts_to1) == 0 &&
          final_sig0 == 3u * TS_LAUNCHES && final_sig1 == 3u * TS_LAUNCHES) ? "PASS" : "FAIL");

  for (int d = 0; d < 2; ++d) {
    CHECK_CUDA(cudaSetDevice(d));
    CHECK_CUDA(cudaFree(ts_in_u32[d]));
    CHECK_CUDA(cudaFree(ts_rs_u32[d]));
    CHECK_CUDA(cudaFree(ts_out_u32_hist[d]));
    CHECK_CUDA(cudaFree(ts_in_f32[d]));
    CHECK_CUDA(cudaFree(ts_rs_f32[d]));
    CHECK_CUDA(cudaFree(ts_out_f32_hist[d]));
    CHECK_CUDA(cudaFree(ts_sig[d]));
    CHECK_CUDA(cudaFree(ts_garr[d]));
    CHECK_CUDA(cudaFree(ts_ggen[d]));
  }

  // -------------------------------------------------------------------------
  // Test 6: pipelined_gemm_rs_2gpu (T=64 tiles, ZERO whole-GPU barrier)
  // -------------------------------------------------------------------------
  const size_t pipe_elems = static_cast<size_t>(PIPE_TILES) * TILE_ELEMS;
  float *p_cloc[2], *p_crs[2];
  uint32_t *p_uloc[2], *p_urs[2], *p_sig[2], *p_exit[2];

  for (int d = 0; d < 2; ++d) {
    CHECK_CUDA(cudaSetDevice(d));
    CHECK_CUDA(cudaMalloc(&p_cloc[d], pipe_elems * sizeof(float)));
    CHECK_CUDA(cudaMalloc(&p_crs[d], pipe_elems * sizeof(float)));
    CHECK_CUDA(cudaMalloc(&p_uloc[d], pipe_elems * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&p_urs[d], pipe_elems * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&p_sig[d], PIPE_TILES * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMalloc(&p_exit[d], PIPE_TILES * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(p_crs[d], 0, pipe_elems * sizeof(float)));
    CHECK_CUDA(cudaMemset(p_urs[d], 0, pipe_elems * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(p_sig[d], 0, PIPE_TILES * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(p_exit[d], 0, PIPE_TILES * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset((d == 0) ? d_to0 : d_to1, 0, sizeof(unsigned long long)));
    CHECK_CUDA(cudaDeviceSynchronize());
  }

  CHECK_CUDA(cudaSetDevice(0));
  kernel_pipelined_gemm_rs_2gpu<<<PIPE_CTAS, TILE_ELEMS, 0, stream[0]>>>(
      0u, p_cloc[0], p_cloc[1], p_uloc[0], p_uloc[1], p_crs[0], p_urs[0],
      p_sig[0], p_sig[1], p_exit[0], p_exit[1], d_to0);
  CHECK_CUDA(cudaSetDevice(1));
  kernel_pipelined_gemm_rs_2gpu<<<PIPE_CTAS, TILE_ELEMS, 0, stream[1]>>>(
      1u, p_cloc[1], p_cloc[0], p_uloc[1], p_uloc[0], p_crs[1], p_urs[1],
      p_sig[1], p_sig[0], p_exit[1], p_exit[0], d_to1);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(stream[0]));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(stream[1]));

  unsigned long long pipe_to0 = 0, pipe_to1 = 0;
  std::vector<float> h_crs0(pipe_elems), h_crs1(pipe_elems);
  std::vector<uint32_t> h_urs0(pipe_elems), h_urs1(pipe_elems);
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&pipe_to0, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_crs0.data(), p_crs[0], pipe_elems * sizeof(float), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_urs0.data(), p_urs[0], pipe_elems * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemcpy(&pipe_to1, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_crs1.data(), p_crs[1], pipe_elems * sizeof(float), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_urs1.data(), p_urs[1], pipe_elems * sizeof(uint32_t), cudaMemcpyDeviceToHost));

  uint64_t pipe_u32_mismatches = 0;
  uint64_t pipe_f32_mismatches = 0;
  for (uint32_t t = 0; t < PIPE_TILES; ++t) {
    uint32_t owner = t & 1u;
    for (uint32_t e = 0; e < TILE_ELEMS; ++e) {
      uint32_t row = e / TILE_N;
      uint32_t col = e % TILE_N;
      float acc0 = 0.0f, acc1 = 0.0f;
      for (uint32_t k = 0; k < TILE_K; ++k) {
        acc0 += pipe_a_elem(0, t, row, k) * pipe_b_elem(0, t, k, col);
        acc1 += pipe_a_elem(1, t, row, k) * pipe_b_elem(1, t, k, col);
      }
      float exp_f = acc0 + acc1;  // exact multiples of 1/16 -> 0 rounding error!
      uint32_t exp_u = pipe_u32_tile_elem(0, t, e) + pipe_u32_tile_elem(1, t, e);
      size_t idx = static_cast<size_t>(t) * TILE_ELEMS + e;
      float got_f = (owner == 0) ? h_crs0[idx] : h_crs1[idx];
      uint32_t got_u = (owner == 0) ? h_urs0[idx] : h_urs1[idx];
      if (got_u != exp_u) pipe_u32_mismatches++;
      if (got_f != exp_f) pipe_f32_mismatches++;
    }
  }

  printf("\n=== Test 6: pipelined_gemm_rs_2gpu ===\n");
  printf("tiles=%u tile_shape=16x16x64 ctas_per_gpu=%u grid_barriers_between_tiles=0 total_elements=%llu\n",
         PIPE_TILES, PIPE_CTAS, (unsigned long long)pipe_elems);
  printf("u32_mismatches=%llu f32_mismatches=%llu timeouts=%llu status=%s\n",
         (unsigned long long)pipe_u32_mismatches,
         (unsigned long long)pipe_f32_mismatches,
         pipe_to0 + pipe_to1,
         (pipe_u32_mismatches == 0 && pipe_f32_mismatches == 0 && (pipe_to0 + pipe_to1) == 0)
             ? "PASS" : "FAIL");

  for (int d = 0; d < 2; ++d) {
    CHECK_CUDA(cudaSetDevice(d));
    CHECK_CUDA(cudaFree(p_cloc[d]));
    CHECK_CUDA(cudaFree(p_crs[d]));
    CHECK_CUDA(cudaFree(p_uloc[d]));
    CHECK_CUDA(cudaFree(p_urs[d]));
    CHECK_CUDA(cudaFree(p_sig[d]));
    CHECK_CUDA(cudaFree(p_exit[d]));
  }

  // -------------------------------------------------------------------------
  // Test 7: neg_missing_exit_bracket (Trap 4 — Missing Exit Bracket)
  // -------------------------------------------------------------------------
  const uint32_t ex_pairs = 32;
  const uint32_t ex_rounds = 1024;  // 32,768 trials, 524,288 words
  uint32_t *ex_buf = nullptr, *ex_rdy = nullptr, *ex_ack = nullptr;
  const size_t ex_buf_bytes = static_cast<size_t>(ex_pairs) * EXIT_NEG_WORDS * 32 * sizeof(uint32_t);
  const size_t ex_flg_bytes = static_cast<size_t>(ex_pairs) * 32 * sizeof(uint32_t);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMalloc(&ex_buf, ex_buf_bytes));
  CHECK_CUDA(cudaMalloc(&ex_rdy, ex_flg_bytes));
  CHECK_CUDA(cudaMalloc(&ex_ack, ex_flg_bytes));
  CHECK_CUDA(cudaMemset(ex_buf, 0, ex_buf_bytes));
  CHECK_CUDA(cudaMemset(ex_rdy, 0, ex_flg_bytes));
  CHECK_CUDA(cudaMemset(ex_ack, 0, ex_flg_bytes));
  CHECK_CUDA(cudaMemset(d_to0, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMemset(d_err1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_err2, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMemset(d_to1, 0, sizeof(unsigned long long)));
  CHECK_CUDA(cudaDeviceSynchronize());

  CHECK_CUDA(cudaSetDevice(0));
  kernel_neg_missing_exit_rank0<<<ex_pairs, 32, 0, stream[0]>>>(
      ex_buf, ex_rdy, ex_ack, d_to0, ex_rounds);
  CHECK_CUDA(cudaSetDevice(1));
  kernel_neg_missing_exit_rank1<<<ex_pairs, 32, 0, stream[1]>>>(
      ex_buf, ex_rdy, ex_ack, d_err1, d_err2, d_to1, ex_rounds);

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaStreamSynchronize(stream[0]));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaStreamSynchronize(stream[1]));

  unsigned long long ex_poison = 0, ex_other = 0, ex_to0 = 0, ex_to1 = 0;
  CHECK_CUDA(cudaMemcpy(&ex_poison, d_err1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&ex_other, d_err2, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&ex_to1, d_to1, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMemcpy(&ex_to0, d_to0, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  printf("\n=== Test 7: neg_missing_exit_bracket ===\n");
  printf("pairs=%u rounds=%u total_trials=%llu words_checked=%llu\n",
         ex_pairs, ex_rounds,
         (unsigned long long)ex_pairs * ex_rounds,
         (unsigned long long)ex_pairs * ex_rounds * EXIT_NEG_WORDS);
  printf("poisoned_deadbeef_reads=%llu other_corrupted_reads=%llu timeouts=%llu expected_failure_observed=%s\n",
         ex_poison, ex_other, ex_to0 + ex_to1,
         ((ex_poison + ex_other) > 0) ? "true" : "false");

  CHECK_CUDA(cudaFree(ex_buf));
  CHECK_CUDA(cudaFree(ex_rdy));
  CHECK_CUDA(cudaFree(ex_ack));

  // -------------------------------------------------------------------------
  // Test 8: atom_add_sys_cross_gpu_f32 (Cross-GPU atom.sys.global.add.f32)
  // -------------------------------------------------------------------------
  const uint32_t ATOM_TRIALS = 8;
  float *d_atom_buf = nullptr, *d_sink0 = nullptr, *d_sink1 = nullptr;
  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaMalloc(&d_atom_buf, ATOM_ELEMS * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&d_sink0, sizeof(float)));
  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaMalloc(&d_sink1, sizeof(float)));

  // Precompute exact f64 sum & Higham gamma(K-1) * sum_abs per element
  const double gamma_km1 = ((ATOM_TOTAL_K - 1) * u_f32) / (1.0 - (ATOM_TOTAL_K - 1) * u_f32);
  std::vector<double> exact_sum(ATOM_ELEMS, 0.0);
  std::vector<double> sum_abs(ATOM_ELEMS, 0.0);
  for (uint32_t i = 0; i < ATOM_ELEMS; ++i) {
    double s = 0.0, sa = 0.0;
    for (uint32_t r = 0; r < 2; ++r) {
      for (uint32_t c = 0; c < ATOM_CTAS_PER_GPU; ++c) {
        double v = static_cast<double>(atom_contrib_f32(r, c, i));
        s += v;
        sa += std::fabs(v);
      }
    }
    exact_sum[i] = s;
    sum_abs[i] = sa;
  }

  std::vector<float> h_atom(ATOM_ELEMS);
  std::vector<uint32_t> first_bits(ATOM_ELEMS, 0);
  std::vector<bool> bit_varied(ATOM_ELEMS, false);

  uint64_t atom_nonfinite = 0;
  uint64_t atom_violations = 0;
  double atom_max_abs_err = 0.0;
  double atom_max_ratio = 0.0;
  double atom_min_env = 1e300;
  double atom_max_env = 0.0;

  for (uint32_t tr = 0; tr < ATOM_TRIALS; ++tr) {
    CHECK_CUDA(cudaSetDevice(0));
    CHECK_CUDA(cudaMemset(d_atom_buf, 0, ATOM_ELEMS * sizeof(float)));
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaSetDevice(1));
    CHECK_CUDA(cudaDeviceSynchronize());

    CHECK_CUDA(cudaSetDevice(0));
    kernel_atom_add_sys_f32<<<ATOM_CTAS_PER_GPU, ATOM_THREADS, 0, stream[0]>>>(
        d_atom_buf, 0u, tr + 1u, d_sink0);
    CHECK_CUDA(cudaSetDevice(1));
    kernel_atom_add_sys_f32<<<ATOM_CTAS_PER_GPU, ATOM_THREADS, 0, stream[1]>>>(
        d_atom_buf, 1u, tr + 101u, d_sink1);

    CHECK_CUDA(cudaSetDevice(0));
    CHECK_CUDA(cudaStreamSynchronize(stream[0]));
    CHECK_CUDA(cudaSetDevice(1));
    CHECK_CUDA(cudaStreamSynchronize(stream[1]));

    CHECK_CUDA(cudaSetDevice(0));
    CHECK_CUDA(cudaMemcpy(h_atom.data(), d_atom_buf, ATOM_ELEMS * sizeof(float), cudaMemcpyDeviceToHost));

    for (uint32_t i = 0; i < ATOM_ELEMS; ++i) {
      float got = h_atom[i];
      uint32_t bits = 0;
      std::memcpy(&bits, &got, sizeof(uint32_t));
      if (tr == 0) {
        first_bits[i] = bits;
      } else if (bits != first_bits[i]) {
        bit_varied[i] = true;
      }
      double env = gamma_km1 * sum_abs[i];
      if (env < atom_min_env) atom_min_env = env;
      if (env > atom_max_env) atom_max_env = env;
      if (!std::isfinite(got)) {
        atom_nonfinite++;
        atom_violations++;
      } else {
        double err = std::fabs(static_cast<double>(got) - exact_sum[i]);
        if (err > atom_max_abs_err) atom_max_abs_err = err;
        if (err > env) atom_violations++;
        if (env > 0.0) {
          double ratio = err / env;
          if (ratio > atom_max_ratio) atom_max_ratio = ratio;
        }
      }
    }
  }

  uint32_t varied_count = 0;
  for (uint32_t i = 0; i < ATOM_ELEMS; ++i) {
    if (bit_varied[i]) varied_count++;
  }

  printf("\n=== Test 8: atom_add_sys_cross_gpu_f32 ===\n");
  printf("elements=%u ctas_per_gpu=%u updates_per_elem_K=%u trials=%u total_checks=%llu\n",
         ATOM_ELEMS, ATOM_CTAS_PER_GPU, ATOM_TOTAL_K, ATOM_TRIALS,
         (unsigned long long)ATOM_ELEMS * ATOM_TRIALS);
  printf("nonfinite=%llu envelope_violations=%llu max_abs_err=%.12e min_env=%.12e max_env=%.12e max_ratio=%.12e varied_bit_elems=%u status=%s\n",
         (unsigned long long)atom_nonfinite,
         (unsigned long long)atom_violations,
         atom_max_abs_err, atom_min_env, atom_max_env, atom_max_ratio,
         varied_count,
         (atom_nonfinite == 0 && atom_violations == 0) ? "PASS" : "FAIL");

  CHECK_CUDA(cudaSetDevice(0));
  CHECK_CUDA(cudaFree(d_atom_buf));
  CHECK_CUDA(cudaFree(d_sink0));
  CHECK_CUDA(cudaFree(d_to0));
  CHECK_CUDA(cudaStreamDestroy(stream[0]));

  CHECK_CUDA(cudaSetDevice(1));
  CHECK_CUDA(cudaFree(d_sink1));
  CHECK_CUDA(cudaFree(d_to1));
  CHECK_CUDA(cudaFree(d_err1));
  CHECK_CUDA(cudaFree(d_err2));
  CHECK_CUDA(cudaStreamDestroy(stream[1]));

  return 0;
}
