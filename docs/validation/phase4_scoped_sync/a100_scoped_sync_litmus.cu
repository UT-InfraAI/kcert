// Phase 4B Live A100 Scoped Acquire/Release & DRF-RA Litmus Harness
// Tests:
//   1. Inter-CTA Message Passing: st.release.gpu.global.u32 + ld.acquire.gpu.global.u32
//   2. Inter-CTA 64-bit Message Passing: st.release.gpu.global.u64 + ld.acquire.gpu.global.u64
//   3. Multi-hop Stream-K-style 4-CTA chain: fence.acq_rel.gpu + st.relaxed.gpu / ld.relaxed.gpu
//   4. System-scope Message Passing: st.release.sys.global.u32 + ld.acquire.sys.global.u32
//      and fence.acq_rel.sys + st.relaxed.sys / ld.relaxed.sys
//   5. Negative Control A: st.relaxed.gpu / ld.relaxed.gpu flag with plain cached payload (NO acq/rel)
//   6. Negative Control B: st.release.cta / ld.acquire.cta across distinct CTAs (bounded spin)
//
// Build (sm_80):
//   nvcc -arch=sm_80 -O3 a100_scoped_sync_litmus.cu -o a100_scoped_sync_litmus

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK_CUDA(call)                                                      \
  do {                                                                        \
    cudaError_t err__ = (call);                                               \
    if (err__ != cudaSuccess) {                                               \
      fprintf(stderr, "CUDA error %d (%s) at %s:%d\n", (int)err__,            \
              cudaGetErrorString(err__), __FILE__, __LINE__);                 \
      exit(1);                                                                \
    }                                                                         \
  } while (0)

// Inline PTX helpers (explicitly aligned 32-bit / 64-bit global addresses).

__device__ __forceinline__ uint32_t get_smid() {
  uint32_t smid;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  return smid;
}

__device__ __forceinline__ void st_plain_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_plain_ca_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_release_cta_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.cta.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_acquire_cta_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.cta.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_release_gpu_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_acquire_gpu_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_release_gpu_u64(uint64_t* p, uint64_t v) {
  asm volatile("st.release.gpu.global.u64 [%0], %1;" :: "l"(p), "l"(v) : "memory");
}

__device__ __forceinline__ uint64_t ld_acquire_gpu_u64(const uint64_t* p) {
  uint64_t v;
  asm volatile("ld.acquire.gpu.global.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_release_sys_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_acquire_sys_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_relaxed_gpu_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_relaxed_gpu_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void st_relaxed_sys_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_relaxed_sys_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

__device__ __forceinline__ void fence_acq_rel_gpu() {
  asm volatile("fence.acq_rel.gpu;" ::: "memory");
}

__device__ __forceinline__ void fence_acq_rel_sys() {
  asm volatile("fence.acq_rel.sys;" ::: "memory");
}

// Stride in uint32_t elements so each pair's payload & flags sit on distinct
// 128-byte cache lines (32 uint32_t = 128 bytes).
static constexpr uint32_t PAIR_STRIDE_U32 = 256;
static constexpr uint32_t PAYLOAD_WORDS = 8;

// ---------------------------------------------------------------------------
// Test 1: Inter-CTA Message Passing (st.release.gpu.u32 + ld.acquire.gpu.u32)
// ---------------------------------------------------------------------------
__global__ void kernel_mp_gpu_u32(uint32_t* buf, uint32_t* flags_ready,
                                  uint32_t* flags_ack, uint32_t* smids,
                                  unsigned long long* mismatches,
                                  uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;
  smids[blockIdx.x] = get_smid();

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0xA5A50000u);
      }
      st_release_gpu_u32(ready, r);
      while (ld_acquire_gpu_u32(ack) < r) {
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      while (ld_acquire_gpu_u32(ready) < r) {
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0xA5A50000u;
        if (got != exp) local_err++;
      }
      st_release_gpu_u32(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// Test 2: Inter-CTA 64-bit Message Passing (st.release.gpu.u64 + ld.acquire.gpu.u64)
// ---------------------------------------------------------------------------
__global__ void kernel_mp_gpu_u64(uint32_t* buf, uint64_t* flags_ready,
                                  uint64_t* flags_ack,
                                  unsigned long long* mismatches,
                                  uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint64_t* ready = flags_ready + pair * 16;
  uint64_t* ack = flags_ack + pair * 16;

  if (role == 0) {
    for (uint64_t r = 1; r <= rounds; ++r) {
      uint32_t r32 = (uint32_t)r;
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r32 << 8) ^ (pair << 4) ^ w ^ 0x5A5A0000u);
      }
      st_release_gpu_u64(ready, r);
      while (ld_acquire_gpu_u64(ack) < r) {
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint64_t r = 1; r <= rounds; ++r) {
      uint32_t r32 = (uint32_t)r;
      while (ld_acquire_gpu_u64(ready) < r) {
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r32 << 8) ^ (pair << 4) ^ w ^ 0x5A5A0000u;
        if (got != exp) local_err++;
      }
      st_release_gpu_u64(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// Test 3: Multi-hop Stream-K-style 4-CTA ownership chain using fence.acq_rel.gpu
//         + st.relaxed.gpu / ld.relaxed.gpu
// ---------------------------------------------------------------------------
static constexpr uint32_t CHAIN_LEN = 4;

__global__ void kernel_chain_fence_gpu(uint32_t* buf, uint32_t* stage_flags,
                                       unsigned long long* mismatches,
                                       uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t chain = blockIdx.x / CHAIN_LEN;
  uint32_t stage = blockIdx.x % CHAIN_LEN;

  uint32_t* payload = buf + chain * PAIR_STRIDE_U32;
  // Each chain has CHAIN_LEN cache-line-separated flags.
  uint32_t* my_in_flag = stage_flags + (chain * CHAIN_LEN + stage) * 32;
  uint32_t* next_flag = stage_flags + (chain * CHAIN_LEN + ((stage + 1) % CHAIN_LEN)) * 32;

  unsigned long long local_err = 0;
  for (uint32_t r = 0; r < rounds; ++r) {
    uint32_t hop_id = r * CHAIN_LEN + stage;
    if (hop_id > 0) {
      // Wait for predecessor stage to pass ownership via relaxed load + fence.acq_rel.gpu.
      while (ld_relaxed_gpu_u32(my_in_flag) < hop_id) {
      }
      fence_acq_rel_gpu();
      uint32_t prev_hop = hop_id - 1;
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (prev_hop << 6) ^ (chain << 3) ^ w ^ 0xC3C30000u;
        if (got != exp) local_err++;
      }
    }
    // Mutate payload while holding exclusive ownership, then fence + relaxed store.
    for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
      st_plain_u32(payload + w * 32, (hop_id << 6) ^ (chain << 3) ^ w ^ 0xC3C30000u);
    }
    fence_acq_rel_gpu();
    st_relaxed_gpu_u32(next_flag, hop_id + 1);
  }
  if (local_err > 0) atomicAdd(mismatches, local_err);
}

// ---------------------------------------------------------------------------
// Test 4a: System-scope direct Message Passing (st.release.sys + ld.acquire.sys)
// ---------------------------------------------------------------------------
__global__ void kernel_mp_sys_u32(uint32_t* buf, uint32_t* flags_ready,
                                  uint32_t* flags_ack,
                                  unsigned long long* mismatches,
                                  uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0x3C3C0000u);
      }
      st_release_sys_u32(ready, r);
      while (ld_acquire_sys_u32(ack) < r) {
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      while (ld_acquire_sys_u32(ready) < r) {
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0x3C3C0000u;
        if (got != exp) local_err++;
      }
      st_release_sys_u32(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// Test 4b: System-scope fence Message Passing (fence.acq_rel.sys + relaxed.sys)
// ---------------------------------------------------------------------------
__global__ void kernel_mp_fence_sys_u32(uint32_t* buf, uint32_t* flags_ready,
                                        uint32_t* flags_ack,
                                        unsigned long long* mismatches,
                                        uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0x99990000u);
      }
      fence_acq_rel_sys();
      st_relaxed_sys_u32(ready, r);
      while (ld_relaxed_sys_u32(ack) < r) {
      }
      fence_acq_rel_sys();
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      while (ld_relaxed_sys_u32(ready) < r) {
      }
      fence_acq_rel_sys();
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0x99990000u;
        if (got != exp) local_err++;
      }
      fence_acq_rel_sys();
      st_relaxed_sys_u32(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// Test 5 (Negative Control A): Relaxed GPU flags WITHOUT acquire/release or fence.
// Consumer warms its SM-local L1 cache on the payload; without acquire/release,
// consumer SM's non-coherent L1 returns stale payload words across SMs!
// ---------------------------------------------------------------------------
__global__ void kernel_neg_relaxed_no_acq_rel(uint32_t* buf, uint32_t* flags_ready,
                                              uint32_t* flags_ack,
                                              unsigned long long* mismatches,
                                              unsigned long long* cross_sm_pairs,
                                              uint32_t* smids,
                                              uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;
  uint32_t my_sm = get_smid();
  smids[blockIdx.x] = my_sm;

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0xDEAD0000u);
      }
      // Deliberately OMIT release / fence.acq_rel.gpu: relaxed store only!
      st_relaxed_gpu_u32(ready, r);
      while (ld_relaxed_gpu_u32(ack) < r) {
      }
    }
  } else {
    unsigned long long local_err = 0;
    // Warm consumer L1 cache with initial zeros before round 1.
    uint32_t warm = 0;
    for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
      warm ^= ld_plain_ca_u32(payload + w * 32);
    }
    // Keep warm live without writing to payload.
    if (warm == 0xFFFFFFFFu) atomicAdd(cross_sm_pairs, 0ULL);

    for (uint32_t r = 1; r <= rounds; ++r) {
      // Deliberately OMIT acquire / fence.acq_rel.gpu: relaxed load only!
      while (ld_relaxed_gpu_u32(ready) < r) {
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0xDEAD0000u;
        if (got != exp) local_err++;
      }
      st_relaxed_gpu_u32(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// Test 6 (Negative Control B): .cta scope across distinct CTAs (bounded spin).
// Proves live on A100 that st.release.cta / ld.acquire.cta does NOT synchronize
// across distinct CTAs: either the flag spins out (invisible across SMs) or
// L1 returns stale payload words!
// ---------------------------------------------------------------------------
__global__ void kernel_neg_cta_scope_cross_cta(uint32_t* buf, uint32_t* flags_ready,
                                               uint32_t* flags_ack,
                                               unsigned long long* mismatches,
                                               unsigned long long* timeouts,
                                               uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t pair = blockIdx.x >> 1;
  uint32_t role = blockIdx.x & 1;

  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  constexpr uint32_t MAX_SPIN = 500000;

  if (role == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0xBEEF0000u);
      }
      st_release_cta_u32(ready, r);
      uint32_t spin = 0;
      while (ld_acquire_cta_u32(ack) < r && spin < MAX_SPIN) {
        spin++;
      }
      if (spin == MAX_SPIN) {
        atomicAdd(timeouts, 1ULL);
        return;
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      uint32_t spin = 0;
      while (ld_acquire_cta_u32(ready) < r && spin < MAX_SPIN) {
        spin++;
      }
      if (spin == MAX_SPIN) {
        atomicAdd(timeouts, 1ULL);
        return;
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0xBEEF0000u;
        if (got != exp) local_err++;
      }
      st_release_cta_u32(ack, r);
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

int main() {
  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  const uint32_t num_pairs = 32;        // 64 CTAs (< 108 SMs on A100 => co-resident)
  const uint32_t num_ctas = num_pairs * 2;
  const uint32_t mp_rounds = 4096;      // 32 * 4096 = 131,072 cross-CTA MP trials
  const uint32_t num_chains = 16;       // 16 chains * 4 CTAs = 64 CTAs
  const uint32_t chain_rounds = 2048;   // 16 * 4 * 2048 = 131,072 CTA hops
  const uint32_t neg_rounds = 256;      // 32 * 256 = 8,192 negative-control trials

  uint32_t* d_buf = nullptr;
  uint32_t* d_ready = nullptr;
  uint32_t* d_ack = nullptr;
  uint64_t* d_ready64 = nullptr;
  uint64_t* d_ack64 = nullptr;
  uint32_t* d_stage_flags = nullptr;
  uint32_t* d_smids = nullptr;
  unsigned long long* d_err = nullptr;
  unsigned long long* d_aux = nullptr;

  CHECK_CUDA(cudaMalloc(&d_buf, num_pairs * PAIR_STRIDE_U32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ready, num_pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ack, num_pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ready64, num_pairs * 16 * sizeof(uint64_t)));
  CHECK_CUDA(cudaMalloc(&d_ack64, num_pairs * 16 * sizeof(uint64_t)));
  CHECK_CUDA(cudaMalloc(&d_stage_flags, num_chains * CHAIN_LEN * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_smids, num_ctas * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_err, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMalloc(&d_aux, sizeof(unsigned long long)));

  auto reset = [&]() {
    CHECK_CUDA(cudaMemset(d_buf, 0, num_pairs * PAIR_STRIDE_U32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_ready, 0, num_pairs * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_ack, 0, num_pairs * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_ready64, 0, num_pairs * 16 * sizeof(uint64_t)));
    CHECK_CUDA(cudaMemset(d_ack64, 0, num_pairs * 16 * sizeof(uint64_t)));
    CHECK_CUDA(cudaMemset(d_stage_flags, 0, num_chains * CHAIN_LEN * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_smids, 0, num_ctas * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_err, 0, sizeof(unsigned long long)));
    CHECK_CUDA(cudaMemset(d_aux, 0, sizeof(unsigned long long)));
  };

  uint32_t h_smids[num_ctas];
  auto count_cross_sm = [&]() -> uint32_t {
    CHECK_CUDA(cudaMemcpy(h_smids, d_smids, num_ctas * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    uint32_t cross = 0;
    for (uint32_t p = 0; p < num_pairs; ++p) {
      if (h_smids[2 * p] != h_smids[2 * p + 1]) cross++;
    }
    return cross;
  };

  unsigned long long err_gpu_u32 = 0, err_gpu_u64 = 0, err_chain_gpu = 0;
  unsigned long long err_sys_u32 = 0, err_fence_sys = 0;
  unsigned long long err_neg_relaxed = 0, err_neg_cta = 0, timeouts_neg_cta = 0;

  // Test 1: st.release.gpu.u32 + ld.acquire.gpu.u32
  reset();
  kernel_mp_gpu_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_smids, d_err, mp_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_gpu_u32, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  uint32_t cross_sm_gpu = count_cross_sm();

  // Test 2: st.release.gpu.u64 + ld.acquire.gpu.u64
  reset();
  kernel_mp_gpu_u64<<<num_ctas, 32>>>(d_buf, d_ready64, d_ack64, d_err, mp_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_gpu_u64, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // Test 3: 4-CTA Stream-K chain using fence.acq_rel.gpu + relaxed.gpu
  reset();
  kernel_chain_fence_gpu<<<num_chains * CHAIN_LEN, 32>>>(d_buf, d_stage_flags, d_err, chain_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_chain_gpu, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // Test 4a: st.release.sys.u32 + ld.acquire.sys.u32
  reset();
  kernel_mp_sys_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, mp_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_sys_u32, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // Test 4b: fence.acq_rel.sys + relaxed.sys
  reset();
  kernel_mp_fence_sys_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, mp_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_fence_sys, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // Test 5 (Negative Control A): relaxed.gpu without release/acquire
  reset();
  kernel_neg_relaxed_no_acq_rel<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, d_aux, d_smids, neg_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_neg_relaxed, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  uint32_t cross_sm_neg = count_cross_sm();

  // Test 6 (Negative Control B): .cta scope across distinct CTAs (bounded spin)
  reset();
  kernel_neg_cta_scope_cross_cta<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, d_aux, neg_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_neg_cta, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&timeouts_neg_cta, d_aux, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  int driver_ver = 0, runtime_ver = 0;
  CHECK_CUDA(cudaDriverGetVersion(&driver_ver));
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));

  printf("{\n");
  printf("  \"schema\": \"kcert.phase4b.scoped_sync_litmus/v1\",\n");
  printf("  \"device\": {\n");
  printf("    \"name\": \"%s\",\n", prop.name);
  printf("    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
  printf("    \"sm_count\": %d,\n", prop.multiProcessorCount);
  printf("    \"cuda_driver_version\": %d,\n", driver_ver);
  printf("    \"cuda_runtime_version\": %d\n", runtime_ver);
  printf("  },\n");
  printf("  \"tests\": {\n");
  printf("    \"mp_release_acquire_gpu_u32\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"cross_sm_pairs\": %u,\n", cross_sm_gpu);
  printf("      \"rounds_per_pair\": %u,\n", mp_rounds);
  printf("      \"total_trials\": %u,\n", num_pairs * mp_rounds);
  printf("      \"payload_words_checked\": %llu,\n", (unsigned long long)num_pairs * mp_rounds * PAYLOAD_WORDS);
  printf("      \"stale_reads\": %llu,\n", err_gpu_u32);
  printf("      \"status\": \"%s\"\n", err_gpu_u32 == 0 ? "PASS" : "FAIL");
  printf("    },\n");
  printf("    \"mp_release_acquire_gpu_u64\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"rounds_per_pair\": %u,\n", mp_rounds);
  printf("      \"total_trials\": %u,\n", num_pairs * mp_rounds);
  printf("      \"payload_words_checked\": %llu,\n", (unsigned long long)num_pairs * mp_rounds * PAYLOAD_WORDS);
  printf("      \"stale_reads\": %llu,\n", err_gpu_u64);
  printf("      \"status\": \"%s\"\n", err_gpu_u64 == 0 ? "PASS" : "FAIL");
  printf("    },\n");
  printf("    \"streamk_4cta_chain_fence_acq_rel_gpu\": {\n");
  printf("      \"chains\": %u,\n", num_chains);
  printf("      \"chain_length\": %u,\n", CHAIN_LEN);
  printf("      \"rounds_per_chain\": %u,\n", chain_rounds);
  printf("      \"total_hops\": %u,\n", num_chains * CHAIN_LEN * chain_rounds);
  printf("      \"payload_words_checked\": %llu,\n", (unsigned long long)num_chains * (CHAIN_LEN * chain_rounds - 1) * PAYLOAD_WORDS);
  printf("      \"stale_reads\": %llu,\n", err_chain_gpu);
  printf("      \"status\": \"%s\"\n", err_chain_gpu == 0 ? "PASS" : "FAIL");
  printf("    },\n");
  printf("    \"mp_release_acquire_sys_u32\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"rounds_per_pair\": %u,\n", mp_rounds);
  printf("      \"total_trials\": %u,\n", num_pairs * mp_rounds);
  printf("      \"payload_words_checked\": %llu,\n", (unsigned long long)num_pairs * mp_rounds * PAYLOAD_WORDS);
  printf("      \"stale_reads\": %llu,\n", err_sys_u32);
  printf("      \"status\": \"%s\"\n", err_sys_u32 == 0 ? "PASS" : "FAIL");
  printf("    },\n");
  printf("    \"mp_fence_acq_rel_sys_u32\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"rounds_per_pair\": %u,\n", mp_rounds);
  printf("      \"total_trials\": %u,\n", num_pairs * mp_rounds);
  printf("      \"payload_words_checked\": %llu,\n", (unsigned long long)num_pairs * mp_rounds * PAYLOAD_WORDS);
  printf("      \"stale_reads\": %llu,\n", err_fence_sys);
  printf("      \"status\": \"%s\"\n", err_fence_sys == 0 ? "PASS" : "FAIL");
  printf("    },\n");
  printf("    \"negative_control_relaxed_gpu_no_acq_rel\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"cross_sm_pairs\": %u,\n", cross_sm_neg);
  printf("      \"rounds_per_pair\": %u,\n", neg_rounds);
  printf("      \"total_trials\": %u,\n", num_pairs * neg_rounds);
  printf("      \"stale_reads\": %llu,\n", err_neg_relaxed);
  printf("      \"expected_failure_observed\": %s\n", err_neg_relaxed > 0 ? "true" : "false");
  printf("    },\n");
  printf("    \"negative_control_cta_scope_cross_cta\": {\n");
  printf("      \"pairs\": %u,\n", num_pairs);
  printf("      \"rounds_per_pair\": %u,\n", neg_rounds);
  printf("      \"stale_reads\": %llu,\n", err_neg_cta);
  printf("      \"spin_timeouts\": %llu,\n", timeouts_neg_cta);
  printf("      \"expected_failure_observed\": %s\n", (err_neg_cta > 0 || timeouts_neg_cta > 0) ? "true" : "false");
  printf("    }\n");
  printf("  }\n");
  printf("}\n");

  CHECK_CUDA(cudaFree(d_buf));
  CHECK_CUDA(cudaFree(d_ready));
  CHECK_CUDA(cudaFree(d_ack));
  CHECK_CUDA(cudaFree(d_ready64));
  CHECK_CUDA(cudaFree(d_ack64));
  CHECK_CUDA(cudaFree(d_stage_flags));
  CHECK_CUDA(cudaFree(d_smids));
  CHECK_CUDA(cudaFree(d_err));
  CHECK_CUDA(cudaFree(d_aux));

  if (err_gpu_u32 != 0 || err_gpu_u64 != 0 || err_chain_gpu != 0 ||
      err_sys_u32 != 0 || err_fence_sys != 0) {
    return 2;
  }
  return 0;
}
