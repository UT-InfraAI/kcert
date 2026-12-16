// Phase 4B Self-Contained Hopper / GH200 (sm_90a) Scoped Acquire/Release Litmus
// Tests all four PTX synchronization scopes (cta, cluster, gpu, sys) plus
// negative controls:
//   1. .cta scope: intra-CTA warp-0 -> warp-1 MP (st.release.cta + ld.acquire.cta
//      and fence.acq_rel.cta)
//   2. .cluster scope (__cluster_dims__(2, 1, 1)): intra-cluster CTA0 -> CTA1 MP
//      (st.release.cluster + ld.acquire.cluster and fence.acq_rel.cluster)
//   3. .gpu scope: cross-CTA MP (st.release.gpu + ld.acquire.gpu) and
//      4-CTA Stream-K chain (fence.acq_rel.gpu)
//   4. .sys scope: cross-CTA MP (st.release.sys + ld.acquire.sys and fence.acq_rel.sys)
//   5. Negative Control A: relaxed.gpu without release/acquire across distinct CTAs
//   6. Negative Control B: .cta scope across distinct CTAs (bounded spin)
//   7. Negative Control C: .cluster scope across distinct clusters (bounded spin)
//
// Build (sm_90a):
//   nvcc -arch=sm_90a -O3 -ptx gh200_scoped_sync_litmus.cu -o gh200_scoped_sync_litmus.ptx
//   ptxas -arch=sm_90a -O3 --fmad=false gh200_scoped_sync_litmus.ptx -o gh200_scoped_sync_litmus.cubin
//   nvcc -arch=sm_90a -O3 gh200_scoped_sync_litmus.cu -o gh200_scoped_sync_litmus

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

__device__ __forceinline__ uint32_t get_smid() {
  uint32_t smid;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  return smid;
}

__device__ __forceinline__ uint32_t get_cluster_ctarank() {
  uint32_t r;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r));
  return r;
}

__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.aligned;\n\t"
               "barrier.cluster.wait.aligned;" ::: "memory");
}

__device__ __forceinline__ void st_plain_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}

__device__ __forceinline__ uint32_t ld_plain_ca_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

// .cta scope
__device__ __forceinline__ void st_release_cta_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.cta.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_acquire_cta_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.cta.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}
__device__ __forceinline__ void st_relaxed_cta_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.relaxed.cta.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_relaxed_cta_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.relaxed.cta.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}
__device__ __forceinline__ void fence_acq_rel_cta() {
  asm volatile("fence.acq_rel.cta;" ::: "memory");
}

// .cluster scope (sm_90a / Hopper+)
__device__ __forceinline__ void st_release_cluster_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.cluster.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_acquire_cluster_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.cluster.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}
__device__ __forceinline__ void st_relaxed_cluster_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.relaxed.cluster.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_relaxed_cluster_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.relaxed.cluster.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}
__device__ __forceinline__ void fence_acq_rel_cluster() {
  asm volatile("fence.acq_rel.cluster;" ::: "memory");
}

// .gpu scope
__device__ __forceinline__ void st_release_gpu_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_acquire_gpu_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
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
__device__ __forceinline__ void fence_acq_rel_gpu() {
  asm volatile("fence.acq_rel.gpu;" ::: "memory");
}

// .sys scope
__device__ __forceinline__ void st_release_sys_u32(uint32_t* p, uint32_t v) {
  asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld_acquire_sys_u32(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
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
__device__ __forceinline__ void fence_acq_rel_sys() {
  asm volatile("fence.acq_rel.sys;" ::: "memory");
}

static constexpr uint32_t PAIR_STRIDE_U32 = 256;
static constexpr uint32_t PAYLOAD_WORDS = 8;
static constexpr uint32_t CHAIN_LEN = 4;

// ---------------------------------------------------------------------------
// 1. .cta scope: intra-CTA warp-0 -> warp-1 MP
// ---------------------------------------------------------------------------
__global__ void kernel_mp_cta_u32(uint32_t* buf, uint32_t* flags_ready,
                                  uint32_t* flags_ack,
                                  unsigned long long* mismatches,
                                  uint32_t rounds, int use_fence) {
  uint32_t pair = blockIdx.x;
  uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
  uint32_t* ready = flags_ready + pair * 32;
  uint32_t* ack = flags_ack + pair * 32;

  if (threadIdx.x == 0) {
    for (uint32_t r = 1; r <= rounds; ++r) {
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0x11110000u);
      }
      if (use_fence) {
        fence_acq_rel_cta();
        st_relaxed_cta_u32(ready, r);
        while (ld_relaxed_cta_u32(ack) < r) {
        }
        fence_acq_rel_cta();
      } else {
        st_release_cta_u32(ready, r);
        while (ld_acquire_cta_u32(ack) < r) {
        }
      }
    }
  } else if (threadIdx.x == 32) {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      if (use_fence) {
        while (ld_relaxed_cta_u32(ready) < r) {
        }
        fence_acq_rel_cta();
      } else {
        while (ld_acquire_cta_u32(ready) < r) {
        }
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0x11110000u;
        if (got != exp) local_err++;
      }
      if (use_fence) {
        fence_acq_rel_cta();
        st_relaxed_cta_u32(ack, r);
      } else {
        st_release_cta_u32(ack, r);
      }
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// 2. .cluster scope: intra-cluster CTA rank 0 -> CTA rank 1 MP (cluster_dims 2)
// ---------------------------------------------------------------------------
__global__ __cluster_dims__(2, 1, 1) void kernel_mp_cluster_u32(
    uint32_t* buf, uint32_t* flags_ready, uint32_t* flags_ack, uint32_t* smids,
    unsigned long long* mismatches, uint32_t rounds, int use_fence) {
  cluster_sync();
  if (threadIdx.x == 0) {
    uint32_t cluster_id = blockIdx.x >> 1;
    uint32_t rank = get_cluster_ctarank();
    smids[blockIdx.x] = get_smid();

    uint32_t* payload = buf + cluster_id * PAIR_STRIDE_U32;
    uint32_t* ready = flags_ready + cluster_id * 32;
    uint32_t* ack = flags_ack + cluster_id * 32;

    if (rank == 0) {
      for (uint32_t r = 1; r <= rounds; ++r) {
        for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
          st_plain_u32(payload + w * 32, (r << 8) ^ (cluster_id << 4) ^ w ^ 0x22220000u);
        }
        if (use_fence) {
          fence_acq_rel_cluster();
          st_relaxed_cluster_u32(ready, r);
          while (ld_relaxed_cluster_u32(ack) < r) {
          }
          fence_acq_rel_cluster();
        } else {
          st_release_cluster_u32(ready, r);
          while (ld_acquire_cluster_u32(ack) < r) {
          }
        }
      }
    } else if (rank == 1) {
      unsigned long long local_err = 0;
      for (uint32_t r = 1; r <= rounds; ++r) {
        if (use_fence) {
          while (ld_relaxed_cluster_u32(ready) < r) {
          }
          fence_acq_rel_cluster();
        } else {
          while (ld_acquire_cluster_u32(ready) < r) {
          }
        }
        for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
          uint32_t got = ld_plain_ca_u32(payload + w * 32);
          uint32_t exp = (r << 8) ^ (cluster_id << 4) ^ w ^ 0x22220000u;
          if (got != exp) local_err++;
        }
        if (use_fence) {
          fence_acq_rel_cluster();
          st_relaxed_cluster_u32(ack, r);
        } else {
          st_release_cluster_u32(ack, r);
        }
      }
      if (local_err > 0) atomicAdd(mismatches, local_err);
    }
  }
  cluster_sync();
}

// ---------------------------------------------------------------------------
// 3a. .gpu scope: cross-CTA MP (st.release.gpu + ld.acquire.gpu)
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
// 3b. .gpu scope: 4-CTA Stream-K chain using fence.acq_rel.gpu
// ---------------------------------------------------------------------------
__global__ void kernel_chain_fence_gpu(uint32_t* buf, uint32_t* stage_flags,
                                       unsigned long long* mismatches,
                                       uint32_t rounds) {
  if (threadIdx.x != 0) return;
  uint32_t chain = blockIdx.x / CHAIN_LEN;
  uint32_t stage = blockIdx.x % CHAIN_LEN;

  uint32_t* payload = buf + chain * PAIR_STRIDE_U32;
  uint32_t* my_in_flag = stage_flags + (chain * CHAIN_LEN + stage) * 32;
  uint32_t* next_flag = stage_flags + (chain * CHAIN_LEN + ((stage + 1) % CHAIN_LEN)) * 32;

  unsigned long long local_err = 0;
  for (uint32_t r = 0; r < rounds; ++r) {
    uint32_t hop_id = r * CHAIN_LEN + stage;
    if (hop_id > 0) {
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
    for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
      st_plain_u32(payload + w * 32, (hop_id << 6) ^ (chain << 3) ^ w ^ 0xC3C30000u);
    }
    fence_acq_rel_gpu();
    st_relaxed_gpu_u32(next_flag, hop_id + 1);
  }
  if (local_err > 0) atomicAdd(mismatches, local_err);
}

// ---------------------------------------------------------------------------
// 4. .sys scope: cross-CTA MP (direct and fence)
// ---------------------------------------------------------------------------
__global__ void kernel_mp_sys_u32(uint32_t* buf, uint32_t* flags_ready,
                                  uint32_t* flags_ack,
                                  unsigned long long* mismatches,
                                  uint32_t rounds, int use_fence) {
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
      if (use_fence) {
        fence_acq_rel_sys();
        st_relaxed_sys_u32(ready, r);
        while (ld_relaxed_sys_u32(ack) < r) {
        }
        fence_acq_rel_sys();
      } else {
        st_release_sys_u32(ready, r);
        while (ld_acquire_sys_u32(ack) < r) {
        }
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      if (use_fence) {
        while (ld_relaxed_sys_u32(ready) < r) {
        }
        fence_acq_rel_sys();
      } else {
        while (ld_acquire_sys_u32(ready) < r) {
        }
      }
      for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
        uint32_t got = ld_plain_ca_u32(payload + w * 32);
        uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0x3C3C0000u;
        if (got != exp) local_err++;
      }
      if (use_fence) {
        fence_acq_rel_sys();
        st_relaxed_sys_u32(ack, r);
      } else {
        st_release_sys_u32(ack, r);
      }
    }
    if (local_err > 0) atomicAdd(mismatches, local_err);
  }
}

// ---------------------------------------------------------------------------
// 5. Negative Control A: relaxed.gpu without release/acquire
// ---------------------------------------------------------------------------
__global__ void kernel_neg_relaxed_no_acq_rel(uint32_t* buf, uint32_t* flags_ready,
                                              uint32_t* flags_ack,
                                              unsigned long long* mismatches,
                                              unsigned long long* sink,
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
        st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0xDEAD0000u);
      }
      st_relaxed_gpu_u32(ready, r);
      while (ld_relaxed_gpu_u32(ack) < r) {
      }
    }
  } else {
    unsigned long long local_err = 0;
    uint32_t warm = 0;
    for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
      warm ^= ld_plain_ca_u32(payload + w * 32);
    }
    if (warm == 0xFFFFFFFFu) atomicAdd(sink, 0ULL);

    for (uint32_t r = 1; r <= rounds; ++r) {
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
// 6. Negative Control B: .cta scope across distinct CTAs (bounded spin)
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
      while (ld_acquire_cta_u32(ack) < r && spin < MAX_SPIN) spin++;
      if (spin == MAX_SPIN) {
        atomicAdd(timeouts, 1ULL);
        return;
      }
    }
  } else {
    unsigned long long local_err = 0;
    for (uint32_t r = 1; r <= rounds; ++r) {
      uint32_t spin = 0;
      while (ld_acquire_cta_u32(ready) < r && spin < MAX_SPIN) spin++;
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

// ---------------------------------------------------------------------------
// 7. Negative Control C: .cluster scope across distinct clusters (bounded spin)
//    Pairs CTA rank 0 of cluster 2k with CTA rank 0 of cluster 2k+1 (different
//    clusters!). ScopeCluster is NOT morally strong across clusters!
// ---------------------------------------------------------------------------
__global__ __cluster_dims__(2, 1, 1) void kernel_neg_cluster_scope_cross_cluster(
    uint32_t* buf, uint32_t* flags_ready, uint32_t* flags_ack,
    unsigned long long* mismatches, unsigned long long* timeouts,
    uint32_t rounds) {
  cluster_sync();
  if (threadIdx.x == 0 && get_cluster_ctarank() == 0) {
    uint32_t cluster_id = blockIdx.x >> 1;
    uint32_t pair = cluster_id >> 1;
    uint32_t role = cluster_id & 1;

    uint32_t* payload = buf + pair * PAIR_STRIDE_U32;
    uint32_t* ready = flags_ready + pair * 32;
    uint32_t* ack = flags_ack + pair * 32;
    constexpr uint32_t MAX_SPIN = 500000;

    if (role == 0) {
      for (uint32_t r = 1; r <= rounds; ++r) {
        for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
          st_plain_u32(payload + w * 32, (r << 8) ^ (pair << 4) ^ w ^ 0xCAFE0000u);
        }
        st_release_cluster_u32(ready, r);
        uint32_t spin = 0;
        while (ld_acquire_cluster_u32(ack) < r && spin < MAX_SPIN) spin++;
        if (spin == MAX_SPIN) {
          atomicAdd(timeouts, 1ULL);
          break;
        }
      }
    } else {
      unsigned long long local_err = 0;
      for (uint32_t r = 1; r <= rounds; ++r) {
        uint32_t spin = 0;
        while (ld_acquire_cluster_u32(ready) < r && spin < MAX_SPIN) spin++;
        if (spin == MAX_SPIN) {
          atomicAdd(timeouts, 1ULL);
          break;
        }
        for (uint32_t w = 0; w < PAYLOAD_WORDS; ++w) {
          uint32_t got = ld_plain_ca_u32(payload + w * 32);
          uint32_t exp = (r << 8) ^ (pair << 4) ^ w ^ 0xCAFE0000u;
          if (got != exp) local_err++;
        }
        st_release_cluster_u32(ack, r);
      }
      if (local_err > 0) atomicAdd(mismatches, local_err);
    }
  }
  cluster_sync();
}

int main() {
  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  const uint32_t num_pairs = 32;       // 64 CTAs (32 clusters of 2; <= 132 SMs on GH200)
  const uint32_t num_ctas = num_pairs * 2;
  const uint32_t mp_rounds = 4096;     // 32 * 4096 = 131,072 trials per test
  const uint32_t num_chains = 16;      // 16 chains * 4 CTAs = 64 CTAs
  const uint32_t chain_rounds = 2048;  // 16 * 4 * 2048 = 131,072 CTA hops
  const uint32_t neg_rounds = 256;

  uint32_t* d_buf = nullptr;
  uint32_t* d_ready = nullptr;
  uint32_t* d_ack = nullptr;
  uint32_t* d_stage_flags = nullptr;
  uint32_t* d_smids = nullptr;
  unsigned long long* d_err = nullptr;
  unsigned long long* d_aux = nullptr;

  CHECK_CUDA(cudaMalloc(&d_buf, num_pairs * PAIR_STRIDE_U32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ready, num_pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ack, num_pairs * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_stage_flags, num_chains * CHAIN_LEN * 32 * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_smids, num_ctas * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_err, sizeof(unsigned long long)));
  CHECK_CUDA(cudaMalloc(&d_aux, sizeof(unsigned long long)));

  auto reset = [&]() {
    CHECK_CUDA(cudaMemset(d_buf, 0, num_pairs * PAIR_STRIDE_U32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_ready, 0, num_pairs * 32 * sizeof(uint32_t)));
    CHECK_CUDA(cudaMemset(d_ack, 0, num_pairs * 32 * sizeof(uint32_t)));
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

  unsigned long long err_cta_rel = 0, err_cta_fence = 0;
  unsigned long long err_cluster_rel = 0, err_cluster_fence = 0;
  unsigned long long err_gpu_rel = 0, err_chain_gpu = 0;
  unsigned long long err_sys_rel = 0, err_sys_fence = 0;
  unsigned long long err_neg_relaxed = 0, err_neg_cta = 0, to_neg_cta = 0;
  unsigned long long err_neg_cluster = 0, to_neg_cluster = 0;

  // 1a. .cta direct
  reset();
  kernel_mp_cta_u32<<<num_pairs, 64>>>(d_buf, d_ready, d_ack, d_err, mp_rounds, 0);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_cta_rel, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 1b. .cta fence
  reset();
  kernel_mp_cta_u32<<<num_pairs, 64>>>(d_buf, d_ready, d_ack, d_err, mp_rounds, 1);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_cta_fence, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 2a. .cluster direct (cluster_dims 2x1x1)
  reset();
  kernel_mp_cluster_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_smids, d_err, mp_rounds, 0);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_cluster_rel, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  uint32_t cross_sm_cluster = count_cross_sm();

  // 2b. .cluster fence (cluster_dims 2x1x1)
  reset();
  kernel_mp_cluster_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_smids, d_err, mp_rounds, 1);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_cluster_fence, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 3a. .gpu direct
  reset();
  kernel_mp_gpu_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_smids, d_err, mp_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_gpu_rel, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  uint32_t cross_sm_gpu = count_cross_sm();

  // 3b. .gpu 4-CTA Stream-K chain
  reset();
  kernel_chain_fence_gpu<<<num_chains * CHAIN_LEN, 32>>>(d_buf, d_stage_flags, d_err, chain_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_chain_gpu, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 4a. .sys direct
  reset();
  kernel_mp_sys_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, mp_rounds, 0);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_sys_rel, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 4b. .sys fence
  reset();
  kernel_mp_sys_u32<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, mp_rounds, 1);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_sys_fence, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 5. Negative Control A: relaxed.gpu without release/acquire
  reset();
  kernel_neg_relaxed_no_acq_rel<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, d_aux, neg_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_neg_relaxed, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 6. Negative Control B: .cta scope across distinct CTAs
  reset();
  kernel_neg_cta_scope_cross_cta<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, d_aux, neg_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_neg_cta, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&to_neg_cta, d_aux, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  // 7. Negative Control C: .cluster scope across distinct clusters
  reset();
  kernel_neg_cluster_scope_cross_cluster<<<num_ctas, 32>>>(d_buf, d_ready, d_ack, d_err, d_aux, neg_rounds);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(&err_neg_cluster, d_err, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(&to_neg_cluster, d_aux, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  int driver_ver = 0, runtime_ver = 0;
  CHECK_CUDA(cudaDriverGetVersion(&driver_ver));
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));

  printf("{\n");
  printf("  \"schema\": \"kcert.phase4b.gh200_scoped_sync_litmus/v1\",\n");
  printf("  \"device\": {\n");
  printf("    \"name\": \"%s\",\n", prop.name);
  printf("    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
  printf("    \"sm_count\": %d,\n", prop.multiProcessorCount);
  printf("    \"cuda_driver_version\": %d,\n", driver_ver);
  printf("    \"cuda_runtime_version\": %d\n", runtime_ver);
  printf("  },\n");
  printf("  \"tests\": {\n");
  printf("    \"mp_release_acquire_cta_u32\": { \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs * mp_rounds, err_cta_rel, err_cta_rel == 0 ? "PASS" : "FAIL");
  printf("    \"mp_fence_acq_rel_cta_u32\": { \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs * mp_rounds, err_cta_fence, err_cta_fence == 0 ? "PASS" : "FAIL");
  printf("    \"mp_release_acquire_cluster_u32\": { \"clusters\": %u, \"cross_sm_clusters\": %u, \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs, cross_sm_cluster, num_pairs * mp_rounds, err_cluster_rel, err_cluster_rel == 0 ? "PASS" : "FAIL");
  printf("    \"mp_fence_acq_rel_cluster_u32\": { \"clusters\": %u, \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs, num_pairs * mp_rounds, err_cluster_fence, err_cluster_fence == 0 ? "PASS" : "FAIL");
  printf("    \"mp_release_acquire_gpu_u32\": { \"cross_sm_pairs\": %u, \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         cross_sm_gpu, num_pairs * mp_rounds, err_gpu_rel, err_gpu_rel == 0 ? "PASS" : "FAIL");
  printf("    \"streamk_4cta_chain_fence_acq_rel_gpu\": { \"total_hops\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_chains * CHAIN_LEN * chain_rounds, err_chain_gpu, err_chain_gpu == 0 ? "PASS" : "FAIL");
  printf("    \"mp_release_acquire_sys_u32\": { \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs * mp_rounds, err_sys_rel, err_sys_rel == 0 ? "PASS" : "FAIL");
  printf("    \"mp_fence_acq_rel_sys_u32\": { \"total_trials\": %u, \"stale_reads\": %llu, \"status\": \"%s\" },\n",
         num_pairs * mp_rounds, err_sys_fence, err_sys_fence == 0 ? "PASS" : "FAIL");
  printf("    \"negative_control_relaxed_gpu_no_acq_rel\": { \"stale_reads\": %llu, \"expected_failure_observed\": %s },\n",
         err_neg_relaxed, err_neg_relaxed > 0 ? "true" : "false");
  printf("    \"negative_control_cta_scope_cross_cta\": { \"stale_reads\": %llu, \"spin_timeouts\": %llu, \"expected_failure_observed\": %s },\n",
         err_neg_cta, to_neg_cta, (err_neg_cta > 0 || to_neg_cta > 0) ? "true" : "false");
  printf("    \"negative_control_cluster_scope_cross_cluster\": { \"stale_reads\": %llu, \"spin_timeouts\": %llu, \"observed_hardware_failure\": %s, \"note\": \"PTX ISA forbids cross-cluster .cluster sync; sm_90a SASS conservatively lowers global .cluster to .gpu\" }\n",
         err_neg_cluster, to_neg_cluster, (err_neg_cluster > 0 || to_neg_cluster > 0) ? "true" : "false");
  printf("  }\n");
  printf("}\n");

  CHECK_CUDA(cudaFree(d_buf));
  CHECK_CUDA(cudaFree(d_ready));
  CHECK_CUDA(cudaFree(d_ack));
  CHECK_CUDA(cudaFree(d_stage_flags));
  CHECK_CUDA(cudaFree(d_smids));
  CHECK_CUDA(cudaFree(d_err));
  CHECK_CUDA(cudaFree(d_aux));

  if (err_cta_rel != 0 || err_cta_fence != 0 || err_cluster_rel != 0 ||
      err_cluster_fence != 0 || err_gpu_rel != 0 || err_chain_gpu != 0 ||
      err_sys_rel != 0 || err_sys_fence != 0) {
    return 2;
  }
  return 0;
}
