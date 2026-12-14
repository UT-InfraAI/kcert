// ONE-CTA WAR litmus (#1702 Part 2 finding, coordinator 2026-12-08). sm_90a, no clusters.
// The approved one-CTA machine's shape: ld.shared reads of a TMA-written slot, then a ROLE-WIDE mbarrier.arrive
// (every consumer thread arrives; empty count 128), producer waits with the default try_wait.parity (.acquire.cta),
// then refills the slot with a TMA (cp.async.bulk) completing on full[s]. Ring depth 2.
// A tile g mod 4 has all words (g mod 4) + 1 (FP32); a word of stage g + 2 seen while reading stage g = WAR violation.
// Forms:
//   0 ONECTA_LDS         each thread: 8 x ld.shared.v4 of its 32 words, mbarrier.arrive (default .release.cta),
//                        bar.warp.sync, then the values are compared (loads may be in flight at the arrive).
//   1 ONECTA_LDS_DEP     the values are compared (and voted) BEFORE the arrive.
//   2 ONECTA_LDS_FENCED  as 0 plus fence.proxy.async.shared::cta between the loads and the arrive.
//   3 ONECTA_ARRIVE_FIRST positive control: arrive first, then sleep 500..4500 ns, then load.
// Counters: out[0] bad warp-stages, out[1] aborted waits, out[2] CTA-stages.
#include <cstdint>

#define STAGES_DEPTH 2
#define A_BYTES 16384
#define WAIT_BUDGET (1u << 21)

struct __align__(128) Smem {
  float a[STAGES_DEPTH][A_BYTES / 4];
  uint64_t full[STAGES_DEPTH];
  uint64_t empty[STAGES_DEPTH];
  int abort_flag;
};

__device__ __forceinline__ uint32_t smem_u32(const void* p) { return static_cast<uint32_t>(__cvta_generic_to_shared(p)); }
__device__ __forceinline__ bool try_wait_cta(uint32_t bar, uint32_t parity) {
  uint32_t ok;
  asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2, 1000; selp.u32 %0, 1, 0, p; }"
               : "=r"(ok) : "r"(bar), "r"(parity) : "memory");
  return ok != 0;
}
__device__ __forceinline__ bool wait(Smem& sm, uint32_t bar, uint32_t parity, unsigned* out) {
  for (uint32_t n = 0; n < WAIT_BUDGET; ++n) {
    if (*(volatile int*)&sm.abort_flag) return false;
    if (try_wait_cta(bar, parity)) return true;
  }
  *(volatile int*)&sm.abort_flag = 1; atomicAdd(&out[1], 1u); return false;
}
__device__ __forceinline__ void arrive(uint32_t bar) {
  asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(bar) : "memory");
}

template <int FORM>
__device__ void body(const float* __restrict__ asrc, unsigned* out, int stages, uint32_t seed) {
  extern __shared__ __align__(128) unsigned char raw[];
  Smem& sm = *reinterpret_cast<Smem*>(raw);
  const int tid = threadIdx.x, warp = tid / 32, lane = tid % 32;
  if (tid == 0) {
    for (int s = 0; s < STAGES_DEPTH; ++s) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem_u32(&sm.full[s])));
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 128;" :: "r"(smem_u32(&sm.empty[s])));
    }
    sm.abort_flag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  __syncthreads();
  if (warp == 0) {
    if (lane == 0) {   // producer
      for (int g = 0; g < stages; ++g) {
        const int s = g % STAGES_DEPTH;
        if (g >= STAGES_DEPTH && !wait(sm, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
        const uint32_t full = smem_u32(&sm.full[s]);
        asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(full), "r"(A_BYTES) : "memory");
        asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0], [%1], %2, [%3];"
                     :: "r"(smem_u32(sm.a[s])), "l"(asrc + (g % 4) * (A_BYTES / 4)), "r"(A_BYTES), "r"(full) : "memory");
      }
    }
  } else if (warp >= 4) {   // consumer role: warps 4..7, 128 threads, every thread arrives
    const int ct = tid - 128;
    uint32_t rng = seed ^ (blockIdx.x * 9781u + tid * 6271u);
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      if (!wait(sm, smem_u32(&sm.full[s]), (g / STAGES_DEPTH) & 1, out)) break;
      const uint32_t w = __float_as_uint((float)((g % 4) + 1));
      const uint32_t empty = smem_u32(&sm.empty[s]);
      const uint32_t base = smem_u32(sm.a[s]) + ct * 128;
      uint32_t v[32];
      bool bad = false;
      auto load = [&]() {
#pragma unroll
        for (int j = 0; j < 8; ++j)
          asm volatile("ld.shared.v4.u32 {%0, %1, %2, %3}, [%4];"
                       : "=r"(v[4 * j]), "=r"(v[4 * j + 1]), "=r"(v[4 * j + 2]), "=r"(v[4 * j + 3]) : "r"(base + 16 * j) : "memory");
      };
      auto check = [&]() {
#pragma unroll
        for (int j = 0; j < 32; ++j) bad |= v[j] != w;
      };
      if constexpr (FORM == 3) {
        arrive(empty);
        rng = rng * 1664525u + 1013904223u; __nanosleep(500 + (rng >> 20));
        load(); check();
      } else {
        load();
        if constexpr (FORM == 1) { check(); const bool vb = __any_sync(0xffffffffu, bad); asm volatile("" :: "r"((uint32_t)vb) : "memory"); }
        if constexpr (FORM == 2) asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        arrive(empty);
        __syncwarp(0xffffffffu);   // keeps the compares of forms 0 and 2 below the arrive
        if constexpr (FORM != 1) check();
      }
      if (__any_sync(0xffffffffu, bad) && lane == 0) atomicAdd(&out[0], 1u);
      if (lane == 0 && warp == 4) atomicAdd(&out[2], 1u);
    }
  }
  __syncthreads();
}

#define FORM_KERNEL(N, NAME) \
  extern "C" __global__ void __launch_bounds__(256, 1) NAME(const float* a, unsigned* out, int stages, uint32_t seed) { body<N>(a, out, stages, seed); }
FORM_KERNEL(0, onecta_lds)
FORM_KERNEL(1, onecta_lds_dep)
FORM_KERNEL(2, onecta_lds_fenced)
FORM_KERNEL(3, onecta_arrive_first)
