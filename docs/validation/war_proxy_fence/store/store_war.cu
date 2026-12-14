// STORE / GENERIC-REFILL litmus (#1702 Part 2, user approval 2026-12-08, task 4). sm_90a, no clusters.
// The one-CTA shape of ../litmus-onecta (consumer role of 128 threads, warps 4..7, every thread arrives on empty[s]
// with the default .release.cta; producer waits with the default .acquire.cta try_wait; ring depth 2), with two
// changes of the refill or of the consumer.
// A tile g mod 4 has all words (g mod 4) + 1 (FP32). POISON is never a tile word.
// Forms:
//   0 GREFILL_LDS        consumer as onecta_lds (8 x ld.shared.v4, arrive, bar.warp.sync, compare: loads may be in
//                        flight at the arrive). The producer WARP refills the slot with generic ld.global + st.shared
//                        and all 32 lanes arrive on full[s] (count 32). Expected 0: mbarrier.arrive's release orders
//                        the earlier loads within the generic proxy ((SrcStore, RdGeneric), approved).
//   1 GREFILL_ARRIVE_FIRST positive control of 0: arrive first, sleep 500..4500 ns, then load.
//   2 STS_TMA            the consumer loads and compares (the values are consumed), then writes POISON over its 32
//                        words with st.shared.v4, then arrives with no proxy fence; the TMA refill follows. A POISON
//                        word seen at the next visit of the slot = the generic store landed after the TMA write.
//   3 STS_TMA_FENCED     as 2 plus fence.proxy.async.shared::cta between the stores and the arrive. Expected 0.
//   4 STS_TMA_LATE       positive control of 2: arrive first, sleep 500..4500 ns, then store POISON.
// Counters: out[0] bad warp-stages, out[1] aborted waits, out[2] CTA-stages, out[3] warp-stages that saw POISON.
#include <cstdint>

#define STAGES_DEPTH 2
#define A_BYTES 16384
#define WAIT_BUDGET (1u << 21)
#define POISON 0x7fbadbadu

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
  constexpr bool GREFILL = FORM <= 1;
  extern __shared__ __align__(128) unsigned char raw[];
  Smem& sm = *reinterpret_cast<Smem*>(raw);
  const int tid = threadIdx.x, warp = tid / 32, lane = tid % 32;
  if (tid == 0) {
    for (int s = 0; s < STAGES_DEPTH; ++s) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;" :: "r"(smem_u32(&sm.full[s])), "r"(GREFILL ? 32 : 1));
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 128;" :: "r"(smem_u32(&sm.empty[s])));
    }
    sm.abort_flag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  __syncthreads();
  if (warp == 0) {
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      const uint32_t full = smem_u32(&sm.full[s]);
      if constexpr (GREFILL) {   // producer warp: generic refill, 32 lanes x 32 v4 stores
        if (g >= STAGES_DEPTH && !wait(sm, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
        const float* src = asrc + (g % 4) * (A_BYTES / 4);
#pragma unroll 4
        for (int j = 0; j < 32; ++j) {
          const int w = 4 * (lane + 32 * j);
          const uint32_t x0 = __float_as_uint(src[w]), x1 = __float_as_uint(src[w + 1]);
          const uint32_t x2 = __float_as_uint(src[w + 2]), x3 = __float_as_uint(src[w + 3]);
          asm volatile("st.shared.v4.u32 [%0], {%1, %2, %3, %4};" :: "r"(smem_u32(&sm.a[s][w])), "r"(x0), "r"(x1), "r"(x2), "r"(x3) : "memory");
        }
        arrive(full);
      } else if (lane == 0) {    // producer thread: TMA refill
        if (g >= STAGES_DEPTH && !wait(sm, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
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
      bool bad = false, poison = false;
      auto load = [&]() {
#pragma unroll
        for (int j = 0; j < 8; ++j)
          asm volatile("ld.shared.v4.u32 {%0, %1, %2, %3}, [%4];"
                       : "=r"(v[4 * j]), "=r"(v[4 * j + 1]), "=r"(v[4 * j + 2]), "=r"(v[4 * j + 3]) : "r"(base + 16 * j) : "memory");
      };
      auto check = [&]() {
#pragma unroll
        for (int j = 0; j < 32; ++j) { bad |= v[j] != w; poison |= v[j] == POISON; }
      };
      auto spoil = [&]() {
#pragma unroll
        for (int j = 0; j < 8; ++j)
          asm volatile("st.shared.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(base + 16 * j), "r"(POISON) : "memory");
      };
      auto nap = [&]() { rng = rng * 1664525u + 1013904223u; __nanosleep(500 + (rng >> 20)); };
      if constexpr (FORM == 0) { load(); arrive(empty); __syncwarp(0xffffffffu); check(); }
      if constexpr (FORM == 1) { arrive(empty); nap(); load(); check(); }
      if constexpr (FORM == 2 || FORM == 3) {
        load(); check();
        const bool vb = __any_sync(0xffffffffu, bad); asm volatile("" :: "r"((uint32_t)vb) : "memory");
        spoil();
        if constexpr (FORM == 3) asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        arrive(empty);
      }
      if constexpr (FORM == 4) { load(); check(); arrive(empty); nap(); spoil(); }
      if (__any_sync(0xffffffffu, bad) && lane == 0) atomicAdd(&out[0], 1u);
      if (__any_sync(0xffffffffu, poison) && lane == 0) atomicAdd(&out[3], 1u);
      if (lane == 0 && warp == 4) atomicAdd(&out[2], 1u);
    }
  }
  __syncthreads();
}

#define FORM_KERNEL(N, NAME) \
  extern "C" __global__ void __launch_bounds__(256, 1) NAME(const float* a, unsigned* out, int stages, uint32_t seed) { body<N>(a, out, stages, seed); }
FORM_KERNEL(0, grefill_lds)
FORM_KERNEL(1, grefill_arrive_first)
FORM_KERNEL(2, sts_tma)
FORM_KERNEL(3, sts_tma_fenced)
FORM_KERNEL(4, sts_tma_late)
