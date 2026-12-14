// LITMUS v3 (#1702 Part 2; user review Q3 (b), 2026-12-08). sm_90a. Built with cuda-12.3 nvcc (ptxas 12.3.107).
// Three kernel families in one cubin; the generic-refill and store->TMA forms are in ../litmus-store/store_war.cu
// (built into store_war.cubin here, unchanged), plus two supplementary generic-refill forms in family G below.
//
// Every kernel: (const float* a, const float* ones, unsigned* out, int stages, uint32_t seed), 256 threads,
// warp 0 = producer, warps 4..7 = consumer warpgroup. `a` holds 4 tiles of 16 KB; tile t has every word t + 1 (FP32).
// `ones` is 8 KB of 1.0f. A word of generation g + 2 (or POISON, or a stale g - 2 word) seen at generation g is a failure.
// Counters: out[0] bad warp-stages, out[1] aborted waits, out[2] CTA-stages (one per CTA per stage),
//           out[3] wgmma accumulator mismatches (warp-stages), out[4] / out[5] bad warp-stages on cluster rank 0 / 1,
//           out[6] CTAs that detected a wrong cluster shape (H0 guard), out[7] POISON-seen warp-stages, out[8] sink.
// Every wait is bounded (WAIT_* polls of try_wait with a 1000 ns hint); a wait that runs out sets the CTA's abort
// flag (all of the CTA's waits then give up) and counts in out[1]. No unbounded spin anywhere.
//
// ---------------- Family H5: REMOTE_RELEASE v3 (2-CTA clusters; .release.cta remote arrive; the producer's
// empty wait is try_wait.parity.ACQUIRE.CLUSTER in every form). Ring depth 2. full[s] count 1 (producer
// expect_tx A + B); empty[s] count 8 = 4 local + 4 remote warp-lead arrives. Rank 0 multicasts A (16 KB, tile g mod 4)
// into slot s of both CTAs; each CTA loads its own B (8 KB of 1.0) per stage.
// wgmma shape (v3 redesign): WG_PRE m64n256k8 wgmmas on a scratch tile z (never TMA-written), then the 8 k-steps of
// slot s in DESCENDING k order (the last operand read of the stage is A chunk 0, the bytes the refill TMA writes
// first), all m64n256k8 with B = b[s]. The PRE wgmmas start the accumulator (scale-d = 0 on the first; z is all
// 1.0, so each PRE wgmma adds 8) and the slot-s wgmmas accumulate on top: every one of the 128 accumulators must be
// 8 * WG_PRE + 64 * (g mod 4 + 1). (A draft used scale-d = 0 on the first slot wgmma instead; ptxas then deleted
// every PRE HGMMA as dead, so the PRE result must feed the check.)
//   0 clean_cta_wgmma            PRE + slot wgmmas, commit, wait_group 0, bar.warp.sync, lane-0 local + remote .release.cta.
//   1 clean_cluster_wgmma        as 0 with .release.cluster on the remote arrive.
//   2 clean_cta_lds_fenced       Option A: 8 x ld.shared.v4 per lane, fence.proxy.async.shared::cta, bar.warp.sync,
//                                lane-0 local + remote .release.cta, bar.warp.sync, then the values are compared.
//   3 clean_cluster_lds_fenced   as 2 with .release.cluster.
//   4 hazard_early_arrive        v3: as 0 but the arrives right after commit, before wait_group (one link removed).
//   5 diag_wg_arrive_before_slot arrives after the PRE wgmmas are issued, before the slot-s wgmmas are issued.
//   6 hazard_wg_arrive_before_issue arrives before any wgmma of the stage; the slot reads queue behind the PRE work.
//   7 hazard_wg_arrive_first     arrives, sleep 500..4500 ns, then the wgmmas (checker control for the wgmma arm).
//   8 hazard_lds_unfenced        as 2 without the fence (= v2 clean_cta_lds; the Option A link removed).
//   9 hazard_no_warpsync         lane 0 loads, fences, releases; lanes 1..31 sleep 500..4500 ns, load, fence.
// Family H0 (cluster launch shape; the kernels have NO __cluster_dims__, body = form 2):
//   h0_unguarded   no entry check. Launched with no cluster, or with cluster dim 4, by the runner. Must fail.
//   h0_guarded     entry check %cluster_nctarank == 2, else count out[6] and return. Must detect every CTA.
//   (h0_wrongdim in the runner launches clean_cta_lds_fenced, which has __cluster_dims__(2,1,1), with cluster dim 1.)
//
// ---------------- Family M: MC_TX / CLUSTER_INIT / CLUSTER_EXIT (2-CTA clusters). Ring depth 2; slot s = A (8 KB,
// own TMA) + B (8 KB = two 4 KB halves; CTA k multicasts half k into both CTAs, mask 3, complete_tx on full[s] of each).
// The producer sleeps 0..2047 ns before each issue (both CTAs, every form). Consumers: 8 x ld.shared.v4 over the
// 16 KB slot, compare + vote (data use), fence.proxy.async, bar.warp.sync, lane-0 local + remote .release.cta arrive
// (empty count 8). Slots are POISON-filled (and proxy-fenced) at init.
//   0 mctx_clean      expect_tx = A + both B halves.
//   1 mctx_hazard     expect_tx = A + the one B half this CTA issued.
//   2 init_clean      rank 1 sleeps 2..10 us before mbarrier.init; cluster barrier after init.
//   3 init_hazard     as 2 with no cluster barrier between init and the ring (only __syncthreads).
//   4 exit_clean      rank 1's consumers sleep 4..8 us before their LAST release; final cluster barrier.
//   5 exit_hazard     as 4 with no final cluster barrier (rank 0 may exit before rank 1's last remote arrives).
//
// ---------------- Family G (supplement to ../litmus-store, one CTA, no clusters): generic refill with the next
// tile PRELOADED in the producer's registers before its empty wait, so st.shared follows the acquire at once.
//   0 onecta_lds_then_store_pre          consumer: 8 x ld.shared.v4, mbarrier.arrive (default .release.cta),
//                                        bar.warp.sync, compare. Producer warp: 32 lanes wait empty (.acquire.cta),
//                                        st.shared the preloaded tile, arrive on full (count 32).
//   1 onecta_lds_then_store_pre_relaxed  as 0 but the release is a relaxed counter (red.relaxed.cta.shared.add) and the
//                                        producer polls it with ld.relaxed.cta (no release/acquire; PTX 8.3 has no
//                                        mbarrier.arrive.relaxed). The hazard that removes the release.
#include <cstdint>
#include "wg256.inc"

#define STAGES_DEPTH 2
#define WAIT_LONG (1u << 21)    // ~2 s
#define WAIT_SHORT (1u << 18)   // ~0.26 s (families M and H0, where waits are expected to run out)
#define POISON 0x7fbadbadu
#define WG_PRE 48

// ---------------------------------------------------------------- helpers
__device__ __forceinline__ uint32_t smem_u32(const void* p) { return static_cast<uint32_t>(__cvta_generic_to_shared(p)); }
__device__ __forceinline__ uint32_t cta_rank() { uint32_t r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ uint32_t cluster_n() { uint32_t r; asm volatile("mov.u32 %0, %%cluster_nctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}
__device__ __forceinline__ bool try_wait_cta(uint32_t bar, uint32_t parity) {
  uint32_t ok;
  asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2, 1000; selp.u32 %0, 1, 0, p; }"
               : "=r"(ok) : "r"(bar), "r"(parity) : "memory");
  return ok != 0;
}
__device__ __forceinline__ bool try_wait_acq_cluster(uint32_t bar, uint32_t parity) {
  uint32_t ok;
  asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 p, [%1], %2, 1000; selp.u32 %0, 1, 0, p; }"
               : "=r"(ok) : "r"(bar), "r"(parity) : "memory");
  return ok != 0;
}
template <bool CLUSTER, uint32_t BUDGET>
__device__ __forceinline__ bool wait(int* abort_flag, uint32_t bar, uint32_t parity, unsigned* out) {
  for (uint32_t n = 0; n < BUDGET; ++n) {
    if (*(volatile int*)abort_flag) return false;
    if (CLUSTER ? try_wait_acq_cluster(bar, parity) : try_wait_cta(bar, parity)) return true;
  }
  *(volatile int*)abort_flag = 1; atomicAdd(&out[1], 1u); return false;
}
__device__ __forceinline__ void arrive_local(uint32_t bar) {
  asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(bar) : "memory");
}
template <bool CLUSTER_SCOPE>
__device__ __forceinline__ void arrive_remote(uint32_t bar, uint32_t peer) {
  uint32_t remote;
  asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(remote) : "r"(bar), "r"(peer));
  if (CLUSTER_SCOPE)
    asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(remote) : "memory");
  else
    asm volatile("mbarrier.arrive.release.cta.shared::cluster.b64 _, [%0];" :: "r"(remote) : "memory");
}
__device__ __forceinline__ void fence_proxy_async() { asm volatile("fence.proxy.async.shared::cta;" ::: "memory"); }
__device__ __forceinline__ void expect_tx(uint32_t bar, uint32_t bytes) {
  asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(bar), "r"(bytes) : "memory");
}
__device__ __forceinline__ void tma_load(uint32_t dst, const void* src, uint32_t bytes, uint32_t bar) {
  asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0], [%1], %2, [%3];"
               :: "r"(dst), "l"(src), "r"(bytes), "r"(bar) : "memory");
}
__device__ __forceinline__ void tma_multicast(uint32_t dst, const void* src, uint32_t bytes, uint32_t bar) {
  asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [%0], [%1], %2, [%3], %4;"
               :: "r"(dst), "l"(src), "r"(bytes), "r"(bar), "h"((uint16_t)3) : "memory");
}
__device__ __forceinline__ void load8(uint32_t (&v)[32], uint32_t base) {
#pragma unroll
  for (int j = 0; j < 8; ++j)
    asm volatile("ld.shared.v4.u32 {%0, %1, %2, %3}, [%4];"
                 : "=r"(v[4 * j]), "=r"(v[4 * j + 1]), "=r"(v[4 * j + 2]), "=r"(v[4 * j + 3]) : "r"(base + 16 * j) : "memory");
}
__device__ __forceinline__ void nap(uint32_t& rng, uint32_t lo, uint32_t span_shift) {
  rng = rng * 1664525u + 1013904223u; __nanosleep(lo + (rng >> span_shift));
}
// No swizzle; LBO 128 B (k direction), SBO 256 B (8-row groups). A 64x8 tf32 = 2 KB; B 8x256 tf32 = 8 KB.
__device__ __forceinline__ uint64_t desc(uint32_t addr) {
  return (uint64_t)((addr >> 4) & 0x3FFF) | ((uint64_t)(128 >> 4) << 16) | ((uint64_t)(256 >> 4) << 32);
}

// ---------------------------------------------------------------- family H5 / H0
#define H5_A 16384
#define H5_B 8192
struct __align__(128) SmemH5 {
  float a[STAGES_DEPTH][H5_A / 4];
  float b[STAGES_DEPTH][H5_B / 4];
  float z[(2048 + H5_B) / 4];   // PRE operands: A at z[0..512), B at z[512..2560); generic-written once, then fenced
  uint64_t full[STAGES_DEPTH];
  uint64_t empty[STAGES_DEPTH];
  int abort_flag;
};
static_assert(sizeof(SmemH5) <= 65536, "SMEM budget");

template <int FORM, bool GUARD>
__device__ void h5(const float* __restrict__ asrc, const float* __restrict__ ones, unsigned* out, int stages, uint32_t seed) {
  constexpr bool WG = FORM <= 1 || (FORM >= 4 && FORM <= 7);
  constexpr bool RELC = FORM == 1 || FORM == 3;
  constexpr uint32_t BUDGET = GUARD ? WAIT_SHORT : WAIT_LONG;
  extern __shared__ __align__(128) unsigned char raw[];
  SmemH5& sm = *reinterpret_cast<SmemH5*>(raw);
  const int tid = threadIdx.x, warp = tid / 32, lane = tid % 32;
  if constexpr (GUARD) {            // H0: the kernel assumes 2-CTA clusters; refuse any other launch shape
    if (cluster_n() != 2) { if (tid == 0) atomicAdd(&out[6], 1u); return; }
  }
  const uint32_t rank = cta_rank(), peer = rank ^ 1u;
  if (tid == 0) {
    for (int s = 0; s < STAGES_DEPTH; ++s) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem_u32(&sm.full[s])));
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 8;" :: "r"(smem_u32(&sm.empty[s])));
    }
    sm.abort_flag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  for (int i = tid; i < (2048 + H5_B) / 4; i += blockDim.x) sm.z[i] = 1.0f;
  fence_proxy_async();
  cluster_sync();
  if (warp == 0) {
    if (lane == 0) {   // producer
      for (int g = 0; g < stages; ++g) {
        const int s = g % STAGES_DEPTH;
        if (g >= STAGES_DEPTH && !wait<true, BUDGET>(&sm.abort_flag, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
        const uint32_t full = smem_u32(&sm.full[s]);
        expect_tx(full, H5_A + H5_B);
        tma_load(smem_u32(sm.b[s]), ones, H5_B, full);
        if (rank == 0) tma_multicast(smem_u32(sm.a[s]), asrc + (g % 4) * (H5_A / 4), H5_A, full);
      }
    }
  } else if (warp >= 4) {   // consumer warpgroup
    const int ct = tid - 128;
    uint32_t rng = seed ^ (blockIdx.x * 9781u + tid * 6271u);
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      if (!wait<false, BUDGET>(&sm.abort_flag, smem_u32(&sm.full[s]), (g / STAGES_DEPTH) & 1, out)) break;
      const float want = (float)((g % 4) + 1);
      const uint32_t empty = smem_u32(&sm.empty[s]);
      auto rel = [&]() { if (lane == 0) { arrive_local(empty); arrive_remote<RELC>(empty, peer); } };
      bool bad = false;
      if constexpr (WG) {
        float d[128];
#pragma unroll
        for (int i = 0; i < 128; ++i) d[i] = 0.f;
        if constexpr (FORM == 7) { __syncwarp(); rel(); __syncwarp(); nap(rng, 500, 20); }
        if constexpr (FORM == 6) { __syncwarp(); rel(); __syncwarp(); }
        asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
        const uint64_t dza = desc(smem_u32(sm.z)), dzb = desc(smem_u32(sm.z + 512));
#pragma unroll
        for (int k = 0; k < WG_PRE; ++k) wg256(d, dza, dzb, k == 0 ? 0u : 1u);   // D = 8 * WG_PRE after the PRE
        if constexpr (FORM == 5) { rel(); }
        const uint64_t db = desc(smem_u32(sm.b[s]));
#pragma unroll
        for (int k = 7; k >= 0; --k) wg256(d, desc(smem_u32(sm.a[s]) + k * 2048), db, 1u);
        asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
        if constexpr (FORM == 4) { rel(); }     // HAZARD: release while the slot-s operand reads may be queued
        asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
        wg_pin(d);
        if constexpr (FORM == 0 || FORM == 1) { __syncwarp(0xffffffffu); rel(); }
        const float exp = 8.0f * WG_PRE + want * 64.0f;   // the PRE result feeds the check, so ptxas cannot drop it
#pragma unroll
        for (int i = 0; i < 128; ++i) bad |= d[i] != exp;
        if (__any_sync(0xffffffffu, bad) && lane == 0) atomicAdd(&out[3], 1u);
      } else {
        uint32_t v[32];
        const uint32_t base = smem_u32(sm.a[s]) + ct * 128;
        const uint32_t w = __float_as_uint(want);
        if constexpr (FORM == 9) {   // lane 0 reads, fences and releases; lanes 1..31 read after the release
          if (lane == 0) { load8(v, base); fence_proxy_async(); arrive_local(empty); arrive_remote<false>(empty, peer); }
          __syncwarp(0xffffffffu);
          if (lane != 0) { nap(rng, 500, 20); load8(v, base); fence_proxy_async(); }
        } else {
          load8(v, base);
          if constexpr (FORM != 8) fence_proxy_async();   // Option A
          __syncwarp(0xffffffffu);
          rel();
          __syncwarp(0xffffffffu);   // keeps the compares below the arrive
        }
#pragma unroll
        for (int j = 0; j < 32; ++j) bad |= v[j] != w;
      }
      if (__any_sync(0xffffffffu, bad) && lane == 0) { atomicAdd(&out[0], 1u); atomicAdd(&out[4 + (rank & 1)], 1u); }
      if (lane == 0 && warp == 4) atomicAdd(&out[2], 1u);
    }
  }
  __syncthreads();
  cluster_sync();
}

#define H5_KERNEL(N, NAME)                                                                                       \
  extern "C" __global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(256, 1)                                  \
  NAME(const float* a, const float* ones, unsigned* out, int stages, uint32_t seed) { h5<N, false>(a, ones, out, stages, seed); }
H5_KERNEL(0, clean_cta_wgmma)
H5_KERNEL(1, clean_cluster_wgmma)
H5_KERNEL(2, clean_cta_lds_fenced)
H5_KERNEL(3, clean_cluster_lds_fenced)
H5_KERNEL(4, hazard_early_arrive)
H5_KERNEL(5, diag_wg_arrive_before_slot)
H5_KERNEL(6, hazard_wg_arrive_before_issue)
H5_KERNEL(7, hazard_wg_arrive_first)
H5_KERNEL(8, hazard_lds_unfenced)
H5_KERNEL(9, hazard_no_warpsync)
// H0: no compile-time cluster shape (the runner chooses the launch shape).
extern "C" __global__ void __launch_bounds__(256, 1)
h0_unguarded(const float* a, const float* ones, unsigned* out, int stages, uint32_t seed) { h5<2, false>(a, ones, out, stages, seed); }
extern "C" __global__ void __launch_bounds__(256, 1)
h0_guarded(const float* a, const float* ones, unsigned* out, int stages, uint32_t seed) { h5<2, true>(a, ones, out, stages, seed); }

// ---------------------------------------------------------------- family M
#define MC_A 8192
#define MC_HALF 4096
struct __align__(128) SmemMC {
  struct { float a[MC_A / 4]; float b[2 * MC_HALF / 4]; } sl[STAGES_DEPTH];   // 16 KB per slot, contiguous
  uint64_t full[STAGES_DEPTH];
  uint64_t empty[STAGES_DEPTH];
  int abort_flag;
};
static_assert(sizeof(SmemMC) <= 65536, "SMEM budget");

template <int FORM>
__device__ void mc(const float* __restrict__ asrc, unsigned* out, int stages, uint32_t seed) {
  constexpr bool INIT = FORM == 2 || FORM == 3, EXIT = FORM == 4 || FORM == 5;
  constexpr uint32_t EXPECT = FORM == 1 ? MC_A + MC_HALF : MC_A + 2 * MC_HALF;
  extern __shared__ __align__(128) unsigned char raw[];
  SmemMC& sm = *reinterpret_cast<SmemMC*>(raw);
  const int tid = threadIdx.x, warp = tid / 32, lane = tid % 32;
  const uint32_t rank = cta_rank(), peer = rank ^ 1u;
  uint32_t rng = seed ^ (blockIdx.x * 9781u + tid * 6271u);
  if (tid == 0) {
    if (INIT && rank == 1) nap(rng, 2000, 19);   // 2..10 us: the peer may already be multicasting / arriving
    for (int s = 0; s < STAGES_DEPTH; ++s) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem_u32(&sm.full[s])));
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 8;" :: "r"(smem_u32(&sm.empty[s])));
    }
    sm.abort_flag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  {
    uint32_t* p = reinterpret_cast<uint32_t*>(&sm.sl[0]);
    for (int i = tid; i < (int)(sizeof(sm.sl) / 4); i += blockDim.x) p[i] = POISON;
  }
  fence_proxy_async();
  __syncthreads();
  if constexpr (FORM != 3) cluster_sync();   // init_hazard: no cluster barrier between init and the ring
  if (warp == 0) {
    if (lane == 0) {   // producer
      for (int g = 0; g < stages; ++g) {
        const int s = g % STAGES_DEPTH;
        if (g >= STAGES_DEPTH && !wait<true, WAIT_SHORT>(&sm.abort_flag, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
        nap(rng, 0, 21);
        const uint32_t full = smem_u32(&sm.full[s]);
        const float* tile = asrc + (g % 4) * 4096;
        expect_tx(full, EXPECT);
        tma_load(smem_u32(sm.sl[s].a), tile, MC_A, full);
        tma_multicast(smem_u32(sm.sl[s].b) + rank * MC_HALF, tile + MC_A / 4 + rank * (MC_HALF / 4), MC_HALF, full);
      }
    }
  } else if (warp >= 4) {
    const int ct = tid - 128;
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      if (!wait<false, WAIT_SHORT>(&sm.abort_flag, smem_u32(&sm.full[s]), (g / STAGES_DEPTH) & 1, out)) break;
      const uint32_t w = __float_as_uint((float)((g % 4) + 1));
      const uint32_t empty = smem_u32(&sm.empty[s]);
      uint32_t v[32];
      bool bad = false, poison = false;
      load8(v, smem_u32(&sm.sl[s]) + ct * 128);
#pragma unroll
      for (int j = 0; j < 32; ++j) { bad |= v[j] != w; poison |= v[j] == POISON; }
      const bool vb = __any_sync(0xffffffffu, bad);   // data use of every load before the release
      fence_proxy_async();
      __syncwarp(0xffffffffu);
      if (EXIT && rank == 1 && g == stages - 1) nap(rng, 4000, 20);   // 4..8 us before the last release
      if (lane == 0) {
        asm volatile("" :: "r"((uint32_t)vb) : "memory");
        arrive_local(empty); arrive_remote<false>(empty, peer);
      }
      if (vb && lane == 0) { atomicAdd(&out[0], 1u); atomicAdd(&out[4 + (rank & 1)], 1u); }
      if (__any_sync(0xffffffffu, poison) && lane == 0) atomicAdd(&out[7], 1u);
      if (lane == 0 && warp == 4) atomicAdd(&out[2], 1u);
    }
  }
  __syncthreads();
  if constexpr (FORM != 5) cluster_sync();   // exit_hazard: no final cluster barrier
}

#define MC_KERNEL(N, NAME)                                                                                       \
  extern "C" __global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(256, 1)                                  \
  NAME(const float* a, const float* ones, unsigned* out, int stages, uint32_t seed) { mc<N>(a, out, stages, seed); }
MC_KERNEL(0, mctx_clean)
MC_KERNEL(1, mctx_hazard)
MC_KERNEL(2, init_clean)
MC_KERNEL(3, init_hazard)
MC_KERNEL(4, exit_clean)
MC_KERNEL(5, exit_hazard)

// ---------------------------------------------------------------- family G (one CTA, no clusters)
struct __align__(128) SmemG {
  float a[STAGES_DEPTH][4096];
  uint64_t full[STAGES_DEPTH];
  uint64_t empty[STAGES_DEPTH];
  unsigned cnt[STAGES_DEPTH];   // relaxed release counters (form 1)
  int abort_flag;
};

template <int FORM>
__device__ void gref(const float* __restrict__ asrc, unsigned* out, int stages, uint32_t seed) {
  extern __shared__ __align__(128) unsigned char raw[];
  SmemG& sm = *reinterpret_cast<SmemG*>(raw);
  const int tid = threadIdx.x, warp = tid / 32, lane = tid % 32;
  if (tid == 0) {
    for (int s = 0; s < STAGES_DEPTH; ++s) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 32;" :: "r"(smem_u32(&sm.full[s])));
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 128;" :: "r"(smem_u32(&sm.empty[s])));
      sm.cnt[s] = 0;
    }
    sm.abort_flag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  __syncthreads();
  if (warp == 0) {   // producer warp: 32 lanes, each stores 128 words (32 x st.shared.v4) per refill
    uint32_t x[128];
    auto preload = [&](int g) {
      const float* src = asrc + (g % 4) * 4096;
#pragma unroll
      for (int j = 0; j < 32; ++j) {
        const float4 f = *reinterpret_cast<const float4*>(src + 4 * (lane + 32 * j));
        x[4 * j] = __float_as_uint(f.x); x[4 * j + 1] = __float_as_uint(f.y);
        x[4 * j + 2] = __float_as_uint(f.z); x[4 * j + 3] = __float_as_uint(f.w);
      }
    };
    preload(0);
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      if (g >= STAGES_DEPTH) {
        if constexpr (FORM == 0) {
          if (!wait<false, WAIT_LONG>(&sm.abort_flag, smem_u32(&sm.empty[s]), ((g / STAGES_DEPTH) - 1) & 1, out)) break;
        } else {   // relaxed poll: the consumers' 128 increments of slot s's (g/2 - 1)-th visit
          const uint32_t need = 128u * (uint32_t)(g / STAGES_DEPTH);
          uint32_t n = 0, c = 0;
          for (; n < WAIT_LONG; ++n) {
            if (*(volatile int*)&sm.abort_flag) break;
            asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(c) : "r"(smem_u32(&sm.cnt[s])) : "memory");
            if (c >= need) break;
            __nanosleep(64);
          }
          if (c < need) { if (!*(volatile int*)&sm.abort_flag) { *(volatile int*)&sm.abort_flag = 1; atomicAdd(&out[1], 1u); } break; }
        }
      }
#pragma unroll
      for (int j = 0; j < 32; ++j)
        asm volatile("st.shared.v4.u32 [%0], {%1, %2, %3, %4};"
                     :: "r"(smem_u32(&sm.a[s][4 * (lane + 32 * j)])), "r"(x[4 * j]), "r"(x[4 * j + 1]), "r"(x[4 * j + 2]), "r"(x[4 * j + 3]) : "memory");
      arrive_local(smem_u32(&sm.full[s]));
      if (g + 1 < stages) preload(g + 1);   // the next tile is in registers before the next empty wait
    }
  } else if (warp >= 4) {
    const int ct = tid - 128;
    for (int g = 0; g < stages; ++g) {
      const int s = g % STAGES_DEPTH;
      if (!wait<false, WAIT_LONG>(&sm.abort_flag, smem_u32(&sm.full[s]), (g / STAGES_DEPTH) & 1, out)) break;
      const uint32_t w = __float_as_uint((float)((g % 4) + 1));
      uint32_t v[32];
      bool bad = false;
      load8(v, smem_u32(sm.a[s]) + ct * 128);
      // Every lane releases, in two half-warp groups: the divergent regions keep ptxas from hoisting the compares
      // above the release (with one unconditional release it consumed every load first; see README).
      auto release = [&]() {
        if constexpr (FORM == 0) arrive_local(smem_u32(&sm.empty[s]));
        else asm volatile("red.relaxed.cta.shared.add.u32 [%0], 1;" :: "r"(smem_u32(&sm.cnt[s])) : "memory");
      };
      if (lane < 16) release();
      __syncwarp(0xffffffffu);
      if (lane >= 16) release();
      __syncwarp(0xffffffffu);   // keeps the compares below the release
#pragma unroll
      for (int j = 0; j < 32; ++j) bad |= v[j] != w;
      if (__any_sync(0xffffffffu, bad) && lane == 0) atomicAdd(&out[0], 1u);
      if (lane == 0 && warp == 4) atomicAdd(&out[2], 1u);
    }
  }
  __syncthreads();
}

#define G_KERNEL(N, NAME)                                                                                        \
  extern "C" __global__ void __launch_bounds__(256, 1)                                                           \
  NAME(const float* a, const float* ones, unsigned* out, int stages, uint32_t seed) { gref<N>(a, out, stages, seed); }
G_KERNEL(0, onecta_lds_then_store_pre)
G_KERNEL(1, onecta_lds_then_store_pre_relaxed)
