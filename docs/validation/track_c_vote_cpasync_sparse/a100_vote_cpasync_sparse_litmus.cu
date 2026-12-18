// Track C Live A100 (sm_80) Hardware Litmus Suite:
//   1. Warp Vote/Ballot/Match & Bit Ops + Warp Stream Compaction
//   2. General Non-Contraction S-Stage cp.async.ca.shared.global 16B Ring Pipeline
//      with zero-fill boundary padding + missing-wait negative control
//   3. 2:4 Structured Sparse Tensor Core (mma.sp.sync.aligned.m16n8k32.f32.f16.f16.f32)
//      + wrong-metadata negative control
//   4. Ampere INT4 Tensor Core (mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32)
//      across all 4 sign combos + s32 overflow negative control
//
// Build & run on A100:
//   nvcc -O3 -arch=sm_80 -Xptxas=--fmad=false a100_vote_cpasync_sparse_litmus.cu -o /tmp/a100_track_c
//   /tmp/a100_track_c a100_vote_cpasync_sparse_litmus.json

#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#define CHECK_CUDA(call)                                                        \
  do {                                                                          \
    cudaError_t err__ = (call);                                                 \
    if (err__ != cudaSuccess) {                                                 \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,          \
              cudaGetErrorString(err__));                                       \
      exit(1);                                                                  \
    }                                                                           \
  } while (0)

static inline uint32_t xorshift32(uint32_t &s) {
  s ^= s << 13;
  s ^= s >> 17;
  s ^= s << 5;
  return s;
}

// ============================================================================
// Part 1: Warp Vote, Ballot, Match, Bit Ops & Stream Compaction
// ============================================================================

struct VoteWarpOut {
  uint32_t vote_all[32];
  uint32_t vote_any[32];
  uint32_t ballot[32];
  uint32_t match_any[32];
  uint32_t popc_v[32];
  uint32_t clz_v[32];
  uint32_t brev_v[32];
  uint32_t lanemask_lt_v[32];
  uint32_t compact_slot[32];
  uint32_t compacted_vals[32];
  uint32_t compact_count;
};

__global__ void vote_bitops_compact_kernel(
    const uint32_t *preds_in,
    const uint32_t *words_in,
    const uint32_t *bit_words_in,
    VoteWarpOut *out,
    int num_warps) {
  int warp = blockIdx.x;
  int lane = threadIdx.x;
  if (warp >= num_warps || lane >= 32) return;

  uint32_t p = preds_in[warp * 32 + lane] & 1u;
  uint32_t w = words_in[warp * 32 + lane];
  uint32_t bw = bit_words_in[warp * 32 + lane];

  uint32_t r_all = 0, r_any = 0, r_ballot = 0, r_match = 0;
  uint32_t r_popc = 0, r_clz = 0, r_brev = 0, r_lmlt = 0;

  asm volatile(
      "{\n\t"
      ".reg .pred %%p_in, %%p_all, %%p_any;\n\t"
      "setp.ne.u32 %%p_in, %4, 0;\n\t"
      "vote.sync.all.pred %%p_all, %%p_in, 0xffffffff;\n\t"
      "vote.sync.any.pred %%p_any, %%p_in, 0xffffffff;\n\t"
      "selp.u32 %0, 1, 0, %%p_all;\n\t"
      "selp.u32 %1, 1, 0, %%p_any;\n\t"
      "vote.sync.ballot.b32 %2, %%p_in, 0xffffffff;\n\t"
      "match.any.sync.b32 %3, %5, 0xffffffff;\n\t"
      "}"
      : "=r"(r_all), "=r"(r_any), "=r"(r_ballot), "=r"(r_match)
      : "r"(p), "r"(w));

  asm volatile(
      "popc.b32 %0, %4;\n\t"
      "clz.b32 %1, %4;\n\t"
      "brev.b32 %2, %4;\n\t"
      "mov.u32 %3, %%lanemask_lt;\n\t"
      : "=r"(r_popc), "=r"(r_clz), "=r"(r_brev), "=r"(r_lmlt)
      : "r"(bw));

  uint32_t masked = r_ballot & r_lmlt;
  uint32_t slot = 0, total = 0;
  asm volatile("popc.b32 %0, %1;" : "=r"(slot) : "r"(masked));
  asm volatile("popc.b32 %0, %1;" : "=r"(total) : "r"(r_ballot));

  __shared__ uint32_t smem_compact[32];
  smem_compact[lane] = 0xffffffffu;
  __syncwarp();
  if (p) {
    smem_compact[slot] = w;
  }
  __syncwarp();

  VoteWarpOut &dst = out[warp];
  dst.vote_all[lane] = r_all;
  dst.vote_any[lane] = r_any;
  dst.ballot[lane] = r_ballot;
  dst.match_any[lane] = r_match;
  dst.popc_v[lane] = r_popc;
  dst.clz_v[lane] = r_clz;
  dst.brev_v[lane] = r_brev;
  dst.lanemask_lt_v[lane] = r_lmlt;
  dst.compact_slot[lane] = slot;
  dst.compacted_vals[lane] = smem_compact[lane];
  if (lane == 0) dst.compact_count = total;
}

static uint32_t ref_popc32(uint32_t x) {
  uint32_t c = 0;
  for (int i = 0; i < 32; ++i) c += (x >> i) & 1u;
  return c;
}

static uint32_t ref_clz32(uint32_t x) {
  if (x == 0) return 32u;
  uint32_t c = 0;
  for (int i = 31; i >= 0; --i) {
    if ((x >> i) & 1u) break;
    ++c;
  }
  return c;
}

static uint32_t ref_brev32(uint32_t x) {
  uint32_t r = 0;
  for (int i = 0; i < 32; ++i) {
    if ((x >> i) & 1u) r |= (1u << (31 - i));
  }
  return r;
}

// ============================================================================
// Part 2: General Non-Contraction S-Stage cp.async.ca 16B Ring Pipeline
// ============================================================================

static __device__ __forceinline__ void cp_async_ca_16(
    void *smem_ptr, const void *gmem_ptr, int src_bytes) {
  uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_ptr));
  asm volatile(
      "cp.async.ca.shared.global [%0], [%1], 16, %2;\n"
      :
      : "r"(smem_addr), "l"(gmem_ptr), "r"(src_bytes)
      : "memory");
}

static __device__ __forceinline__ void cp_async_commit() {
  asm volatile("cp.async.commit_group;\n" ::: "memory");
}

template <int N>
static __device__ __forceinline__ void cp_async_wait() {
  asm volatile("cp.async.wait_group %0;\n" :: "n"(N) : "memory");
}

// Tile = 128 bytes = 8 chunks of 16 bytes (32 uint32_t words), 1 CTA of 32 threads.
// Lanes 0..7 issue the 8 16B cp.async copies; all 32 lanes consume the staged tile
// (non-contraction transform: exact word readback + per-tile checksum).
template <int STAGES>
__global__ void cp_async_ring_kernel(
    const uint32_t *gmem,
    int g_bytes,
    int num_tiles,
    uint32_t *out_words,
    uint64_t *out_tile_sums) {
  __shared__ __align__(16) uint32_t smem[STAGES][32];
  int tid = threadIdx.x;

  // Initialize SMEM with sentinel so stale reads would immediately stand out
  for (int s = 0; s < STAGES; ++s) smem[s][tid] = 0xDEADBEEFu;
  __syncthreads();

  auto issue_tile = [&](int t) {
    int stage = t % STAGES;
    if (t < num_tiles && tid < 8) {
      int byte_off = t * 128 + tid * 16;
      int rem = g_bytes - byte_off;
      int src_bytes = rem <= 0 ? 0 : (rem >= 16 ? 16 : rem);
      // Hardware zero-fills bytes [src_bytes, 16); pass valid pointer when src_bytes == 0
      const uint8_t *src_ptr =
          (src_bytes > 0) ? (reinterpret_cast<const uint8_t *>(gmem) + byte_off)
                          : reinterpret_cast<const uint8_t *>(gmem);
      cp_async_ca_16(&smem[stage][tid * 4], src_ptr, src_bytes);
    }
    cp_async_commit();
  };

  // Prologue: prefetch STAGES - 1 tiles
  #pragma unroll
  for (int p = 0; p < STAGES - 1; ++p) {
    issue_tile(p);
  }

  // Steady state: wait_group (STAGES - 2), bar.sync, consume k % STAGES, prefetch k + STAGES - 1
  for (int k = 0; k < num_tiles; ++k) {
    cp_async_wait<STAGES - 2>();
    __syncthreads();

    int st = k % STAGES;
    uint32_t v = smem[st][tid];
    out_words[k * 32 + tid] = v;

    // Warp-wide non-contraction sum check
    uint64_t s = v;
    for (int d = 16; d >= 1; d >>= 1) s += __shfl_xor_sync(0xffffffffu, s, d);
    if (tid == 0) out_tile_sums[k] = s;

    issue_tile(k + STAGES - 1);
  }

  // Epilogue: drain all remaining committed groups
  cp_async_wait<0>();
  __syncthreads();
}

// Negative control: omits cp.async.wait_group before reading staged SMEM!
__global__ void cp_async_ring_neg_missing_wait_kernel(
    const uint32_t *gmem,
    int g_bytes,
    int num_tiles,
    uint32_t *out_words) {
  __shared__ __align__(16) uint32_t smem[3][32];
  int tid = threadIdx.x;

  for (int s = 0; s < 3; ++s) smem[s][tid] = 0xDEADBEEFu;
  __syncthreads();

  auto issue_tile = [&](int t) {
    int stage = t % 3;
    if (t < num_tiles && tid < 8) {
      int byte_off = t * 128 + tid * 16;
      int rem = g_bytes - byte_off;
      int src_bytes = rem <= 0 ? 0 : (rem >= 16 ? 16 : rem);
      const uint8_t *src_ptr =
          (src_bytes > 0) ? (reinterpret_cast<const uint8_t *>(gmem) + byte_off)
                          : reinterpret_cast<const uint8_t *>(gmem);
      cp_async_ca_16(&smem[stage][tid * 4], src_ptr, src_bytes);
    }
    cp_async_commit();
  };

  issue_tile(0);
  issue_tile(1);

  for (int k = 0; k < num_tiles; ++k) {
    // INTENTIONALLY OMITTED: cp_async_wait<1>();
    __syncthreads();
    int st = k % 3;
    out_words[k * 32 + tid] = smem[st][tid];
    issue_tile(k + 2);
  }
  cp_async_wait<0>();
  __syncthreads();
}

// ============================================================================
// Part 3: 2:4 Structured Sparse Tensor Core (mma.sp.sync.m16n8k32.f32.f16.f16.f32)
// ============================================================================

__global__ void mma_sp_m16n8k32_f16_kernel(
    const uint16_t *compA_bits,  // 16 x 16 row-major fp16 bit patterns (compressed from 16 x 32)
    const uint16_t *meta_rows,   // 16 x 2 uint16_t (row * 2 + 0: groups 0..3; row * 2 + 1: groups 4..7)
    const uint16_t *B_bits,      // 32 x 8 row-major fp16 bit patterns (loaded as col-major fragment)
    const float *C_in,           // 16 x 8 row-major f32
    float *D_out) {              // 16 x 8 row-major f32
  int lane = threadIdx.x;
  if (lane >= 32) return;

  int groupID = lane / 4;  // 0..7
  int tid = lane % 4;      // 0..3

  auto pack2_u16 = [](uint16_t lo, uint16_t hi) -> uint32_t {
    return static_cast<uint32_t>(lo) | (static_cast<uint32_t>(hi) << 16);
  };

  // Compressed A is 16x16 f16, 4 u32 regs per thread matching dense m16n8k16 A layout
  uint32_t a0 = pack2_u16(compA_bits[groupID * 16 + 2 * tid],
                          compA_bits[groupID * 16 + 2 * tid + 1]);
  uint32_t a1 = pack2_u16(compA_bits[(groupID + 8) * 16 + 2 * tid],
                          compA_bits[(groupID + 8) * 16 + 2 * tid + 1]);
  uint32_t a2 = pack2_u16(compA_bits[groupID * 16 + 8 + 2 * tid],
                          compA_bits[groupID * 16 + 8 + 2 * tid + 1]);
  uint32_t a3 = pack2_u16(compA_bits[(groupID + 8) * 16 + 8 + 2 * tid],
                          compA_bits[(groupID + 8) * 16 + 8 + 2 * tid + 1]);

  // Dense B is 32x8, col-major fragment: 4 u32 regs per thread
  uint32_t b0 = pack2_u16(B_bits[(0 + 2 * tid) * 8 + groupID],
                          B_bits[(0 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b1 = pack2_u16(B_bits[(8 + 2 * tid) * 8 + groupID],
                          B_bits[(8 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b2 = pack2_u16(B_bits[(16 + 2 * tid) * 8 + groupID],
                          B_bits[(16 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b3 = pack2_u16(B_bits[(24 + 2 * tid) * 8 + groupID],
                          B_bits[(24 + 2 * tid + 1) * 8 + groupID]);

  // Metadata e (selector 0x0): tid=0 holds groups 0..3 for rows groupID & groupID+8;
  // tid=1 holds groups 4..7 for rows groupID & groupID+8.
  uint32_t e = 0;
  if (tid == 0) {
    e = pack2_u16(meta_rows[groupID * 2 + 0], meta_rows[(groupID + 8) * 2 + 0]);
  } else if (tid == 1) {
    e = pack2_u16(meta_rows[groupID * 2 + 1], meta_rows[(groupID + 8) * 2 + 1]);
  }

  float c0 = C_in[groupID * 8 + 2 * tid];
  float c1 = C_in[groupID * 8 + 2 * tid + 1];
  float c2 = C_in[(groupID + 8) * 8 + 2 * tid];
  float c3 = C_in[(groupID + 8) * 8 + 2 * tid + 1];
  float d0, d1, d2, d3;

  asm volatile(
      "mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9, %10, %11}, {%12, %13, %14, %15}, %16, 0x0;\n"
      : "=f"(d0), "=f"(d1), "=f"(d2), "=f"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3),
        "r"(b0), "r"(b1), "r"(b2), "r"(b3),
        "f"(c0), "f"(c1), "f"(c2), "f"(c3), "r"(e));

  D_out[groupID * 8 + 2 * tid] = d0;
  D_out[groupID * 8 + 2 * tid + 1] = d1;
  D_out[(groupID + 8) * 8 + 2 * tid] = d2;
  D_out[(groupID + 8) * 8 + 2 * tid + 1] = d3;
}

// ============================================================================
// Part 4: Ampere INT4 Tensor Core (mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32)
// ============================================================================

template <int SA_SIGNED, int SB_SIGNED>
__device__ __forceinline__ void mma_int4_m16n8k64_exec(
    int32_t &d0, int32_t &d1, int32_t &d2, int32_t &d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3);

template <>
__device__ __forceinline__ void mma_int4_m16n8k64_exec<1, 1>(
    int32_t &d0, int32_t &d1, int32_t &d2, int32_t &d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k64.row.col.s32.s4.s4.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_int4_m16n8k64_exec<1, 0>(
    int32_t &d0, int32_t &d1, int32_t &d2, int32_t &d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k64.row.col.s32.s4.u4.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_int4_m16n8k64_exec<0, 1>(
    int32_t &d0, int32_t &d1, int32_t &d2, int32_t &d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k64.row.col.s32.u4.s4.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <>
__device__ __forceinline__ void mma_int4_m16n8k64_exec<0, 0>(
    int32_t &d0, int32_t &d1, int32_t &d2, int32_t &d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1,
    int32_t c0, int32_t c1, int32_t c2, int32_t c3) {
  asm volatile(
      "mma.sync.aligned.m16n8k64.row.col.s32.u4.u4.s32 "
      "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
      : "=r"(d0), "=r"(d1), "=r"(d2), "=r"(d3)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
        "r"(c0), "r"(c1), "r"(c2), "r"(c3));
}

template <int SA_SIGNED, int SB_SIGNED>
__global__ void mma_int4_chain_kernel(
    const uint8_t *A_nib,  // 16 x K, each byte holds low 4-bit nibble
    const uint8_t *B_nib,  // K x 8, each byte holds low 4-bit nibble
    const int32_t *C_in,   // 16 x 8
    int32_t *D_out,        // 16 x 8
    int K,
    int repeat_const_tiles) {
  int lane = threadIdx.x;
  if (lane >= 32) return;

  int groupID = lane / 4;
  int tid = lane % 4;

  auto pack8 = [](const uint8_t *vals) -> uint32_t {
    uint32_t w = 0;
    for (int i = 0; i < 8; ++i) w |= (static_cast<uint32_t>(vals[i] & 0xFu) << (4 * i));
    return w;
  };

  int32_t d0 = C_in[groupID * 8 + 2 * tid];
  int32_t d1 = C_in[groupID * 8 + 2 * tid + 1];
  int32_t d2 = C_in[(groupID + 8) * 8 + 2 * tid];
  int32_t d3 = C_in[(groupID + 8) * 8 + 2 * tid + 1];

  int tiles = repeat_const_tiles > 0 ? repeat_const_tiles : (K / 64);
  for (int t = 0; t < tiles; ++t) {
    int kbase = (repeat_const_tiles > 0) ? 0 : (t * 64);
    uint8_t ba0[8], ba1[8], ba2[8], ba3[8], bb0[8], bb1[8];
    for (int n = 0; n < 8; ++n) {
      ba0[n] = A_nib[groupID * K + kbase + 8 * tid + n];
      ba1[n] = A_nib[(groupID + 8) * K + kbase + 8 * tid + n];
      ba2[n] = A_nib[groupID * K + kbase + 32 + 8 * tid + n];
      ba3[n] = A_nib[(groupID + 8) * K + kbase + 32 + 8 * tid + n];
      bb0[n] = B_nib[(kbase + 8 * tid + n) * 8 + groupID];
      bb1[n] = B_nib[(kbase + 32 + 8 * tid + n) * 8 + groupID];
    }
    mma_int4_m16n8k64_exec<SA_SIGNED, SB_SIGNED>(
        d0, d1, d2, d3,
        pack8(ba0), pack8(ba1), pack8(ba2), pack8(ba3),
        pack8(bb0), pack8(bb1),
        d0, d1, d2, d3);
  }

  D_out[groupID * 8 + 2 * tid] = d0;
  D_out[groupID * 8 + 2 * tid + 1] = d1;
  D_out[(groupID + 8) * 8 + 2 * tid] = d2;
  D_out[(groupID + 8) * 8 + 2 * tid + 1] = d3;
}

static inline int32_t decode_i4(bool is_signed, uint8_t nib) {
  int32_t u = nib & 0xF;
  if (!is_signed) return u;
  return u < 8 ? u : (u - 16);
}

static inline int32_t wrap_s32(int64_t x) {
  return static_cast<int32_t>(static_cast<uint32_t>(x));
}

int main(int argc, char **argv) {
  std::string out_json = (argc > 1) ? argv[1] : "a100_vote_cpasync_sparse_litmus.json";

  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  uint32_t rng = 0xC0FFEE42u;

  // =========================================================================
  // 1. Warp Vote / Ballot / Match / Bit Ops / Stream Compaction
  // =========================================================================
  const int NUM_WARPS = 512;
  std::vector<uint32_t> h_preds(NUM_WARPS * 32);
  std::vector<uint32_t> h_words(NUM_WARPS * 32);
  std::vector<uint32_t> h_bwords(NUM_WARPS * 32);

  for (int w = 0; w < NUM_WARPS; ++w) {
    for (int l = 0; l < 32; ++l) {
      uint32_t p = 0;
      if (w == 0) p = 0;
      else if (w == 1) p = 1;
      else if (w == 2) p = (l == 0) ? 1 : 0;
      else if (w == 3) p = (l == 31) ? 1 : 0;
      else if (w == 4) p = (l % 2 == 0) ? 1 : 0;
      else if (w == 5) p = (l % 2 == 1) ? 1 : 0;
      else p = xorshift32(rng) & 1u;
      h_preds[w * 32 + l] = p;

      // Controlled equivalence classes (4..8 distinct keys per warp) + edge keys
      uint32_t key = (w < 6) ? (uint32_t)(l % (w + 1)) : (xorshift32(rng) % 7u);
      if (w == 6) key = 0x80000000u + (l & 3);
      h_words[w * 32 + l] = key;

      uint32_t bw = xorshift32(rng);
      if (w == 0 && l == 0) bw = 0u;
      if (w == 0 && l == 1) bw = 1u;
      if (w == 0 && l == 2) bw = 0x80000000u;
      if (w == 0 && l == 3) bw = 0xffffffffu;
      if (w == 0 && l == 4) bw = 0x5555aaaau;
      h_bwords[w * 32 + l] = bw;
    }
  }

  uint32_t *d_preds, *d_words, *d_bwords;
  VoteWarpOut *d_vote_out;
  CHECK_CUDA(cudaMalloc(&d_preds, h_preds.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_words, h_words.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_bwords, h_bwords.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_vote_out, NUM_WARPS * sizeof(VoteWarpOut)));
  CHECK_CUDA(cudaMemcpy(d_preds, h_preds.data(), h_preds.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_words, h_words.data(), h_words.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_bwords, h_bwords.data(), h_bwords.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

  vote_bitops_compact_kernel<<<NUM_WARPS, 32>>>(d_preds, d_words, d_bwords, d_vote_out, NUM_WARPS);
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<VoteWarpOut> h_vote_out(NUM_WARPS);
  CHECK_CUDA(cudaMemcpy(h_vote_out.data(), d_vote_out, NUM_WARPS * sizeof(VoteWarpOut), cudaMemcpyDeviceToHost));

  int vote_mismatches = 0, match_mismatches = 0, bitops_mismatches = 0, compact_mismatches = 0;
  for (int w = 0; w < NUM_WARPS; ++w) {
    uint32_t ref_ballot = 0;
    std::vector<uint32_t> ref_compact;
    for (int l = 0; l < 32; ++l) {
      if (h_preds[w * 32 + l]) {
        ref_ballot |= (1u << l);
        ref_compact.push_back(h_words[w * 32 + l]);
      }
    }
    uint32_t ref_all = (ref_ballot == 0xffffffffu) ? 1u : 0u;
    uint32_t ref_any = (ref_ballot != 0u) ? 1u : 0u;

    const VoteWarpOut &got = h_vote_out[w];
    if (got.compact_count != ref_compact.size()) ++compact_mismatches;

    for (int l = 0; l < 32; ++l) {
      if (got.vote_all[l] != ref_all || got.vote_any[l] != ref_any || got.ballot[l] != ref_ballot)
        ++vote_mismatches;

      uint32_t ref_match = 0;
      for (int j = 0; j < 32; ++j) {
        if (h_words[w * 32 + j] == h_words[w * 32 + l]) ref_match |= (1u << j);
      }
      if (got.match_any[l] != ref_match) ++match_mismatches;

      uint32_t bw = h_bwords[w * 32 + l];
      uint32_t ref_lmlt = (l == 0) ? 0u : ((1u << l) - 1u);
      if (got.popc_v[l] != ref_popc32(bw) || got.clz_v[l] != ref_clz32(bw) ||
          got.brev_v[l] != ref_brev32(bw) || got.lanemask_lt_v[l] != ref_lmlt)
        ++bitops_mismatches;

      uint32_t ref_slot = ref_popc32(ref_ballot & ref_lmlt);
      if (got.compact_slot[l] != ref_slot) ++compact_mismatches;
    }
    for (size_t s = 0; s < ref_compact.size(); ++s) {
      if (got.compacted_vals[s] != ref_compact[s]) ++compact_mismatches;
    }
  }
  cudaFree(d_preds);
  cudaFree(d_words);
  cudaFree(d_bwords);
  cudaFree(d_vote_out);

  // =========================================================================
  // 2. General Non-Contraction S-Stage cp.async.ca 16B Ring Pipeline
  // =========================================================================
  // Test S = 2 and S = 3 across full and partial-tail byte lengths (exercising 0..16B zero-fill)
  const int cp_num_tiles = 64;
  const int cp_tail_cases[] = {
      cp_num_tiles * 128,        // exact multiple
      cp_num_tiles * 128 - 4,    // 12B src_size, 4B zero-fill
      cp_num_tiles * 128 - 8,    // 8B src_size, 8B zero-fill
      cp_num_tiles * 128 - 12,   // 4B src_size, 12B zero-fill
      cp_num_tiles * 128 - 52    // 3 full zero-filled chunks + 1 partial 12B chunk
  };
  const int num_tail_cases = 5;

  std::vector<uint32_t> h_gmem(cp_num_tiles * 32);
  for (size_t i = 0; i < h_gmem.size(); ++i) h_gmem[i] = 0x10000000u + static_cast<uint32_t>(i * 2654435761u);

  uint32_t *d_gmem, *d_cp_out;
  uint64_t *d_cp_sums;
  CHECK_CUDA(cudaMalloc(&d_gmem, h_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_cp_out, h_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_cp_sums, cp_num_tiles * sizeof(uint64_t)));
  CHECK_CUDA(cudaMemcpy(d_gmem, h_gmem.data(), h_gmem.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

  int cp_s2_mismatches = 0, cp_s3_mismatches = 0, cp_total_words_checked = 0;
  std::vector<uint32_t> h_cp_out(h_gmem.size());
  std::vector<uint64_t> h_cp_sums(cp_num_tiles);

  for (int tc = 0; tc < num_tail_cases; ++tc) {
    int g_bytes = cp_tail_cases[tc];
    for (int stages = 2; stages <= 3; ++stages) {
      CHECK_CUDA(cudaMemset(d_cp_out, 0x55, h_gmem.size() * sizeof(uint32_t)));
      if (stages == 2)
        cp_async_ring_kernel<2><<<1, 32>>>(d_gmem, g_bytes, cp_num_tiles, d_cp_out, d_cp_sums);
      else
        cp_async_ring_kernel<3><<<1, 32>>>(d_gmem, g_bytes, cp_num_tiles, d_cp_out, d_cp_sums);
      CHECK_CUDA(cudaDeviceSynchronize());
      CHECK_CUDA(cudaMemcpy(h_cp_out.data(), d_cp_out, h_gmem.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
      CHECK_CUDA(cudaMemcpy(h_cp_sums.data(), d_cp_sums, cp_num_tiles * sizeof(uint64_t), cudaMemcpyDeviceToHost));

      for (int t = 0; t < cp_num_tiles; ++t) {
        uint64_t ref_sum = 0;
        for (int w = 0; w < 32; ++w) {
          int byte_off = t * 128 + w * 4;
          uint32_t ref_w = (byte_off + 4 <= g_bytes) ? h_gmem[t * 32 + w] : 0u;
          ref_sum += ref_w;
          if (h_cp_out[t * 32 + w] != ref_w) {
            if (stages == 2) ++cp_s2_mismatches;
            else ++cp_s3_mismatches;
          }
          ++cp_total_words_checked;
        }
        if (h_cp_sums[t] != ref_sum) {
          if (stages == 2) ++cp_s2_mismatches;
          else ++cp_s3_mismatches;
        }
      }
    }
  }

  // Negative control: missing cp.async.wait_group on a cold large buffer (4096 tiles = 512 KB)
  const int neg_tiles = 4096;
  std::vector<uint32_t> h_neg_gmem(neg_tiles * 32);
  for (size_t i = 0; i < h_neg_gmem.size(); ++i) h_neg_gmem[i] = 0x20000000u + static_cast<uint32_t>(i);
  uint32_t *d_neg_gmem, *d_neg_out;
  CHECK_CUDA(cudaMalloc(&d_neg_gmem, h_neg_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_neg_out, h_neg_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_neg_gmem, h_neg_gmem.data(), h_neg_gmem.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  cp_async_ring_neg_missing_wait_kernel<<<1, 32>>>(d_neg_gmem, neg_tiles * 128, neg_tiles, d_neg_out);
  CHECK_CUDA(cudaDeviceSynchronize());
  std::vector<uint32_t> h_neg_out(h_neg_gmem.size());
  CHECK_CUDA(cudaMemcpy(h_neg_out.data(), d_neg_out, h_neg_gmem.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  int cp_neg_mismatches = 0, cp_neg_sentinel_reads = 0;
  for (size_t i = 0; i < h_neg_gmem.size(); ++i) {
    if (h_neg_out[i] != h_neg_gmem[i]) ++cp_neg_mismatches;
    if (h_neg_out[i] == 0xDEADBEEFu) ++cp_neg_sentinel_reads;
  }
  cudaFree(d_gmem);
  cudaFree(d_cp_out);
  cudaFree(d_cp_sums);
  cudaFree(d_neg_gmem);
  cudaFree(d_neg_out);

  // =========================================================================
  // 3. 2:4 Structured Sparse Tensor Core (mma.sp.sync.m16n8k32.f32.f16.f16.f32)
  // =========================================================================
  // Exact integer values in [-4, 4] representable with zero FP16/FP32 rounding error!
  const int SP_CASES = 16;
  const int valid_pairs[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

  uint16_t *d_compA, *d_meta, *d_B;
  float *d_C, *d_D;
  CHECK_CUDA(cudaMalloc(&d_compA, 16 * 16 * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&d_meta, 16 * 2 * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&d_B, 32 * 8 * sizeof(uint16_t)));
  CHECK_CUDA(cudaMalloc(&d_C, 16 * 8 * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&d_D, 16 * 8 * sizeof(float)));

  int sp_safe_cells = 0, sp_safe_mismatches = 0;
  int sp_neg_wrong_meta_cells = 0, sp_neg_wrong_meta_mismatches = 0;

  for (int tc = 0; tc < SP_CASES + 1; ++tc) {
    bool is_neg = (tc == SP_CASES);
    std::vector<float> A_dense(16 * 32, 0.0f);
    std::vector<uint16_t> compA(16 * 16, 0);
    std::vector<uint16_t> meta(16 * 2, 0);
    std::vector<float> B_dense(32 * 8, 0.0f);
    std::vector<uint16_t> B_bits(32 * 8, 0);
    std::vector<float> C_mat(16 * 8, 0.0f);

    for (int r = 0; r < 16; ++r) {
      uint16_t m_lo = 0, m_hi = 0;
      for (int g = 0; g < 8; ++g) {
        int pair_idx = is_neg ? 0 : ((r + g + tc + xorshift32(rng)) % 6);
        int i0 = valid_pairs[pair_idx][0];
        int i1 = valid_pairs[pair_idx][1];
        int v0 = static_cast<int>((xorshift32(rng) % 7u)) - 3;
        int v1 = static_cast<int>((xorshift32(rng) % 7u)) - 3;
        if (is_neg) { v0 = 2; v1 = 3; }
        A_dense[r * 32 + 4 * g + i0] = static_cast<float>(v0);
        A_dense[r * 32 + 4 * g + i1] = static_cast<float>(v1);
        __half h0 = __float2half(static_cast<float>(v0));
        __half h1 = __float2half(static_cast<float>(v1));
        memcpy(&compA[r * 16 + 2 * g + 0], &h0, 2);
        memcpy(&compA[r * 16 + 2 * g + 1], &h1, 2);

        // Corrupt metadata in negative control: swap (0,1) -> (2,3)
        uint16_t mi0 = is_neg ? 2 : static_cast<uint16_t>(i0);
        uint16_t mi1 = is_neg ? 3 : static_cast<uint16_t>(i1);
        uint16_t nibble4 = static_cast<uint16_t>((mi0 & 3u) | ((mi1 & 3u) << 2));
        if (g < 4) m_lo |= static_cast<uint16_t>(nibble4 << (4 * g));
        else m_hi |= static_cast<uint16_t>(nibble4 << (4 * (g - 4)));
      }
      meta[r * 2 + 0] = m_lo;
      meta[r * 2 + 1] = m_hi;
    }

    for (int k = 0; k < 32; ++k) {
      for (int c = 0; c < 8; ++c) {
        int bv = is_neg ? ((k % 4) + 1) : (static_cast<int>(xorshift32(rng) % 7u) - 3);
        B_dense[k * 8 + c] = static_cast<float>(bv);
        __half hb = __float2half(static_cast<float>(bv));
        memcpy(&B_bits[k * 8 + c], &hb, 2);
      }
    }
    for (int i = 0; i < 128; ++i) {
      C_mat[i] = is_neg ? 0.0f : static_cast<float>(static_cast<int>(xorshift32(rng) % 17u) - 8);
    }

    CHECK_CUDA(cudaMemcpy(d_compA, compA.data(), 16 * 16 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_meta, meta.data(), 16 * 2 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_B, B_bits.data(), 32 * 8 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_C, C_mat.data(), 16 * 8 * sizeof(float), cudaMemcpyHostToDevice));

    mma_sp_m16n8k32_f16_kernel<<<1, 32>>>(d_compA, d_meta, d_B, d_C, d_D);
    CHECK_CUDA(cudaDeviceSynchronize());

    std::vector<float> D_got(128);
    CHECK_CUDA(cudaMemcpy(D_got.data(), d_D, 128 * sizeof(float), cudaMemcpyDeviceToHost));

    for (int r = 0; r < 16; ++r) {
      for (int c = 0; c < 8; ++c) {
        float ref = C_mat[r * 8 + c];
        for (int k = 0; k < 32; ++k) ref += A_dense[r * 32 + k] * B_dense[k * 8 + c];
        if (!is_neg) {
          ++sp_safe_cells;
          if (D_got[r * 8 + c] != ref) ++sp_safe_mismatches;
        } else {
          ++sp_neg_wrong_meta_cells;
          if (D_got[r * 8 + c] != ref) ++sp_neg_wrong_meta_mismatches;
        }
      }
    }
  }
  cudaFree(d_compA);
  cudaFree(d_meta);
  cudaFree(d_B);
  cudaFree(d_C);
  cudaFree(d_D);

  // =========================================================================
  // 4. Ampere INT4 Tensor Core (mma.sync.m16n8k64 across all 4 sign combos)
  // =========================================================================
  struct Int4Result {
    std::string name;
    std::string sign_a;
    std::string sign_b;
    int K;
    bool is_neg;
    int total_cells;
    int exact_matches;
    int exact_mismatches;
    int wrap_matches;
    int64_t sample_exact;
    int32_t sample_hw;
  };
  std::vector<Int4Result> i4_results;

  auto run_i4_case = [&](const std::string &name, bool sa_s, bool sb_s,
                         int K, bool fill_worst, int32_t c_init, int repeat_tiles, bool is_neg) {
    int store_K = (repeat_tiles > 0) ? 64 : K;
    std::vector<uint8_t> A(16 * store_K), B(store_K * 8);
    std::vector<int32_t> C(128, c_init), D(128, 0);

    for (size_t i = 0; i < A.size(); ++i) {
      if (fill_worst) A[i] = sa_s ? 0x8u : 0xFu;  // -8 (s4) or 15 (u4)
      else A[i] = static_cast<uint8_t>(xorshift32(rng) & 0xFu);
    }
    for (size_t i = 0; i < B.size(); ++i) {
      if (fill_worst) B[i] = sb_s ? 0x8u : 0xFu;  // -8 (s4) or 15 (u4)
      else B[i] = static_cast<uint8_t>(xorshift32(rng) & 0xFu);
    }
    if (!fill_worst && c_init == 0) {
      for (int i = 0; i < 128; ++i) C[i] = static_cast<int32_t>(xorshift32(rng) % 201u) - 100;
    }

    uint8_t *dA, *dB;
    int32_t *dC, *dD;
    CHECK_CUDA(cudaMalloc(&dA, A.size()));
    CHECK_CUDA(cudaMalloc(&dB, B.size()));
    CHECK_CUDA(cudaMalloc(&dC, 128 * sizeof(int32_t)));
    CHECK_CUDA(cudaMalloc(&dD, 128 * sizeof(int32_t)));
    CHECK_CUDA(cudaMemcpy(dA, A.data(), A.size(), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(dB, B.data(), B.size(), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(dC, C.data(), 128 * sizeof(int32_t), cudaMemcpyHostToDevice));

    if (sa_s && sb_s)
      mma_int4_chain_kernel<1, 1><<<1, 32>>>(dA, dB, dC, dD, store_K, repeat_tiles);
    else if (sa_s && !sb_s)
      mma_int4_chain_kernel<1, 0><<<1, 32>>>(dA, dB, dC, dD, store_K, repeat_tiles);
    else if (!sa_s && sb_s)
      mma_int4_chain_kernel<0, 1><<<1, 32>>>(dA, dB, dC, dD, store_K, repeat_tiles);
    else
      mma_int4_chain_kernel<0, 0><<<1, 32>>>(dA, dB, dC, dD, store_K, repeat_tiles);
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(D.data(), dD, 128 * sizeof(int32_t), cudaMemcpyDeviceToHost));
    cudaFree(dA);
    cudaFree(dB);
    cudaFree(dC);
    cudaFree(dD);

    Int4Result res{name, sa_s ? "s4" : "u4", sb_s ? "s4" : "u4",
                   (repeat_tiles > 0 ? repeat_tiles * 64 : K), is_neg, 128, 0, 0, 0, 0, 0};
    for (int r = 0; r < 16; ++r) {
      for (int c = 0; c < 8; ++c) {
        int64_t exact = C[r * 8 + c];
        if (repeat_tiles > 0) {
          int64_t one = 0;
          for (int k = 0; k < 64; ++k)
            one += static_cast<int64_t>(decode_i4(sa_s, A[r * 64 + k])) *
                   static_cast<int64_t>(decode_i4(sb_s, B[k * 8 + c]));
          exact += one * repeat_tiles;
        } else {
          for (int k = 0; k < K; ++k)
            exact += static_cast<int64_t>(decode_i4(sa_s, A[r * K + k])) *
                     static_cast<int64_t>(decode_i4(sb_s, B[k * 8 + c]));
        }
        int32_t hw = D[r * 8 + c];
        if (r == 0 && c == 0) { res.sample_exact = exact; res.sample_hw = hw; }
        if (static_cast<int64_t>(hw) == exact) ++res.exact_matches;
        else ++res.exact_mismatches;
        if (hw == wrap_s32(exact)) ++res.wrap_matches;
      }
    }
    i4_results.push_back(res);
  };

  // Safe random cases across all 4 sign combinations & K = 64, 512, 4096
  const int ks[3] = {64, 512, 4096};
  for (int ki = 0; ki < 3; ++ki) {
    int K = ks[ki];
    run_i4_case("s4_s4_rand_k" + std::to_string(K), true, true, K, false, 0, 0, false);
    run_i4_case("s4_u4_rand_k" + std::to_string(K), true, false, K, false, 0, 0, false);
    run_i4_case("u4_s4_rand_k" + std::to_string(K), false, true, K, false, 0, 0, false);
    run_i4_case("u4_u4_rand_k" + std::to_string(K), false, false, K, false, 0, 0, false);
  }
  // Worst-case boundary safe K-depths (largest multiple of 64 <= proved threshold)
  // s4*s4: floor(33554431/64) = 524287 tiles -> K = 33,554,368
  // s4*u4: floor(17895697/64) = 279620 tiles -> K = 17,895,680
  // u4*u4: floor(9544371/64)  = 149130 tiles -> K = 9,544,320
  run_i4_case("s4_s4_boundary_safe_k33554368", true, true, 64, true, 0, 524287, false);
  run_i4_case("s4_u4_boundary_safe_k17895680", true, false, 64, true, 0, 279620, false);
  run_i4_case("u4_s4_boundary_safe_k17895680", false, true, 64, true, 0, 279620, false);
  run_i4_case("u4_u4_boundary_safe_k9544320", false, false, 64, true, 0, 149130, false);

  // Negative controls: boundary + 1 tile overflows s32 and matches wrap_s32
  run_i4_case("neg_s4_s4_overflow_k33554432", true, true, 64, true, 0, 524288, true);
  run_i4_case("neg_s4_u4_overflow_k17895744", true, false, 64, true, 0, 279621, true);
  run_i4_case("neg_u4_u4_overflow_k9544384", false, false, 64, true, 0, 149131, true);

  int i4_safe_cells = 0, i4_safe_mismatches = 0;
  int i4_neg_cells = 0, i4_neg_overflows = 0, i4_neg_wrap_matches = 0;
  for (const auto &r : i4_results) {
    if (!r.is_neg) {
      i4_safe_cells += r.total_cells;
      i4_safe_mismatches += r.exact_mismatches;
    } else {
      i4_neg_cells += r.total_cells;
      i4_neg_overflows += r.exact_mismatches;
      i4_neg_wrap_matches += r.wrap_matches;
    }
  }

  bool all_pass =
      (vote_mismatches == 0 && match_mismatches == 0 &&
       bitops_mismatches == 0 && compact_mismatches == 0 &&
       cp_s2_mismatches == 0 && cp_s3_mismatches == 0 &&
       cp_neg_mismatches > 0 &&
       sp_safe_mismatches == 0 && sp_neg_wrong_meta_mismatches == sp_neg_wrong_meta_cells &&
       i4_safe_mismatches == 0 && i4_neg_overflows == i4_neg_cells &&
       i4_neg_wrap_matches == i4_neg_cells);

  std::ofstream jf(out_json);
  jf << "{\n";
  jf << "  \"schema\": \"kcert.track_c.vote_cpasync_sparse_litmus/v1\",\n";
  jf << "  \"gpu_model\": \"" << prop.name << "\",\n";
  jf << "  \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  jf << "  \"sm_arch\": \"sm_80\",\n";
  jf << "  \"status\": \"" << (all_pass ? "PASS" : "FAIL") << "\",\n";
  jf << "  \"warp_vote_bitops_compaction\": {\n";
  jf << "    \"warps_tested\": " << NUM_WARPS << ",\n";
  jf << "    \"lane_checks\": " << (NUM_WARPS * 32) << ",\n";
  jf << "    \"vote_all_any_ballot_mismatches\": " << vote_mismatches << ",\n";
  jf << "    \"match_any_mismatches\": " << match_mismatches << ",\n";
  jf << "    \"popc_clz_brev_lanemask_mismatches\": " << bitops_mismatches << ",\n";
  jf << "    \"stream_compaction_mismatches\": " << compact_mismatches << ",\n";
  jf << "    \"passed\": " << ((vote_mismatches + match_mismatches + bitops_mismatches + compact_mismatches == 0) ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"cp_async_ring_pipeline\": {\n";
  jf << "    \"stages_tested\": [2, 3],\n";
  jf << "    \"tail_zero_fill_cases\": " << num_tail_cases << ",\n";
  jf << "    \"total_words_checked\": " << cp_total_words_checked << ",\n";
  jf << "    \"s2_mismatches\": " << cp_s2_mismatches << ",\n";
  jf << "    \"s3_mismatches\": " << cp_s3_mismatches << ",\n";
  jf << "    \"negative_control_missing_wait\": {\n";
  jf << "      \"tiles\": " << neg_tiles << ",\n";
  jf << "      \"words_checked\": " << (neg_tiles * 32) << ",\n";
  jf << "      \"stale_or_corrupt_reads\": " << cp_neg_mismatches << ",\n";
  jf << "      \"deadbeef_sentinel_reads\": " << cp_neg_sentinel_reads << "\n";
  jf << "    },\n";
  jf << "    \"passed\": " << ((cp_s2_mismatches == 0 && cp_s3_mismatches == 0 && cp_neg_mismatches > 0) ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"mma_sp_2_4_m16n8k32_f16\": {\n";
  jf << "    \"safe_cases\": " << SP_CASES << ",\n";
  jf << "    \"safe_cells_checked\": " << sp_safe_cells << ",\n";
  jf << "    \"safe_exact_mismatches\": " << sp_safe_mismatches << ",\n";
  jf << "    \"negative_control_wrong_metadata\": {\n";
  jf << "      \"cells_checked\": " << sp_neg_wrong_meta_cells << ",\n";
  jf << "      \"mismatches_triggered\": " << sp_neg_wrong_meta_mismatches << "\n";
  jf << "    },\n";
  jf << "    \"passed\": " << ((sp_safe_mismatches == 0 && sp_neg_wrong_meta_mismatches == sp_neg_wrong_meta_cells) ? "true" : "false") << "\n";
  jf << "  },\n";
  jf << "  \"mma_int4_m16n8k64\": {\n";
  jf << "    \"safe_cells_checked\": " << i4_safe_cells << ",\n";
  jf << "    \"safe_exact_mismatches\": " << i4_safe_mismatches << ",\n";
  jf << "    \"negative_control_cells\": " << i4_neg_cells << ",\n";
  jf << "    \"negative_control_overflows_detected\": " << i4_neg_overflows << ",\n";
  jf << "    \"negative_control_wrap_s32_matches\": " << i4_neg_wrap_matches << ",\n";
  jf << "    \"cases\": [\n";
  for (size_t i = 0; i < i4_results.size(); ++i) {
    const auto &r = i4_results[i];
    jf << "      {\"name\": \"" << r.name << "\", \"sign_a\": \"" << r.sign_a
       << "\", \"sign_b\": \"" << r.sign_b << "\", \"K\": " << r.K
       << ", \"is_negative_control\": " << (r.is_neg ? "true" : "false")
       << ", \"exact_matches\": " << r.exact_matches
       << ", \"exact_mismatches\": " << r.exact_mismatches
       << ", \"wrap_s32_matches\": " << r.wrap_matches
       << ", \"sample_exact_int64\": " << r.sample_exact
       << ", \"sample_hw_s32\": " << r.sample_hw << "}"
       << (i + 1 < i4_results.size() ? "," : "") << "\n";
  }
  jf << "    ],\n";
  jf << "    \"passed\": " << ((i4_safe_mismatches == 0 && i4_neg_overflows == i4_neg_cells && i4_neg_wrap_matches == i4_neg_cells) ? "true" : "false") << "\n";
  jf << "  }\n";
  jf << "}\n";
  jf.close();

  printf("Track C A100 Litmus: %s (wrote %s)\n", all_pass ? "PASS" : "FAIL", out_json.c_str());
  printf("  Vote/Match/BitOps/Compaction mismatches: %d / %d / %d / %d\n",
         vote_mismatches, match_mismatches, bitops_mismatches, compact_mismatches);
  printf("  cp.async ring S=2/S=3 mismatches: %d / %d (neg missing-wait stale=%d, sentinel=%d)\n",
         cp_s2_mismatches, cp_s3_mismatches, cp_neg_mismatches, cp_neg_sentinel_reads);
  printf("  mma.sp 2:4 safe mismatches: %d/%d (neg wrong-meta mismatches=%d/%d)\n",
         sp_safe_mismatches, sp_safe_cells, sp_neg_wrong_meta_mismatches, sp_neg_wrong_meta_cells);
  printf("  mma INT4 safe mismatches: %d/%d (neg overflows=%d/%d, wrap_s32=%d/%d)\n",
         i4_safe_mismatches, i4_safe_cells, i4_neg_overflows, i4_neg_cells,
         i4_neg_wrap_matches, i4_neg_cells);
  return all_pass ? 0 : 1;
}
