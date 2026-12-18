// Track C GH200 (sm_90a) Hardware Litmus Suite:
//   1. Warp Vote/Ballot/Match & Bit Ops + Warp Stream Compaction
//   2. General Non-Contraction S-Stage cp.async.ca.shared.global 16B Ring Pipeline
//      (S = 2 and S = 3, exact & partial zero-filled tails)
//   3. 2:4 Structured Sparse Tensor Core
//      (mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32)
//      + wrong-metadata negative control
//
// Compile for Hopper sm_90a (0 errors, 0 warnings, 0 spills):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false -Xcompiler=-Wall,-Wextra gh200_vote_sparse_litmus.cu -o /tmp/gh200_track_c
//   /tmp/gh200_track_c [optional_output.json]

#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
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

__global__ void gh200_vote_match_compact_kernel(
    const uint32_t *preds_in,
    const uint32_t *words_in,
    const uint32_t *bit_words_in,
    VoteWarpOut *out,
    int num_warps) {
  int warp = static_cast<int>(blockIdx.x);
  int lane = static_cast<int>(threadIdx.x);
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

  uint32_t slot = 0, total = 0;
  uint32_t masked = r_ballot & r_lmlt;
  asm volatile("popc.b32 %0, %1;" : "=r"(slot) : "r"(masked));
  asm volatile("popc.b32 %0, %1;" : "=r"(total) : "r"(r_ballot));

  __shared__ uint32_t smem_compact[32];
  smem_compact[lane] = 0xffffffffu;
  __syncwarp();
  if (p) smem_compact[slot] = w;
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
  if (x == 0u) return 32u;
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

template <int STAGES>
__global__ void gh200_cp_async_ring_kernel(
    const uint32_t *gmem,
    int g_bytes,
    int num_tiles,
    uint32_t *out_words,
    uint64_t *out_tile_sums) {
  __shared__ __align__(16) uint32_t smem[STAGES][32];
  int tid = static_cast<int>(threadIdx.x);

  // Initialize SMEM with sentinel so any stale/unsynchronized read is caught immediately
  for (int s = 0; s < STAGES; ++s) smem[s][tid] = 0xDEADBEEFu;
  __syncthreads();

  auto issue_tile = [&](int t) {
    int stage = t % STAGES;
    if (t < num_tiles && tid < 8) {
      int byte_off = t * 128 + tid * 16;
      int rem = g_bytes - byte_off;
      int src_bytes = rem <= 0 ? 0 : (rem >= 16 ? 16 : rem);
      const uint8_t *src_ptr =
          (src_bytes > 0) ? (reinterpret_cast<const uint8_t *>(gmem) + byte_off)
                          : reinterpret_cast<const uint8_t *>(gmem);
      uint32_t smem_addr =
          static_cast<uint32_t>(__cvta_generic_to_shared(&smem[stage][tid * 4]));
      asm volatile("cp.async.ca.shared.global [%0], [%1], 16, %2;\n"
                   :: "r"(smem_addr), "l"(src_ptr), "r"(src_bytes) : "memory");
    }
    asm volatile("cp.async.commit_group;\n" ::: "memory");
  };

  #pragma unroll
  for (int p = 0; p < STAGES - 1; ++p) issue_tile(p);

  for (int k = 0; k < num_tiles; ++k) {
    asm volatile("cp.async.wait_group %0;\n" :: "n"(STAGES - 2) : "memory");
    __syncthreads();

    uint32_t v = smem[k % STAGES][tid];
    out_words[k * 32 + tid] = v;

    uint64_t sum = v;
    for (int d = 16; d >= 1; d >>= 1) sum += __shfl_xor_sync(0xffffffffu, sum, d);
    if (tid == 0) out_tile_sums[k] = sum;

    issue_tile(k + STAGES - 1);
  }
  asm volatile("cp.async.wait_group 0;\n" ::: "memory");
  __syncthreads();
}

// ============================================================================
// Part 3: 2:4 Structured Sparse Tensor Core (mma.sp::ordered_metadata sm_90a)
// ============================================================================

__global__ void gh200_mma_sp_m16n8k32_f16_kernel(
    const uint16_t *compA_bits,
    const uint16_t *meta_rows,
    const uint16_t *B_bits,
    const float *C_in,
    float *D_out) {
  int lane = static_cast<int>(threadIdx.x);
  if (lane >= 32) return;

  int groupID = lane / 4;
  int tid = lane % 4;
  auto pack2 = [](uint16_t lo, uint16_t hi) -> uint32_t {
    return static_cast<uint32_t>(lo) | (static_cast<uint32_t>(hi) << 16);
  };

  uint32_t a0 = pack2(compA_bits[groupID * 16 + 2 * tid],
                      compA_bits[groupID * 16 + 2 * tid + 1]);
  uint32_t a1 = pack2(compA_bits[(groupID + 8) * 16 + 2 * tid],
                      compA_bits[(groupID + 8) * 16 + 2 * tid + 1]);
  uint32_t a2 = pack2(compA_bits[groupID * 16 + 8 + 2 * tid],
                      compA_bits[groupID * 16 + 8 + 2 * tid + 1]);
  uint32_t a3 = pack2(compA_bits[(groupID + 8) * 16 + 8 + 2 * tid],
                      compA_bits[(groupID + 8) * 16 + 8 + 2 * tid + 1]);

  uint32_t b0 = pack2(B_bits[(0 + 2 * tid) * 8 + groupID],
                      B_bits[(0 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b1 = pack2(B_bits[(8 + 2 * tid) * 8 + groupID],
                      B_bits[(8 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b2 = pack2(B_bits[(16 + 2 * tid) * 8 + groupID],
                      B_bits[(16 + 2 * tid + 1) * 8 + groupID]);
  uint32_t b3 = pack2(B_bits[(24 + 2 * tid) * 8 + groupID],
                      B_bits[(24 + 2 * tid + 1) * 8 + groupID]);

  uint32_t e = 0;
  if (tid == 0) e = pack2(meta_rows[groupID * 2 + 0], meta_rows[(groupID + 8) * 2 + 0]);
  else if (tid == 1) e = pack2(meta_rows[groupID * 2 + 1], meta_rows[(groupID + 8) * 2 + 1]);

  float c0 = C_in[groupID * 8 + 2 * tid];
  float c1 = C_in[groupID * 8 + 2 * tid + 1];
  float c2 = C_in[(groupID + 8) * 8 + 2 * tid];
  float c3 = C_in[(groupID + 8) * 8 + 2 * tid + 1];
  float d0 = 0.0f, d1 = 0.0f, d2 = 0.0f, d3 = 0.0f;

  asm volatile(
      "mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32 "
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

int main(int argc, char **argv) {
  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));

  uint32_t rng = 0xC0FFEE42u;

  // =========================================================================
  // 1. Warp Vote / Ballot / Match / Bit Ops / Stream Compaction
  // =========================================================================
  const int NUM_WARPS = 512;
  std::vector<uint32_t> h_preds(static_cast<size_t>(NUM_WARPS * 32), 0u);
  std::vector<uint32_t> h_words(static_cast<size_t>(NUM_WARPS * 32), 0u);
  std::vector<uint32_t> h_bwords(static_cast<size_t>(NUM_WARPS * 32), 0u);

  for (int w = 0; w < NUM_WARPS; ++w) {
    for (int l = 0; l < 32; ++l) {
      uint32_t p = 0u;
      if (w == 0) p = 0u;
      else if (w == 1) p = 1u;
      else if (w == 2) p = (l == 0) ? 1u : 0u;
      else if (w == 3) p = (l == 31) ? 1u : 0u;
      else if (w == 4) p = (l % 2 == 0) ? 1u : 0u;
      else if (w == 5) p = (l % 2 == 1) ? 1u : 0u;
      else p = xorshift32(rng) & 1u;
      h_preds[static_cast<size_t>(w * 32 + l)] = p;

      uint32_t key = (w < 6) ? static_cast<uint32_t>(l % (w + 1)) : (xorshift32(rng) % 7u);
      if (w == 6) key = 0x80000000u + static_cast<uint32_t>(l & 3);
      h_words[static_cast<size_t>(w * 32 + l)] = key;

      uint32_t bw = xorshift32(rng);
      if (w == 0 && l == 0) bw = 0u;
      if (w == 0 && l == 1) bw = 1u;
      if (w == 0 && l == 2) bw = 0x80000000u;
      if (w == 0 && l == 3) bw = 0xffffffffu;
      if (w == 0 && l == 4) bw = 0x5555aaaau;
      h_bwords[static_cast<size_t>(w * 32 + l)] = bw;
    }
  }

  uint32_t *d_preds = nullptr, *d_words = nullptr, *d_bwords = nullptr;
  VoteWarpOut *d_vote_out = nullptr;
  CHECK_CUDA(cudaMalloc(&d_preds, h_preds.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_words, h_words.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_bwords, h_bwords.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_vote_out, static_cast<size_t>(NUM_WARPS) * sizeof(VoteWarpOut)));
  CHECK_CUDA(cudaMemcpy(d_preds, h_preds.data(), h_preds.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_words, h_words.data(), h_words.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_bwords, h_bwords.data(), h_bwords.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemset(d_vote_out, 0, static_cast<size_t>(NUM_WARPS) * sizeof(VoteWarpOut)));

  gh200_vote_match_compact_kernel<<<NUM_WARPS, 32>>>(
      d_preds, d_words, d_bwords, d_vote_out, NUM_WARPS);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<VoteWarpOut> h_vote_out(static_cast<size_t>(NUM_WARPS));
  CHECK_CUDA(cudaMemcpy(h_vote_out.data(), d_vote_out,
                        static_cast<size_t>(NUM_WARPS) * sizeof(VoteWarpOut),
                        cudaMemcpyDeviceToHost));

  int vote_mismatches = 0, match_mismatches = 0, bitops_mismatches = 0, compact_mismatches = 0;
  for (int w = 0; w < NUM_WARPS; ++w) {
    uint32_t ref_ballot = 0u;
    std::vector<uint32_t> ref_compact;
    for (int l = 0; l < 32; ++l) {
      if (h_preds[static_cast<size_t>(w * 32 + l)]) {
        ref_ballot |= (1u << l);
        ref_compact.push_back(h_words[static_cast<size_t>(w * 32 + l)]);
      }
    }
    uint32_t ref_all = (ref_ballot == 0xffffffffu) ? 1u : 0u;
    uint32_t ref_any = (ref_ballot != 0u) ? 1u : 0u;

    const VoteWarpOut &got = h_vote_out[static_cast<size_t>(w)];
    if (got.compact_count != static_cast<uint32_t>(ref_compact.size())) ++compact_mismatches;

    for (int l = 0; l < 32; ++l) {
      if (got.vote_all[l] != ref_all || got.vote_any[l] != ref_any || got.ballot[l] != ref_ballot)
        ++vote_mismatches;

      uint32_t ref_match = 0u;
      for (int j = 0; j < 32; ++j) {
        if (h_words[static_cast<size_t>(w * 32 + j)] == h_words[static_cast<size_t>(w * 32 + l)])
          ref_match |= (1u << j);
      }
      if (got.match_any[l] != ref_match) ++match_mismatches;

      uint32_t bw = h_bwords[static_cast<size_t>(w * 32 + l)];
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
  CHECK_CUDA(cudaFree(d_preds));
  CHECK_CUDA(cudaFree(d_words));
  CHECK_CUDA(cudaFree(d_bwords));
  CHECK_CUDA(cudaFree(d_vote_out));

  // =========================================================================
  // 2. General Non-Contraction S-Stage cp.async.ca 16B Ring Pipeline
  // =========================================================================
  const int cp_num_tiles = 64;
  const int cp_tail_cases[5] = {
      cp_num_tiles * 128,        // exact multiple
      cp_num_tiles * 128 - 4,    // 12B src_size, 4B zero-fill
      cp_num_tiles * 128 - 8,    // 8B src_size, 8B zero-fill
      cp_num_tiles * 128 - 12,   // 4B src_size, 12B zero-fill
      cp_num_tiles * 128 - 52    // 3 full zero-filled chunks + 1 partial 12B chunk
  };

  std::vector<uint32_t> h_gmem(static_cast<size_t>(cp_num_tiles * 32), 0u);
  for (size_t i = 0; i < h_gmem.size(); ++i) {
    h_gmem[i] = 0x10000000u + static_cast<uint32_t>(i * 2654435761u);
  }

  uint32_t *d_gmem = nullptr, *d_cp_out = nullptr;
  uint64_t *d_cp_sums = nullptr;
  CHECK_CUDA(cudaMalloc(&d_gmem, h_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_cp_out, h_gmem.size() * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_cp_sums, static_cast<size_t>(cp_num_tiles) * sizeof(uint64_t)));
  CHECK_CUDA(cudaMemcpy(d_gmem, h_gmem.data(), h_gmem.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

  int cp_s2_mismatches = 0, cp_s3_mismatches = 0, cp_total_words_checked = 0;
  std::vector<uint32_t> h_cp_out(h_gmem.size(), 0u);
  std::vector<uint64_t> h_cp_sums(static_cast<size_t>(cp_num_tiles), 0ULL);

  for (int tc = 0; tc < 5; ++tc) {
    int g_bytes = cp_tail_cases[tc];
    for (int stages = 2; stages <= 3; ++stages) {
      CHECK_CUDA(cudaMemset(d_cp_out, 0x55, h_gmem.size() * sizeof(uint32_t)));
      CHECK_CUDA(cudaMemset(d_cp_sums, 0x55, static_cast<size_t>(cp_num_tiles) * sizeof(uint64_t)));
      if (stages == 2)
        gh200_cp_async_ring_kernel<2><<<1, 32>>>(d_gmem, g_bytes, cp_num_tiles, d_cp_out, d_cp_sums);
      else
        gh200_cp_async_ring_kernel<3><<<1, 32>>>(d_gmem, g_bytes, cp_num_tiles, d_cp_out, d_cp_sums);
      CHECK_CUDA(cudaGetLastError());
      CHECK_CUDA(cudaDeviceSynchronize());

      CHECK_CUDA(cudaMemcpy(h_cp_out.data(), d_cp_out, h_gmem.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
      CHECK_CUDA(cudaMemcpy(h_cp_sums.data(), d_cp_sums,
                            static_cast<size_t>(cp_num_tiles) * sizeof(uint64_t),
                            cudaMemcpyDeviceToHost));

      for (int t = 0; t < cp_num_tiles; ++t) {
        uint64_t ref_sum = 0ULL;
        for (int w = 0; w < 32; ++w) {
          int byte_off = t * 128 + w * 4;
          uint32_t ref_w = (byte_off + 4 <= g_bytes)
                               ? h_gmem[static_cast<size_t>(t * 32 + w)]
                               : 0u;
          ref_sum += ref_w;
          if (h_cp_out[static_cast<size_t>(t * 32 + w)] != ref_w) {
            if (stages == 2) ++cp_s2_mismatches;
            else ++cp_s3_mismatches;
          }
          ++cp_total_words_checked;
        }
        if (h_cp_sums[static_cast<size_t>(t)] != ref_sum) {
          if (stages == 2) ++cp_s2_mismatches;
          else ++cp_s3_mismatches;
        }
      }
    }
  }
  CHECK_CUDA(cudaFree(d_gmem));
  CHECK_CUDA(cudaFree(d_cp_out));
  CHECK_CUDA(cudaFree(d_cp_sums));

  // =========================================================================
  // 3. 2:4 Structured Sparse Tensor Core (mma.sp::ordered_metadata sm_90a)
  // =========================================================================
  const int SP_CASES = 16;
  // All 6 strictly-ordered 2:4 index pairs (0 <= idx0 < idx1 < 4)
  const int valid_pairs[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

  uint16_t *d_compA = nullptr, *d_meta = nullptr, *d_B = nullptr;
  float *d_C = nullptr, *d_D = nullptr;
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
    std::vector<uint16_t> compA(16 * 16, 0u);
    std::vector<uint16_t> meta(16 * 2, 0u);
    std::vector<float> B_dense(32 * 8, 0.0f);
    std::vector<uint16_t> B_bits(32 * 8, 0u);
    std::vector<float> C_mat(16 * 8, 0.0f);

    for (int r = 0; r < 16; ++r) {
      uint16_t m_lo = 0u, m_hi = 0u;
      for (int g = 0; g < 8; ++g) {
        int pair_idx = is_neg ? 0 : static_cast<int>((static_cast<uint32_t>(r + g + tc) + xorshift32(rng)) % 6u);
        int i0 = valid_pairs[pair_idx][0];
        int i1 = valid_pairs[pair_idx][1];
        int v0 = is_neg ? 2 : (static_cast<int>(xorshift32(rng) % 7u) - 3);
        int v1 = is_neg ? 3 : (static_cast<int>(xorshift32(rng) % 7u) - 3);

        A_dense[static_cast<size_t>(r * 32 + 4 * g + i0)] = static_cast<float>(v0);
        A_dense[static_cast<size_t>(r * 32 + 4 * g + i1)] = static_cast<float>(v1);

        __half h0 = __float2half(static_cast<float>(v0));
        __half h1 = __float2half(static_cast<float>(v1));
        memcpy(&compA[static_cast<size_t>(r * 16 + 2 * g + 0)], &h0, 2);
        memcpy(&compA[static_cast<size_t>(r * 16 + 2 * g + 1)], &h1, 2);

        // Negative control uses valid strictly-ordered (2, 3) instead of true support (0, 1)
        uint16_t mi0 = is_neg ? 2u : static_cast<uint16_t>(i0);
        uint16_t mi1 = is_neg ? 3u : static_cast<uint16_t>(i1);
        uint16_t nibble4 = static_cast<uint16_t>((mi0 & 3u) | ((mi1 & 3u) << 2));
        if (g < 4) m_lo |= static_cast<uint16_t>(nibble4 << (4 * g));
        else m_hi |= static_cast<uint16_t>(nibble4 << (4 * (g - 4)));
      }
      meta[static_cast<size_t>(r * 2 + 0)] = m_lo;
      meta[static_cast<size_t>(r * 2 + 1)] = m_hi;
    }

    for (int k = 0; k < 32; ++k) {
      for (int c = 0; c < 8; ++c) {
        int bv = is_neg ? ((k % 4) + 1) : (static_cast<int>(xorshift32(rng) % 7u) - 3);
        B_dense[static_cast<size_t>(k * 8 + c)] = static_cast<float>(bv);
        __half hb = __float2half(static_cast<float>(bv));
        memcpy(&B_bits[static_cast<size_t>(k * 8 + c)], &hb, 2);
      }
    }
    for (int i = 0; i < 128; ++i) {
      C_mat[static_cast<size_t>(i)] =
          is_neg ? 0.0f : static_cast<float>(static_cast<int>(xorshift32(rng) % 17u) - 8);
    }

    CHECK_CUDA(cudaMemcpy(d_compA, compA.data(), 16 * 16 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_meta, meta.data(), 16 * 2 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_B, B_bits.data(), 32 * 8 * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_C, C_mat.data(), 16 * 8 * sizeof(float), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemset(d_D, 0, 16 * 8 * sizeof(float)));

    gh200_mma_sp_m16n8k32_f16_kernel<<<1, 32>>>(d_compA, d_meta, d_B, d_C, d_D);
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());

    std::vector<float> D_got(128, 0.0f);
    CHECK_CUDA(cudaMemcpy(D_got.data(), d_D, 128 * sizeof(float), cudaMemcpyDeviceToHost));

    for (int r = 0; r < 16; ++r) {
      for (int c = 0; c < 8; ++c) {
        float ref = C_mat[static_cast<size_t>(r * 8 + c)];
        for (int k = 0; k < 32; ++k) {
          ref += A_dense[static_cast<size_t>(r * 32 + k)] * B_dense[static_cast<size_t>(k * 8 + c)];
        }
        float got = D_got[static_cast<size_t>(r * 8 + c)];
        if (!is_neg) {
          ++sp_safe_cells;
          if (got != ref) ++sp_safe_mismatches;
        } else {
          ++sp_neg_wrong_meta_cells;
          if (got != ref) ++sp_neg_wrong_meta_mismatches;
        }
      }
    }
  }
  CHECK_CUDA(cudaFree(d_compA));
  CHECK_CUDA(cudaFree(d_meta));
  CHECK_CUDA(cudaFree(d_B));
  CHECK_CUDA(cudaFree(d_C));
  CHECK_CUDA(cudaFree(d_D));

  bool all_passed =
      (vote_mismatches == 0) &&
      (match_mismatches == 0) &&
      (bitops_mismatches == 0) &&
      (compact_mismatches == 0) &&
      (cp_s2_mismatches == 0) &&
      (cp_s3_mismatches == 0) &&
      (sp_safe_mismatches == 0) &&
      (sp_neg_wrong_meta_mismatches == sp_neg_wrong_meta_cells) &&
      (sp_neg_wrong_meta_cells > 0);

  std::ostringstream js;
  js << "{\n";
  js << "  \"device\": \"" << prop.name << "\",\n";
  js << "  \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  js << "  \"warp_vote_bitops_compaction\": {\n";
  js << "    \"warps_tested\": " << NUM_WARPS << ",\n";
  js << "    \"lanes_tested\": " << (NUM_WARPS * 32) << ",\n";
  js << "    \"vote_mismatches\": " << vote_mismatches << ",\n";
  js << "    \"match_any_mismatches\": " << match_mismatches << ",\n";
  js << "    \"bitops_mismatches\": " << bitops_mismatches << ",\n";
  js << "    \"stream_compaction_mismatches\": " << compact_mismatches << "\n";
  js << "  },\n";
  js << "  \"cp_async_ring_pipeline\": {\n";
  js << "    \"tiles_per_case\": " << cp_num_tiles << ",\n";
  js << "    \"tail_cases\": 5,\n";
  js << "    \"total_words_checked\": " << cp_total_words_checked << ",\n";
  js << "    \"s2_mismatches\": " << cp_s2_mismatches << ",\n";
  js << "    \"s3_mismatches\": " << cp_s3_mismatches << "\n";
  js << "  },\n";
  js << "  \"sparse_2_4_mma_ordered_metadata\": {\n";
  js << "    \"safe_cases\": " << SP_CASES << ",\n";
  js << "    \"safe_cells\": " << sp_safe_cells << ",\n";
  js << "    \"safe_mismatches\": " << sp_safe_mismatches << ",\n";
  js << "    \"neg_wrong_meta_cells\": " << sp_neg_wrong_meta_cells << ",\n";
  js << "    \"neg_wrong_meta_mismatches\": " << sp_neg_wrong_meta_mismatches << "\n";
  js << "  },\n";
  js << "  \"all_passed\": " << (all_passed ? "true" : "false") << "\n";
  js << "}\n";

  std::string out_str = js.str();
  fputs(out_str.c_str(), stdout);
  if (argc > 1 && argv[1] != nullptr && argv[1][0] != '\0') {
    std::ofstream ofs(argv[1]);
    ofs << out_str;
  }
  return all_passed ? 0 : 1;
}
