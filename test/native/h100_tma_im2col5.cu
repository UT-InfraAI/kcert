// Litmus probe of the rank-5 TMA im2col load premise h100_tma_im2col5_conformance (spec/target/TmaIm2col5.v; h100@v0,
// approved 2026-11-18, pending device validation). This is not a compiler lowering.
//
// A rank-5 packed NDHWC FP32 tensor (C, W, H, D, N) holds a distinct pattern word at every element (never 0). One im2col
// tensor map per case (cuTensorMapEncodeIm2col: element strides 1, no interleave, SWIZZLE_128B, L2 promotion 128B,
// OOB fill none, 32 channels per pixel, P pixels per column, the case's corners) is read by one load per block:
//   thread 0: mbarrier.init 1; fence.mbarrier_init; mbarrier.arrive.expect_tx [bar], 128*P
//             cp.async.bulk.tensor.5d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes
//               [dst], [map, {c, w, h, d, n}], [bar], {ow, oh, od}
//   every thread: mbarrier.try_wait.parity [bar], 0 (bounded: a phase that does not complete in about 2^31 polls
//             records status 1 instead of hanging), then copies the 128*P bytes of the box, as 32-bit words in shared
//             memory byte order, to the block's output row.
// The destination is the 1024-byte aligned dynamic shared memory base plus DST_PAGE(block) * 1024 (pages 0..3), the
// only starts the premise covers. The host (check_h100_tma_im2col5.py) compares every word with the premise's
// placement: element (i, c) at wg_xor_swizzle 3 (dst + 128 i + 4 c) holds the pattern of the i-th pixel of the
// bounding box after the base pixel (W fastest, then H, then D, then N), shifted by the offsets, or +0 outside the tensor.
// A word the load did not write keeps the poison 0xFFFFFFFF written before the load.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdint>

#define MAX_PIXELS 256

struct Load { int c, w, h, d, n, ow, oh, od, page, pad; };

__device__ __forceinline__ uint32_t smem_address(const void* p) {
  return static_cast<uint32_t>(__cvta_generic_to_shared(p));
}

__global__ void __launch_bounds__(128) probe(const __grid_constant__ CUtensorMap map, const Load* loads, int pixels,
                                             uint32_t* out, int* status) {
  extern __shared__ __align__(16) unsigned char raw[];
  const uint32_t base = (smem_address(raw) + 1023u) & ~1023u;
  const Load L = loads[blockIdx.x];
  const uint32_t dst = base + 1024u * uint32_t(L.page);
  const uint32_t bar = base + 4u * 1024u + MAX_PIXELS * 128u;  // after the largest box at the largest page
  const uint32_t bytes = 128u * uint32_t(pixels);
  for (uint32_t k = threadIdx.x; k < bytes / 4; k += blockDim.x)
    asm volatile("st.shared.u32 [%0], %1;" :: "r"(dst + 4 * k), "r"(0xFFFFFFFFu) : "memory");
  __syncthreads();
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared.b64 [%0], 1;" :: "r"(bar) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  }
  __syncthreads();
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.arrive.expect_tx.shared.b64 _, [%0], %1;" :: "r"(bar), "r"(bytes) : "memory");
    const uint16_t ow = static_cast<uint16_t>(L.ow), oh = static_cast<uint16_t>(L.oh), od = static_cast<uint16_t>(L.od);
    asm volatile(
        "cp.async.bulk.tensor.5d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes"
        " [%0], [%1, {%2, %3, %4, %5, %6}], [%7], {%8, %9, %10};"
        :: "r"(dst), "l"(reinterpret_cast<uint64_t>(&map)), "r"(L.c), "r"(L.w), "r"(L.h), "r"(L.d), "r"(L.n),
           "r"(bar), "h"(ow), "h"(oh), "h"(od)
        : "memory");
  }
  uint32_t done = 0;
  for (long long polls = 0; polls < (1ll << 31) && !done; ++polls)
    asm volatile("{\n.reg .pred P1;\nmbarrier.try_wait.parity.shared.b64 P1, [%1], 0;\nselp.u32 %0, 1, 0, P1;\n}"
                 : "=r"(done) : "r"(bar) : "memory");
  if (!done) { if (threadIdx.x == 0) atomicExch(status, 1); return; }
  for (uint32_t k = threadIdx.x; k < bytes / 4; k += blockDim.x) {
    uint32_t v;
    asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : "r"(dst + 4 * k) : "memory");
    out[size_t(blockIdx.x) * (MAX_PIXELS * 32) + k] = v;
  }
}

// One case: the tensor extents (C, W, H, D, N), corners (lower W, H, D; upper W, H, D), P pixels, and `count` loads. The host
// fills the tensor (tensor_words words) and the loads; out holds count * MAX_PIXELS * 32 words.
extern "C" int kdsl_tma_im2col5_litmus(int C, int W, int H, int D, int N, int lw, int lh, int ld, int uw, int uh,
                                       int ud, int pixels,
                                      const uint32_t* host_tensor, int count, const int* host_loads, uint32_t* host_out,
                                      int* sm_count) {
  int device = 0;
  if (cudaGetDevice(&device) != cudaSuccess) return 2;
  cudaDeviceGetAttribute(sm_count, cudaDevAttrMultiProcessorCount, device);
  if (pixels < 1 || pixels > MAX_PIXELS || C % 32) return 3;
  const size_t words = size_t(C) * W * H * D * N, out_words = size_t(count) * MAX_PIXELS * 32;
  uint32_t *tensor = nullptr, *out = nullptr;
  Load* loads = nullptr;
  int* status = nullptr;
  if (cudaMalloc(&tensor, 4 * words) || cudaMalloc(&out, 4 * out_words) || cudaMalloc(&loads, sizeof(Load) * count) ||
      cudaMalloc(&status, sizeof(int)))
    return 2;
  cudaMemcpy(tensor, host_tensor, 4 * words, cudaMemcpyHostToDevice);
  cudaMemcpy(loads, host_loads, sizeof(Load) * count, cudaMemcpyHostToDevice);
  cudaMemset(out, 0xEE, 4 * out_words);
  cudaMemset(status, 0, sizeof(int));
  CUtensorMap map;
  const cuuint64_t dims[5] = {cuuint64_t(C), cuuint64_t(W), cuuint64_t(H), cuuint64_t(D), cuuint64_t(N)};
  const cuuint64_t strides[4] = {cuuint64_t(4) * C, cuuint64_t(4) * C * W, cuuint64_t(4) * C * W * H,
                                 cuuint64_t(4) * C * W * H * D};
  const int lower[3] = {lw, lh, ld}, upper[3] = {uw, uh, ud};
  const cuuint32_t elements[5] = {1, 1, 1, 1, 1};
  CUresult encoded = cuTensorMapEncodeIm2col(&map, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, 5, tensor, dims, strides, lower, upper,
                                             32, cuuint32_t(pixels), elements, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                             CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_L2_128B,
                                             CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
  int result = encoded == CUDA_SUCCESS ? 0 : 10 + int(encoded);
  if (!result) {
    const int bytes = 1024 + 4 * 1024 + MAX_PIXELS * 128 + 64;
    cudaFuncSetAttribute(probe, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes);
    probe<<<count, 128, bytes>>>(map, loads, pixels, out, status);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) result = 4 + (e == cudaErrorIllegalInstruction ? 2 : 0) + (e == cudaErrorMisalignedAddress ? 3 : 0);
    else {
      int timed_out = 0;
      cudaMemcpy(&timed_out, status, sizeof(int), cudaMemcpyDeviceToHost);
      if (timed_out) result = 5;
      cudaMemcpy(host_out, out, 4 * out_words, cudaMemcpyDeviceToHost);
    }
  }
  cudaFree(tensor); cudaFree(out); cudaFree(loads); cudaFree(status);
  return result;
}
