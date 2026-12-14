// Litmus probe of the shifted-descriptor premise h100_wgmma_sw128_shift_conformance (spec/target/WgmmaSwizzleShift.v;
// h100@v0, adopted 2026-11-16, pending device validation). This is not a compiler lowering.
//
// The premise: a wgmma.mma_async shared-memory descriptor with the 128-byte swizzle, K-major, LBO 16 and SBO 1024
// bytes, whose start lies j rows (128*j bytes, j in 0..6) and q K slices (32*q bytes) past a 1024-byte pattern
// boundary P, with base offset field j (the PTX formula (start >> 7) & 7), reads element (r, k) at the word the
// 128-byte swizzle places at row j + r, word 8*q + k of the region at P. The tap-reuse form of the direct TF32 wgmma
// convolution (emit/WgmmaConvPrinter.v, wc_tr_tap) issues its A operands through such descriptors.
//
// One block of 128 threads (one warpgroup) per case (round, j in 0..7, q in 0..3). The block places a region of
// ROWS = 80 rows of 32 small-integer FP32 words (A) and an N-row tile (B) at 1024-byte aligned shared addresses, in
// the 128-byte swizzle (byte b of the region at b ^ (((b >> 7) & 7) << 4)):
//   place 0: generic stores, then fence.proxy.async.shared::cta and a barrier;
//   place 1: two cp.async.bulk.tensor.2d loads with CU_TENSOR_MAP_SWIZZLE_128B (as the kernel's boxes), mbarrier.
// It then issues one wgmma.mma_async m64nNk8 f32.tf32.tf32 (scale-d 0: D = A*B) with
//   A: start P + 128*j + 32*q, LBO 16, SBO 1024, 128-byte swizzle, base offset by mode:
//      mode 0: j (the refuted v1 form), mode 1: 0 (the v2 premise, #1117), mode 2: (j + 1) & 7 (a deliberately
//      wrong base offset);
//   B: start PB + 32*q (a pattern boundary, base offset 0),
// waits for it and writes D through the accumulator fragment layout. The host compares D with the exact products.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdint>

#define ROWS 80              // A region rows: 64 read rows plus shifts 0..7, padded to a 1024-byte multiple
#define REGION_BYTES (ROWS * 128)
#define CASES_PER_ROUND 32   // 8 shifts x 4 K slices

__device__ __forceinline__ uint32_t swizzled(uint32_t byte) { return byte ^ (((byte >> 7) & 7u) << 4); }

__device__ __forceinline__ uint64_t descriptor(uint32_t address, uint32_t base_offset) {
  return uint64_t((address & 0x3FFFF) >> 4) | (uint64_t(1) << 16) | (uint64_t(1024 >> 4) << 32) |
         (uint64_t(base_offset & 7) << 49) | (uint64_t(1) << 62);
}

__device__ __forceinline__ void mbarrier_wait(uint32_t bar, uint32_t parity) {
  asm volatile("{\n.reg .pred P1;\nWAIT:\nmbarrier.try_wait.parity.shared.b64 P1, [%0], %1, 10000000;\n"
               "@P1 bra.uni DONE;\nbra.uni WAIT;\nDONE:\n}" :: "r"(bar), "r"(parity) : "memory");
}

__device__ __forceinline__ void wgmma_m64n32k8(float (&d)[16], uint64_t da, uint64_t db) {
  asm volatile("{\n.reg .pred p;\nsetp.ne.b32 p, %18, 0;\n"
               "wgmma.mma_async.sync.aligned.m64n32k8.f32.tf32.tf32 {%0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15}, %16, %17, p, 1, 1;\n}"
               : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]), "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7]), "+f"(d[8]), "+f"(d[9]), "+f"(d[10]), "+f"(d[11]), "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15])
               : "l"(da), "l"(db), "r"(0));
}

__device__ __forceinline__ void wgmma_m64n64k8(float (&d)[32], uint64_t da, uint64_t db) {
  asm volatile("{\n.reg .pred p;\nsetp.ne.b32 p, %34, 0;\n"
               "wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32 {%0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15, %16, %17, %18, %19, %20, %21, %22, %23, %24, %25, %26, %27, %28, %29, %30, %31}, %32, %33, p, 1, 1;\n}"
               : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]), "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7]), "+f"(d[8]), "+f"(d[9]), "+f"(d[10]), "+f"(d[11]), "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15]), "+f"(d[16]), "+f"(d[17]), "+f"(d[18]), "+f"(d[19]), "+f"(d[20]), "+f"(d[21]), "+f"(d[22]), "+f"(d[23]), "+f"(d[24]), "+f"(d[25]), "+f"(d[26]), "+f"(d[27]), "+f"(d[28]), "+f"(d[29]), "+f"(d[30]), "+f"(d[31])
               : "l"(da), "l"(db), "r"(0));
}


template <int N>
__device__ __forceinline__ void probe(const float* A, const float* B, float* out, int mode, int place,
                                      const CUtensorMap* amap, const CUtensorMap* bmap) {
  extern __shared__ __align__(1024) uint8_t smem[];
  const int tid = threadIdx.x;
  const int round = blockIdx.x / CASES_PER_ROUND, c = blockIdx.x % CASES_PER_ROUND;
  const int j = c / 4, q = c % 4;
  const uint32_t raw = uint32_t(__cvta_generic_to_shared(smem));
  const uint32_t base = (raw + 1023u) & ~1023u;
  uint8_t* const region = smem + (base - raw);
  const uint32_t sa = base, sb = base + REGION_BYTES, bar = base + REGION_BYTES + N * 128;
  const float* a = A + size_t(round) * ROWS * 32;
  const float* b = B + size_t(round) * 64 * 32;
  if (place == 0) {
    for (int e = tid; e < ROWS * 32; e += blockDim.x)
      *reinterpret_cast<float*>(region + swizzled(4u * e)) = a[e];
    for (int e = tid; e < N * 32; e += blockDim.x)
      *reinterpret_cast<float*>(region + REGION_BYTES + swizzled(4u * e)) = b[e];
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    __syncthreads();
  } else {
    if (tid == 0) {
      asm volatile("mbarrier.init.shared.b64 [%0], 1;" :: "r"(bar) : "memory");
      asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    }
    __syncthreads();
    if (tid == 0) {
      asm volatile("mbarrier.arrive.expect_tx.shared.b64 _, [%0], %1;" :: "r"(bar), "r"(REGION_BYTES + N * 128)
                   : "memory");
      asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, "
                   "%3}], [%4];" :: "r"(sa), "l"(amap), "r"(0), "r"(round * ROWS), "r"(bar) : "memory");
      asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, "
                   "%3}], [%4];" :: "r"(sb), "l"(bmap), "r"(0), "r"(round * 64), "r"(bar) : "memory");
    }
    mbarrier_wait(bar, 0);
  }
  const uint32_t bo = mode == 0 ? uint32_t(j) : mode == 1 ? 0u : uint32_t((j + 1) & 7);
  const uint64_t da = descriptor(sa + 128u * j + 32u * q, bo);
  const uint64_t db = descriptor(sb + 32u * q, 0);
  float d[N / 2];
  for (int i = 0; i < N / 2; ++i) d[i] = 0.0f;
  asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
  if constexpr (N == 32) wgmma_m64n32k8(d, da, db); else wgmma_m64n64k8(d, da, db);
  asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
  // register i of thread t holds D[16*(t/32) + (t%32)/4 + 8*((i/2)%2)][8*(i/4) + 2*(t%4) + i%2]
  float* o = out + size_t(blockIdx.x) * 64 * N;
  for (int i = 0; i < N / 2; ++i) {
    const int row = 16 * (tid / 32) + (tid % 32) / 4 + 8 * ((i / 2) % 2);
    const int col = 8 * (i / 4) + 2 * (tid % 4) + i % 2;
    o[row * N + col] = d[i];
  }
}

__global__ void __launch_bounds__(128) probe32(const float* A, const float* B, float* out, int mode, int place,
                                               const __grid_constant__ CUtensorMap amap,
                                               const __grid_constant__ CUtensorMap bmap) {
  probe<32>(A, B, out, mode, place, &amap, &bmap);
}
__global__ void __launch_bounds__(128) probe64(const float* A, const float* B, float* out, int mode, int place,
                                               const __grid_constant__ CUtensorMap amap,
                                               const __grid_constant__ CUtensorMap bmap) {
  probe<64>(A, B, out, mode, place, &amap, &bmap);
}

static int encode(CUtensorMap* map, float* base, uint64_t rows, uint32_t box_rows) {
  const cuuint64_t dims[2] = {32, rows};
  const cuuint64_t strides[1] = {32 * sizeof(float)};
  const cuuint32_t box[2] = {32, box_rows};
  const cuuint32_t elements[2] = {1, 1};
  return cuTensorMapEncodeTiled(map, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, 2, base, dims, strides, box, elements,
                                CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_128B,
                                CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE) == CUDA_SUCCESS
             ? 0 : 3;
}

// Runs every case of `rounds` rounds for one N (32 or 64), mode and placement. host_a: rounds x ROWS x 32 words,
// host_b: rounds x 64 x 32 words, host_out: rounds x 32 cases x 64 x N words. Returns 0, or a nonzero status.
extern "C" int kdsl_wgmma_shift_litmus(int n, int rounds, int mode, int place, const float* host_a,
                                       const float* host_b, float* host_out, int* sm_count) {
  if (n != 32 && n != 64) return 1;
  int device = 0;
  if (cudaGetDevice(&device) != cudaSuccess) return 2;
  cudaDeviceGetAttribute(sm_count, cudaDevAttrMultiProcessorCount, device);
  const size_t a_words = size_t(rounds) * ROWS * 32, b_words = size_t(rounds) * 64 * 32;
  const size_t out_words = size_t(rounds) * CASES_PER_ROUND * 64 * n;
  float *a = nullptr, *b = nullptr, *out = nullptr;
  if (cudaMalloc(&a, 4 * a_words) || cudaMalloc(&b, 4 * b_words) || cudaMalloc(&out, 4 * out_words)) return 2;
  cudaMemcpy(a, host_a, 4 * a_words, cudaMemcpyHostToDevice);
  cudaMemcpy(b, host_b, 4 * b_words, cudaMemcpyHostToDevice);
  cudaMemset(out, 0xFF, 4 * out_words);  // NaN: an element the kernel did not write cannot match
  CUtensorMap amap, bmap;
  int status = encode(&amap, a, uint64_t(rounds) * ROWS, ROWS);
  if (!status) status = encode(&bmap, b, uint64_t(rounds) * 64, uint32_t(n));
  const int bytes = REGION_BYTES + n * 128 + 64 + 1024;
  if (!status) {
    if (n == 32) {
      cudaFuncSetAttribute(probe32, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes);
      probe32<<<rounds * CASES_PER_ROUND, 128, bytes>>>(a, b, out, mode, place, amap, bmap);
    } else {
      cudaFuncSetAttribute(probe64, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes);
      probe64<<<rounds * CASES_PER_ROUND, 128, bytes>>>(a, b, out, mode, place, amap, bmap);
    }
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) status = 4 + (e == cudaErrorIllegalInstruction ? 2 : 0) + (e == cudaErrorMisalignedAddress ? 3 : 0);
    else cudaMemcpy(host_out, out, 4 * out_words, cudaMemcpyDeviceToHost);
  }
  cudaFree(a); cudaFree(b); cudaFree(out);
  return status;
}
