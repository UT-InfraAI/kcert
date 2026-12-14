// Scalar-result probes for FP8 warpgroup matrix multiply-accumulate on sm_90a (#1549).
// One m64n8k32 tile per block: A (64x32) and B (8x32) are K-major FP8 bytes,
// C and D are FP32. The byte layout matches the BF16 m64n8k16 probe: 32 bytes
// of K per row, 128-byte rows, 128-byte swizzle.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

namespace {
constexpr unsigned m = 64, n = 8, k = 32, threads = 128;

__device__ unsigned shared_index(unsigned row, unsigned byte) {
  return row * 128 + (byte ^ ((row % 8) * 16));
}

__device__ uint64_t descriptor(const uint8_t* address) {
  auto base = static_cast<uint32_t>(__cvta_generic_to_shared(address));
  return uint64_t((base & 0x3ffff) >> 4) | (uint64_t(1) << 16) |
         (uint64_t(64) << 32) | (uint64_t(1) << 62);
}

// kind: 0 = e4m3 x e4m3, 1 = e5m2 x e5m2, 2 = e4m3 x e5m2, 3 = e5m2 x e4m3.
template <int kind>
__device__ void mma(float& d0, float& d1, float& d2, float& d3, uint64_t da, uint64_t db) {
#define KCERT_FP8_WGMMA(A, B)                                                        \
  asm volatile("{ .reg .pred p; setp.ne.u32 p, 1, 0; "                               \
               "wgmma.mma_async.sync.aligned.m64n8k32.f32." A "." B " "              \
               "{%0, %1, %2, %3}, %4, %5, p, 1, 1; }"                                \
               : "+f"(d0), "+f"(d1), "+f"(d2), "+f"(d3) : "l"(da), "l"(db) : "memory")
  if constexpr (kind == 0) KCERT_FP8_WGMMA("e4m3", "e4m3");
  else if constexpr (kind == 1) KCERT_FP8_WGMMA("e5m2", "e5m2");
  else if constexpr (kind == 2) KCERT_FP8_WGMMA("e4m3", "e5m2");
  else KCERT_FP8_WGMMA("e5m2", "e4m3");
#undef KCERT_FP8_WGMMA
}

template <int kind>
__global__ void probe(const uint8_t* a, const uint8_t* b, const uint32_t* c, uint32_t* out) {
  a += size_t(blockIdx.x) * m * k;
  b += size_t(blockIdx.x) * n * k;
  c += size_t(blockIdx.x) * m * n;
  out += size_t(blockIdx.x) * m * n;
  unsigned lane = threadIdx.x % 32;
  unsigned row = (threadIdx.x / 32) * 16 + lane / 4;
  unsigned col = (lane % 4) * 2;
  unsigned lo = row * n + col, hi = lo + 8 * n;
  float d0 = __uint_as_float(c[lo]), d1 = __uint_as_float(c[lo + 1]);
  float d2 = __uint_as_float(c[hi]), d3 = __uint_as_float(c[hi + 1]);

  __shared__ __align__(1024) uint8_t staging[(m + n) * 128];
  for (unsigned i = threadIdx.x; i < m * k; i += threads)
    staging[shared_index(i / k, i % k)] = a[i];
  for (unsigned i = threadIdx.x; i < n * k; i += threads)
    staging[shared_index(m + i / k, i % k)] = b[i];

  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  uint64_t da = descriptor(staging);
  uint64_t db = descriptor(staging + m * 128);
  asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
  mma<kind>(d0, d1, d2, d3, da, db);
  asm volatile("wgmma.commit_group.sync.aligned; wgmma.wait_group.sync.aligned 0;" ::: "memory");

  out[lo] = __float_as_uint(d0);
  out[lo + 1] = __float_as_uint(d1);
  out[hi] = __float_as_uint(d2);
  out[hi + 1] = __float_as_uint(d3);
}
}  // namespace

extern "C" int kcert_fp8_mma_device(int device, char* name, char* uuid) {
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return status;
  cudaDeviceProp properties;
  status = cudaGetDeviceProperties(&properties, device);
  if (status != cudaSuccess) return status;
  if (properties.major != 9 || properties.minor != 0) return cudaErrorInvalidDevice;
  std::strncpy(name, properties.name, 255);
  std::memcpy(uuid, properties.uuid.bytes, 16);
  return cudaSuccess;
}

extern "C" int kcert_fp8_mma_probe(int kind, const uint8_t* a, const uint8_t* b, const uint32_t* c,
                                   uint32_t* out, int tiles) {
  if (tiles <= 0 || tiles > (1 << 16) || kind < 0 || kind > 3) return cudaErrorInvalidValue;
  uint8_t *da = nullptr, *db = nullptr;
  uint32_t *dc = nullptr, *dd = nullptr;
  size_t a_bytes = size_t(tiles) * m * k;
  size_t b_bytes = size_t(tiles) * n * k;
  size_t cd_bytes = size_t(tiles) * m * n * sizeof(*c);
  cudaError_t status = cudaMalloc(&da, a_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&db, b_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&dc, cd_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&dd, cd_bytes);
  if (status == cudaSuccess) status = cudaMemcpy(da, a, a_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(db, b, b_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(dc, c, cd_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemset(dd, 0xff, cd_bytes);
  if (status == cudaSuccess) {
    switch (kind) {
      case 0: probe<0><<<tiles, threads>>>(da, db, dc, dd); break;
      case 1: probe<1><<<tiles, threads>>>(da, db, dc, dd); break;
      case 2: probe<2><<<tiles, threads>>>(da, db, dc, dd); break;
      default: probe<3><<<tiles, threads>>>(da, db, dc, dd); break;
    }
    status = cudaGetLastError();
  }
  if (status == cudaSuccess) status = cudaDeviceSynchronize();
  if (status == cudaSuccess) status = cudaMemcpy(out, dd, cd_bytes, cudaMemcpyDeviceToHost);
  cudaFree(da);
  cudaFree(db);
  cudaFree(dc);
  cudaFree(dd);
  return status;
}
