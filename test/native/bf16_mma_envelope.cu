// Scalar-result probes for BF16 matrix multiply-accumulate on sm_80 and sm_90a.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

namespace {
constexpr unsigned k = 16, n = 8;
#ifdef KCERT_BF16_WGMMA
constexpr unsigned m = 64, threads = 128, major = 9;

__device__ unsigned shared_index(unsigned row, unsigned col) {
  return row * 64 + (col ^ ((row % 8) * 8));
}

__device__ uint64_t descriptor(const uint16_t* address) {
  auto base = static_cast<uint32_t>(__cvta_generic_to_shared(address));
  return uint64_t((base & 0x3ffff) >> 4) | (uint64_t(1) << 16) |
         (uint64_t(64) << 32) | (uint64_t(1) << 62);
}
#else
constexpr unsigned m = 16, threads = 32, major = 8;

__device__ uint32_t pair_bits(const uint16_t* words) {
  return uint32_t(words[0]) | (uint32_t(words[1]) << 16);
}
#endif

__global__ void probe(const uint16_t* a, const uint16_t* b, const uint32_t* c, uint32_t* out) {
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

#ifdef KCERT_BF16_WGMMA
  __shared__ __align__(1024) uint16_t staging[(m + n) * 64];
  for (unsigned i = threadIdx.x; i < m * k; i += threads)
    staging[shared_index(i / k, i % k)] = a[i];
  for (unsigned i = threadIdx.x; i < n * k; i += threads)
    staging[shared_index(m + i / k, i % k)] = b[i];

  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  uint64_t da = descriptor(staging);
  uint64_t db = descriptor(staging + m * 64);
  asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
  asm volatile("{ .reg .pred p; setp.ne.u32 p, 1, 0; "
               "wgmma.mma_async.sync.aligned.m64n8k16.f32.bf16.bf16 "
               "{%0, %1, %2, %3}, %4, %5, p, 1, 1, 0, 0; }"
               : "+f"(d0), "+f"(d1), "+f"(d2), "+f"(d3) : "l"(da), "l"(db) : "memory");
  asm volatile("wgmma.commit_group.sync.aligned; wgmma.wait_group.sync.aligned 0;" ::: "memory");
#else
  uint32_t a0 = pair_bits(a + row * k + col);
  uint32_t a1 = pair_bits(a + (row + 8) * k + col);
  uint32_t a2 = pair_bits(a + row * k + col + 8);
  uint32_t a3 = pair_bits(a + (row + 8) * k + col + 8);
  uint32_t b0 = pair_bits(b + row * k + col);
  uint32_t b1 = pair_bits(b + row * k + col + 8);
  asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 "
               "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%0, %1, %2, %3};"
               : "+f"(d0), "+f"(d1), "+f"(d2), "+f"(d3)
               : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1));
#endif

  out[lo] = __float_as_uint(d0);
  out[lo + 1] = __float_as_uint(d1);
  out[hi] = __float_as_uint(d2);
  out[hi + 1] = __float_as_uint(d3);
}
}  // namespace

extern "C" int kcert_bf16_mma_device(int device, char* name, char* uuid) {
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return status;
  cudaDeviceProp properties;
  status = cudaGetDeviceProperties(&properties, device);
  if (status != cudaSuccess) return status;
  if (properties.major != major || properties.minor != 0) return cudaErrorInvalidDevice;
  std::strncpy(name, properties.name, 255);
  std::memcpy(uuid, properties.uuid.bytes, 16);
  return cudaSuccess;
}

extern "C" int kcert_bf16_mma_probe(const uint16_t* a, const uint16_t* b, const uint32_t* c,
                                    uint32_t* out, int tiles) {
  if (tiles <= 0 || tiles > (1 << 16)) return cudaErrorInvalidValue;
  uint16_t *da = nullptr, *db = nullptr;
  uint32_t *dc = nullptr, *dd = nullptr;
  size_t a_bytes = size_t(tiles) * m * k * sizeof(*a);
  size_t b_bytes = size_t(tiles) * n * k * sizeof(*b);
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
    probe<<<tiles, threads>>>(da, db, dc, dd);
    status = cudaGetLastError();
  }
  if (status == cudaSuccess) status = cudaMemcpy(out, dd, cd_bytes, cudaMemcpyDeviceToHost);
  cudaFree(da);
  cudaFree(db);
  cudaFree(dc);
  cudaFree(dd);
  return status;
}

