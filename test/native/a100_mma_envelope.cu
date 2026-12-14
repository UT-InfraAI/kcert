// Instruction diagnostics only. This source is outside the compiler backend.
// Fragment coordinates follow PTX ISA 8.3, section 9.7.13.4.8.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

__device__ uint32_t pair_bits(uint16_t low, uint16_t high) {
  return uint32_t(low) | (uint32_t(high) << 16);
}

__global__ void probe_tiles(const uint16_t* a, const uint16_t* b,
                            const uint16_t* c, uint16_t* d) {
  const unsigned tile = blockIdx.x;
  const unsigned group = threadIdx.x >> 2;
  const unsigned thread = threadIdx.x & 3;
  a += tile * 256;
  b += tile * 128;
  c += tile * 128;
  d += tile * 128;
  uint32_t a0 = pair_bits(a[group*16+thread*2], a[group*16+thread*2+1]);
  uint32_t a1 = pair_bits(a[(group+8)*16+thread*2], a[(group+8)*16+thread*2+1]);
  uint32_t a2 = pair_bits(a[group*16+thread*2+8], a[group*16+thread*2+9]);
  uint32_t a3 = pair_bits(a[(group+8)*16+thread*2+8], a[(group+8)*16+thread*2+9]);
  uint32_t b0 = pair_bits(b[(thread*2)*8+group], b[(thread*2+1)*8+group]);
  uint32_t b1 = pair_bits(b[(thread*2+8)*8+group], b[(thread*2+9)*8+group]);
  uint32_t c0 = pair_bits(c[group*8+thread*2], c[group*8+thread*2+1]);
  uint32_t c1 = pair_bits(c[(group+8)*8+thread*2], c[(group+8)*8+thread*2+1]);
  uint32_t d0, d1;
  asm volatile(
      "mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 "
      "{%0, %1}, {%2, %3, %4, %5}, {%6, %7}, {%8, %9};"
      : "=r"(d0), "=r"(d1)
      : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1), "r"(c0), "r"(c1));
  d[group*8+thread*2] = uint16_t(d0);
  d[group*8+thread*2+1] = uint16_t(d0 >> 16);
  d[(group+8)*8+thread*2] = uint16_t(d1);
  d[(group+8)*8+thread*2+1] = uint16_t(d1 >> 16);
}

extern "C" int kdsl_mma_probe(const uint16_t* a, const uint16_t* b,
                               const uint16_t* c, uint16_t* d, int tiles, int device) {
  if (tiles <= 0 || tiles > (1 << 20)) return int(cudaErrorInvalidValue);
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return int(status);
  cudaDeviceProp prop;
  status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  if (prop.major != 8 || prop.minor != 0 || std::strstr(prop.name, "A100") == nullptr)
    return int(cudaErrorInvalidDevice);
  uint16_t *da=nullptr, *db=nullptr, *dc=nullptr, *dd=nullptr;
  const size_t a_bytes = size_t(tiles)*256*sizeof(uint16_t);
  const size_t cd_bytes = size_t(tiles)*128*sizeof(uint16_t);
  // Each failed operation bypasses dependent GPU work. All buffers are freed.
  if (status == cudaSuccess) status = cudaMalloc(&da, a_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&db, cd_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&dc, cd_bytes);
  if (status == cudaSuccess) status = cudaMalloc(&dd, cd_bytes);
  if (status == cudaSuccess) status = cudaMemcpy(da, a, a_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(db, b, cd_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(dc, c, cd_bytes, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) {
    probe_tiles<<<tiles, 32>>>(da, db, dc, dd);
    status = cudaGetLastError();
  }
  if (status == cudaSuccess) status = cudaMemcpy(d, dd, cd_bytes, cudaMemcpyDeviceToHost);
  cudaFree(da); cudaFree(db); cudaFree(dc); cudaFree(dd);
  return int(status);
}

extern "C" int kdsl_mma_device(int device, char* name, char* uuid, int* major, int* minor) {
  cudaDeviceProp prop;
  cudaError_t status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  std::strncpy(name, prop.name, 255);
  std::memcpy(uuid, prop.uuid.bytes, 16);
  *major = prop.major; *minor = prop.minor;
  return 0;
}
