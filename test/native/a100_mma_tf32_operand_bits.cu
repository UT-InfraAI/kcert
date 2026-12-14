// Litmus of the operand-bits premise a100_mma_tf32_operand_bits_conformance (spec/target/MmaTf32OperandBits.v).
// This is not a compiler lowering. Each warp generates the words of one m16n8k8 tile from a counter-based
// generator, runs mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 on the raw A and B words and on the words
// with their 13 low bits cleared (same accumulators), and counts outputs whose bits differ. Mode 4 is the negative
// control: the second run flips bit 13 of every operand word instead, which must change some results.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

__device__ __forceinline__ uint64_t mix(uint64_t x) {
  x += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}
// A word of the family [family]: 0 every bit pattern; 1 sign, exponent in [100, 154] and 23 random fraction
// bits (the GEMM range); 2 the printed word w + 0x1000 of such a word (what the lean kernel feeds); 3 an
// exponent among {0, 1, 254, 255} or in [100, 154] with random fraction bits (subnormals, infinities, NaNs,
// the largest magnitudes).
__device__ __forceinline__ uint32_t word_of(uint64_t r, int family) {
  uint32_t lo = uint32_t(r), hi = uint32_t(r >> 32);
  uint32_t sign = hi & 0x80000000u, fraction = lo & 0x7fffffu;
  switch (family) {
    case 0: return lo;
    case 1: return sign | ((100u + hi % 55u) << 23) | fraction;
    case 2: return (sign | ((100u + hi % 55u) << 23) | fraction) + 0x1000u;
    default: {
      uint32_t pick = (hi >> 8) % 8u;
      uint32_t exponent = pick == 0 ? 0u : pick == 1 ? 1u : pick == 2 ? 254u : pick == 3 ? 255u : 100u + (hi >> 12) % 55u;
      return sign | (exponent << 23) | fraction;
    }
  }
}
__device__ __forceinline__ float accumulator_of(uint64_t r, int family) {
  // Finite accumulators in the GEMM range, or (family 0) every bit pattern.
  if (family == 0) return __uint_as_float(uint32_t(r >> 16));
  uint32_t hi = uint32_t(r >> 32);
  return __uint_as_float((hi & 0x80000000u) | ((110u + hi % 40u) << 23) | (uint32_t(r) & 0x7fffffu));
}
__device__ __forceinline__ void mma(const uint32_t a[4], const uint32_t b[2], const float c[4], float d[4]) {
  asm volatile("mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 "
               "{%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
               : "=f"(d[0]), "=f"(d[1]), "=f"(d[2]), "=f"(d[3])
               : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]),
                 "f"(c[0]), "f"(c[1]), "f"(c[2]), "f"(c[3]));
}

// One warp per tile; tile t of the launch uses the counter (seed, t). mode 0..3: the word family, second run
// cleared; mode 4: family 1, second run with bit 13 flipped (negative control).
__global__ void litmus(uint64_t seed, uint64_t first_tile, uint64_t tiles, int mode,
                       unsigned long long* mismatches, unsigned long long* nan_outputs, uint32_t* first) {
  const unsigned lane = threadIdx.x & 31;
  const uint64_t warps = uint64_t(gridDim.x) * (blockDim.x / 32);
  const int family = mode == 4 ? 1 : mode;
  unsigned long long local = 0, nans = 0;
  for (uint64_t t = (uint64_t(blockIdx.x) * blockDim.x + threadIdx.x) / 32; t < tiles; t += warps) {
    const uint64_t base = mix(seed ^ mix(first_tile + t)) + uint64_t(lane) * 0x100000001b3ull;
    uint32_t a[4], b[2], a2[4], b2[2];
    float c[4], d[4], d2[4];
    for (int i = 0; i < 4; ++i) a[i] = word_of(mix(base + 11 * i + 1), family);
    for (int i = 0; i < 2; ++i) b[i] = word_of(mix(base + 11 * i + 5), family);
    for (int i = 0; i < 4; ++i) c[i] = accumulator_of(mix(base + 11 * i + 9), family);
    for (int i = 0; i < 4; ++i) a2[i] = mode == 4 ? a[i] ^ 0x2000u : a[i] & 0xffffe000u;
    for (int i = 0; i < 2; ++i) b2[i] = mode == 4 ? b[i] ^ 0x2000u : b[i] & 0xffffe000u;
    mma(a, b, c, d);
    mma(a2, b2, c, d2);
    for (int i = 0; i < 4; ++i) {
      uint32_t x = __float_as_uint(d[i]), y = __float_as_uint(d2[i]);
      if ((x & 0x7fffffffu) > 0x7f800000u) ++nans;
      if (x != y) {
        if (local == 0 && atomicCAS(first, 0u, 1u) == 0u) {
          first[1] = uint32_t(first_tile + t); first[2] = uint32_t((first_tile + t) >> 32); first[3] = lane;
          first[4] = uint32_t(i); first[5] = x; first[6] = y;
        }
        ++local;
      }
    }
  }
  if (local) atomicAdd(mismatches, local);
  if (nans) atomicAdd(nan_outputs, nans);
}

extern "C" int kdsl_operand_bits_litmus(uint64_t seed, uint64_t first_tile, uint64_t tiles, int mode, int device,
                                        unsigned long long* mismatches, unsigned long long* nan_outputs, uint32_t* first) {
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return int(status);
  cudaDeviceProp prop;
  status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  if (prop.major != 8 || prop.minor != 0 || std::strstr(prop.name, "A100") == nullptr) return int(cudaErrorInvalidDevice);
  unsigned long long* dm = nullptr;
  uint32_t* df = nullptr;
  status = cudaMalloc(&dm, 16);
  if (status == cudaSuccess) status = cudaMalloc(&df, 32);
  if (status == cudaSuccess) status = cudaMemset(dm, 0, 16);
  if (status == cudaSuccess) status = cudaMemset(df, 0, 32);
  if (status == cudaSuccess) { litmus<<<108 * 16, 256>>>(seed, first_tile, tiles, mode, dm, dm + 1, df); status = cudaGetLastError(); }
  if (status == cudaSuccess) status = cudaDeviceSynchronize();
  unsigned long long host[2] = {0, 0};
  if (status == cudaSuccess) status = cudaMemcpy(host, dm, 16, cudaMemcpyDeviceToHost);
  if (status == cudaSuccess) status = cudaMemcpy(first, df, 28, cudaMemcpyDeviceToHost);
  *mismatches = host[0];
  *nan_outputs = host[1];
  cudaFree(dm); cudaFree(df);
  return int(status);
}
