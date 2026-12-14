// Instruction diagnostics for the TF32-input FP32-accumulator MMA premise (#366).
// This is not a compiler lowering. It runs one mma.sync.m16n8k8 TF32 instruction per
// tile on caller-supplied FP32 words and checks cvt.rna.tf32.f32 over every FP32 word.
// The device it accepts is the A100 (compute capability 8.0) unless the build selects
// another profile (#588): KCERT_PROBE_MAJOR/MINOR and up to two name substrings.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

#ifndef KCERT_PROBE_MAJOR
#define KCERT_PROBE_MAJOR 8
#define KCERT_PROBE_MINOR 0
#define KCERT_PROBE_NAME "A100"
#endif
#ifndef KCERT_PROBE_NAME_ALT
#define KCERT_PROBE_NAME_ALT KCERT_PROBE_NAME
#endif

// A is 16x8 row-major, B is 8x8 row-major (k, n), C and D are 16x8 row-major.
__global__ void probe_tiles(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) {
  const unsigned tile = blockIdx.x, g = threadIdx.x >> 2, t = threadIdx.x & 3;
  a += tile * 128; b += tile * 64; c += tile * 128; d += tile * 128;
  uint32_t a0 = a[g * 8 + t], a1 = a[(g + 8) * 8 + t], a2 = a[g * 8 + t + 4], a3 = a[(g + 8) * 8 + t + 4];
  uint32_t b0 = b[t * 8 + g], b1 = b[(t + 4) * 8 + g];
  float c0 = __uint_as_float(c[g * 8 + 2 * t]), c1 = __uint_as_float(c[g * 8 + 2 * t + 1]);
  float c2 = __uint_as_float(c[(g + 8) * 8 + 2 * t]), c3 = __uint_as_float(c[(g + 8) * 8 + 2 * t + 1]);
  float d0, d1, d2, d3;
  asm volatile("mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 "
               "{%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
               : "=f"(d0), "=f"(d1), "=f"(d2), "=f"(d3)
               : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1), "f"(c0), "f"(c1), "f"(c2), "f"(c3));
  d[g * 8 + 2 * t] = __float_as_uint(d0); d[g * 8 + 2 * t + 1] = __float_as_uint(d1);
  d[(g + 8) * 8 + 2 * t] = __float_as_uint(d2); d[(g + 8) * 8 + 2 * t + 1] = __float_as_uint(d3);
}

__device__ __forceinline__ uint32_t cvt_rna(uint32_t word) {
  uint32_t r;
  asm volatile("cvt.rna.tf32.f32 %0, %1;" : "=r"(r) : "f"(__uint_as_float(word)));
  return r;
}

// Measured hardware rule: a non-NaN word adds half a TF32 unit to its magnitude bits and
// clears the 13 low bits (ties away from zero; the carry propagates into the exponent, so the
// largest magnitudes round to infinity). A NaN word only clears its 13 low bits, so a NaN whose
// payload lies in those bits becomes an infinity. KDSL's declared rounding does not use this
// instruction for NaNs; see spec/target/Tf32Numerics.v.
__device__ __forceinline__ uint32_t rna_reference(uint32_t word) {
  if ((word & 0x7fffffffu) > 0x7f800000u) return word & 0xffffe000u;
  return (word + 0x1000u) & 0xffffe000u;
}

__global__ void sweep_cvt(uint64_t start, uint64_t count, unsigned long long* mismatches,
                          uint32_t* first, uint32_t* first_actual) {
  uint64_t stride = uint64_t(gridDim.x) * blockDim.x;
  for (uint64_t i = uint64_t(blockIdx.x) * blockDim.x + threadIdx.x; i < count; i += stride) {
    uint32_t word = uint32_t(start + i);
    uint32_t actual = cvt_rna(word);
    if (actual != rna_reference(word)) {
      unsigned long long previous = atomicAdd(mismatches, 1ull);
      if (previous == 0) { *first = word; *first_actual = actual; }
    }
  }
}

__global__ void convert_words(const uint32_t* in, uint32_t* out, int count) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < count) out[i] = cvt_rna(in[i]);
}

static int check_device(int device) {
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return int(status);
  cudaDeviceProp prop;
  status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  if (prop.major != KCERT_PROBE_MAJOR || prop.minor != KCERT_PROBE_MINOR ||
      (std::strstr(prop.name, KCERT_PROBE_NAME) == nullptr && std::strstr(prop.name, KCERT_PROBE_NAME_ALT) == nullptr))
    return int(cudaErrorInvalidDevice);
  return 0;
}

extern "C" int kdsl_mma_tf32_probe(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d, int tiles,
                                   int device) {
  if (tiles <= 0 || tiles > (1 << 20)) return int(cudaErrorInvalidValue);
  int checked = check_device(device);
  if (checked) return checked;
  uint32_t *da = nullptr, *db = nullptr, *dc = nullptr, *dd = nullptr;
  const size_t ac = size_t(tiles) * 128 * 4, bb = size_t(tiles) * 64 * 4;
  cudaError_t status = cudaMalloc(&da, ac);
  if (status == cudaSuccess) status = cudaMalloc(&db, bb);
  if (status == cudaSuccess) status = cudaMalloc(&dc, ac);
  if (status == cudaSuccess) status = cudaMalloc(&dd, ac);
  if (status == cudaSuccess) status = cudaMemcpy(da, a, ac, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(db, b, bb, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(dc, c, ac, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) { probe_tiles<<<tiles, 32>>>(da, db, dc, dd); status = cudaGetLastError(); }
  if (status == cudaSuccess) status = cudaMemcpy(d, dd, ac, cudaMemcpyDeviceToHost);
  cudaFree(da); cudaFree(db); cudaFree(dc); cudaFree(dd);
  return int(status);
}

extern "C" int kdsl_tf32_convert(const uint32_t* in, uint32_t* out, int count, int device) {
  if (count <= 0 || count > (1 << 24)) return int(cudaErrorInvalidValue);
  int checked = check_device(device);
  if (checked) return checked;
  uint32_t *di = nullptr, *dout = nullptr;
  cudaError_t status = cudaMalloc(&di, size_t(count) * 4);
  if (status == cudaSuccess) status = cudaMalloc(&dout, size_t(count) * 4);
  if (status == cudaSuccess) status = cudaMemcpy(di, in, size_t(count) * 4, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) { convert_words<<<(count + 255) / 256, 256>>>(di, dout, count); status = cudaGetLastError(); }
  if (status == cudaSuccess) status = cudaMemcpy(out, dout, size_t(count) * 4, cudaMemcpyDeviceToHost);
  cudaFree(di); cudaFree(dout);
  return int(status);
}

// Exhaustive check of every FP32 word against the declared reference.
extern "C" int kdsl_tf32_sweep(unsigned long long* mismatches, uint32_t* first, uint32_t* first_actual, int device) {
  int checked = check_device(device);
  if (checked) return checked;
  unsigned long long* dm = nullptr; uint32_t *df = nullptr, *dfa = nullptr;
  cudaError_t status = cudaMalloc(&dm, sizeof(unsigned long long));
  if (status == cudaSuccess) status = cudaMalloc(&df, 4);
  if (status == cudaSuccess) status = cudaMalloc(&dfa, 4);
  if (status == cudaSuccess) status = cudaMemset(dm, 0, sizeof(unsigned long long));
  if (status == cudaSuccess) status = cudaMemset(df, 0, 4);
  if (status == cudaSuccess) status = cudaMemset(dfa, 0, 4);
  for (uint64_t start = 0; status == cudaSuccess && start < (1ull << 32); start += (1ull << 30)) {
    sweep_cvt<<<4096, 256>>>(start, 1ull << 30, dm, df, dfa);
    status = cudaGetLastError();
    if (status == cudaSuccess) status = cudaDeviceSynchronize();
  }
  if (status == cudaSuccess) status = cudaMemcpy(mismatches, dm, sizeof(unsigned long long), cudaMemcpyDeviceToHost);
  if (status == cudaSuccess) status = cudaMemcpy(first, df, 4, cudaMemcpyDeviceToHost);
  if (status == cudaSuccess) status = cudaMemcpy(first_actual, dfa, 4, cudaMemcpyDeviceToHost);
  cudaFree(dm); cudaFree(df); cudaFree(dfa);
  return int(status);
}

extern "C" int kdsl_mma_tf32_device(int device, char* name, char* uuid, int* major, int* minor) {
  cudaDeviceProp prop;
  cudaError_t status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  std::strncpy(name, prop.name, 255);
  std::memcpy(uuid, prop.uuid.bytes, 16);
  *major = prop.major; *minor = prop.minor;
  return 0;
}
