// Instruction diagnostics for the TF32 wgmma envelope premise (#588, #578).
// This is not a compiler lowering. One warpgroup (128 threads) per block stages four
// caller-supplied cases into one 24576-byte shared buffer in the layout of the KDSL wgmma
// printer (analyses/wgmma/WgmmaGemmPlan.v: A 64 x 32 words at the 1024-aligned base, B 128 x 32
// words at base + 8192, CuTe's Layout_K_SW128_Atom<tfloat32_t>, 128-byte swizzle) and issues,
// for case slot st, one
//   wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32
// with the printer's descriptors (start (base + 32*st) >> 4, LBO 1, SBO 64, swizzle 128B, base
// offset 0), seeded with the case's C (scale-d true) or with no seed (scale-d false).
// A case is A[64][8] (m, k), B[128][8] (n, k) and C, D[64][128] (m, n), FP32 words.
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

__device__ __forceinline__ uint32_t swizzle_word(uint32_t w) { return w ^ (((w / 32) % 8) * 4); }

__device__ __forceinline__ uint64_t descriptor(uint32_t address) {
  return uint64_t((address & 0x3FFFF) >> 4) | (uint64_t(1) << 16) | (uint64_t(64) << 32) | (uint64_t(1) << 62);
}

__global__ void __launch_bounds__(128) probe_wgmma(const uint32_t* a, const uint32_t* b, const uint32_t* c,
                                                   uint32_t* out, int cases, int scale_d) {
  __shared__ __align__(1024) uint32_t buffer[6144];
  const unsigned t = threadIdx.x, first = blockIdx.x * 4;
  for (unsigned i = t; i < 6144; i += 128) buffer[i] = 0;
  __syncthreads();
  for (unsigned st = 0; st < 4; ++st) {
    if (first + st >= unsigned(cases)) break;
    const uint32_t* ca = a + size_t(first + st) * 512;
    const uint32_t* cb = b + size_t(first + st) * 1024;
    for (unsigned i = t; i < 512; i += 128) {
      unsigned m = i / 8, k = i % 8, kk = 8 * st + k;
      buffer[swizzle_word((m / 8) * 256 + (m % 8) * 32 + kk)] = ca[i];
    }
    for (unsigned i = t; i < 1024; i += 128) {
      unsigned n = i / 8, k = i % 8, kk = 8 * st + k;
      buffer[2048 + swizzle_word((n / 8) * 256 + (n % 8) * 32 + kk)] = cb[i];
    }
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  const uint32_t base = uint32_t(__cvta_generic_to_shared(buffer));
  for (unsigned st = 0; st < 4; ++st) {
    if (first + st >= unsigned(cases)) break;
    const uint32_t* cc = c + size_t(first + st) * 8192;
    uint32_t* cd = out + size_t(first + st) * 8192;
    float d[64];
    for (unsigned i = 0; i < 64; ++i) {
      unsigned row = 16 * (t / 32) + (t % 32) / 4 + 8 * ((i / 2) % 2), col = 8 * (i / 4) + 2 * (t % 4) + i % 2;
      d[i] = __uint_as_float(cc[row * 128 + col]);
    }
    uint64_t da = descriptor(base + 32 * st), db = descriptor(base + 8192 + 32 * st);
    asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
    asm volatile("{\n.reg .pred p;\nsetp.ne.b32 p, %66, 0;\n"
                 "wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32 {%0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15, %16, %17, %18, %19, %20, %21, %22, %23, %24, %25, %26, %27, %28, %29, %30, %31, %32, %33, %34, %35, %36, %37, %38, %39, %40, %41, %42, %43, %44, %45, %46, %47, %48, %49, %50, %51, %52, %53, %54, %55, %56, %57, %58, %59, %60, %61, %62, %63}, %64, %65, p, 1, 1;\n}\n"
                 : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]), "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7]), "+f"(d[8]), "+f"(d[9]), "+f"(d[10]), "+f"(d[11]), "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15]), "+f"(d[16]), "+f"(d[17]), "+f"(d[18]), "+f"(d[19]), "+f"(d[20]), "+f"(d[21]), "+f"(d[22]), "+f"(d[23]), "+f"(d[24]), "+f"(d[25]), "+f"(d[26]), "+f"(d[27]), "+f"(d[28]), "+f"(d[29]), "+f"(d[30]), "+f"(d[31]), "+f"(d[32]), "+f"(d[33]), "+f"(d[34]), "+f"(d[35]), "+f"(d[36]), "+f"(d[37]), "+f"(d[38]), "+f"(d[39]), "+f"(d[40]), "+f"(d[41]), "+f"(d[42]), "+f"(d[43]), "+f"(d[44]), "+f"(d[45]), "+f"(d[46]), "+f"(d[47]), "+f"(d[48]), "+f"(d[49]), "+f"(d[50]), "+f"(d[51]), "+f"(d[52]), "+f"(d[53]), "+f"(d[54]), "+f"(d[55]), "+f"(d[56]), "+f"(d[57]), "+f"(d[58]), "+f"(d[59]), "+f"(d[60]), "+f"(d[61]), "+f"(d[62]), "+f"(d[63])
                 : "l"(da), "l"(db), "r"(scale_d) : "memory");
    asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
    asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
    for (unsigned i = 0; i < 64; ++i) {
      unsigned row = 16 * (t / 32) + (t % 32) / 4 + 8 * ((i / 2) % 2), col = 8 * (i / 4) + 2 * (t % 4) + i % 2;
      cd[row * 128 + col] = __float_as_uint(d[i]);
    }
  }
}

static int check_device(int device) {
  cudaError_t status = cudaSetDevice(device);
  if (status != cudaSuccess) return int(status);
  cudaDeviceProp prop;
  status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  if (prop.major != 9 || prop.minor != 0 || (std::strstr(prop.name, "H100") == nullptr && std::strstr(prop.name, "H200") == nullptr))
    return int(cudaErrorInvalidDevice);
  return 0;
}

extern "C" int kdsl_wgmma_tf32_probe(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d, int cases,
                                     int scale_d, int device) {
  if (cases <= 0 || cases > (1 << 16)) return int(cudaErrorInvalidValue);
  int checked = check_device(device);
  if (checked) return checked;
  uint32_t *da = nullptr, *db = nullptr, *dc = nullptr, *dd = nullptr;
  const size_t ab = size_t(cases) * 512 * 4, bb = size_t(cases) * 1024 * 4, cb = size_t(cases) * 8192 * 4;
  cudaError_t status = cudaMalloc(&da, ab);
  if (status == cudaSuccess) status = cudaMalloc(&db, bb);
  if (status == cudaSuccess) status = cudaMalloc(&dc, cb);
  if (status == cudaSuccess) status = cudaMalloc(&dd, cb);
  if (status == cudaSuccess) status = cudaMemcpy(da, a, ab, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(db, b, bb, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemcpy(dc, c, cb, cudaMemcpyHostToDevice);
  if (status == cudaSuccess) status = cudaMemset(dd, 0xff, cb);
  if (status == cudaSuccess) { probe_wgmma<<<(cases + 3) / 4, 128>>>(da, db, dc, dd, cases, scale_d); status = cudaGetLastError(); }
  if (status == cudaSuccess) status = cudaDeviceSynchronize();
  if (status == cudaSuccess) status = cudaMemcpy(d, dd, cb, cudaMemcpyDeviceToHost);
  cudaFree(da); cudaFree(db); cudaFree(dc); cudaFree(dd);
  return int(status);
}

extern "C" int kdsl_wgmma_tf32_device(int device, char* name, char* uuid, int* major, int* minor) {
  cudaDeviceProp prop;
  cudaError_t status = cudaGetDeviceProperties(&prop, device);
  if (status != cudaSuccess) return int(status);
  std::strncpy(name, prop.name, 255);
  std::memcpy(uuid, prop.uuid.bytes, 16);
  *major = prop.major; *minor = prop.minor;
  return 0;
}
