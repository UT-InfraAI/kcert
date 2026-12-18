// Standalone GH200 (sm_90a) verification harness for KCert's Wave 1D emitted
// INT8 WGMMA cubin (SpecializedTcPrinter.print_int8_wgmma_kernel).
//
// Usage on GH200:
//   nvcc -O3 -arch=sm_90a gh200_int8_wgmma_verify.cu -lcuda -o gh200_int8_wgmma_verify
//   ./gh200_int8_wgmma_verify <path/to/int8_wgmma_kernel.cubin> [M] [N] [K]
//
// Verifies bit-for-bit equality against an exact int64 CPU reference for
// tiled M x N x K (M % 64 == 0, N % 16 == 0, K % 32 == 0) s8 x s8 -> s32 GEMM.

#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>

#define CHECK_CU(call)                                                         \
  do {                                                                         \
    CUresult r__ = (call);                                                     \
    if (r__ != CUDA_SUCCESS) {                                                 \
      const char* s__ = nullptr;                                               \
      cuGetErrorString(r__, &s__);                                             \
      fprintf(stderr, "CUDA Driver error %s:%d: %s (%d)\n", __FILE__,          \
              __LINE__, s__ ? s__ : "unknown", static_cast<int>(r__));         \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

static uint32_t pack4_s8(int8_t a, int8_t b, int8_t c, int8_t d) {
  return static_cast<uint32_t>(static_cast<uint8_t>(a)) |
         (static_cast<uint32_t>(static_cast<uint8_t>(b)) << 8) |
         (static_cast<uint32_t>(static_cast<uint8_t>(c)) << 16) |
         (static_cast<uint32_t>(static_cast<uint8_t>(d)) << 24);
}

int main(int argc, char** argv) {
  if (argc < 2) {
    fprintf(stderr, "Usage: %s <int8_wgmma_kernel.cubin> [M=64] [N=16] [K=64]\n", argv[0]);
    return 2;
  }
  const char* cubin_path = argv[1];
  const int M = (argc > 2) ? std::atoi(argv[2]) : 64;
  const int N = (argc > 3) ? std::atoi(argv[3]) : 16;
  const int K = (argc > 4) ? std::atoi(argv[4]) : 64;
  if (M <= 0 || N <= 0 || K <= 0 || (M % 64) != 0 || (N % 16) != 0 || (K % 32) != 0) {
    fprintf(stderr, "Invalid geometry M=%d N=%d K=%d (requires M%%64==0, N%%16==0, K%%32==0)\n", M, N, K);
    return 2;
  }

  std::ifstream ifs(cubin_path, std::ios::binary);
  if (!ifs) {
    fprintf(stderr, "Cannot open cubin: %s\n", cubin_path);
    return 1;
  }
  std::vector<char> cubin((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());

  CHECK_CU(cuInit(0));
  CUdevice dev;
  CUcontext ctx;
  CHECK_CU(cuDeviceGet(&dev, 0));
  CHECK_CU(cuDevicePrimaryCtxRetain(&ctx, dev));
  CHECK_CU(cuCtxSetCurrent(ctx));

  CUmodule mod;
  CUfunction fn;
  CHECK_CU(cuModuleLoadData(&mod, cubin.data()));
  CHECK_CU(cuModuleGetFunction(&fn, mod, "int8_wgmma_kernel"));

  std::vector<int8_t> A(M * K);
  std::vector<int8_t> B(N * K);  // col-major: B[col * K + k]
  std::vector<int32_t> C(M * N);
  uint32_t rng = 0x20261217u;
  auto next_rng = [&]() -> uint32_t {
    rng = rng * 1664525u + 1013904223u;
    return rng;
  };
  for (int i = 0; i < M * K; ++i) A[i] = static_cast<int8_t>((next_rng() >> 24) - 128);
  for (int i = 0; i < N * K; ++i) B[i] = static_cast<int8_t>((next_rng() >> 24) - 128);
  for (int i = 0; i < M * N; ++i) C[i] = static_cast<int32_t>(next_rng() % 1001u) - 500;

  const int kw = K / 4;
  std::vector<uint32_t> A_u32(M * kw);
  std::vector<uint32_t> B_u32(N * kw);
  for (int r = 0; r < M; ++r)
    for (int j = 0; j < kw; ++j)
      A_u32[r * kw + j] = pack4_s8(A[r * K + 4 * j], A[r * K + 4 * j + 1], A[r * K + 4 * j + 2], A[r * K + 4 * j + 3]);
  for (int c = 0; c < N; ++c)
    for (int j = 0; j < kw; ++j)
      B_u32[c * kw + j] = pack4_s8(B[c * K + 4 * j], B[c * K + 4 * j + 1], B[c * K + 4 * j + 2], B[c * K + 4 * j + 3]);

  CUdeviceptr dA, dB, dC, dD;
  CHECK_CU(cuMemAlloc(&dA, A_u32.size() * sizeof(uint32_t)));
  CHECK_CU(cuMemAlloc(&dB, B_u32.size() * sizeof(uint32_t)));
  CHECK_CU(cuMemAlloc(&dC, C.size() * sizeof(int32_t)));
  CHECK_CU(cuMemAlloc(&dD, C.size() * sizeof(int32_t)));
  CHECK_CU(cuMemcpyHtoD(dA, A_u32.data(), A_u32.size() * sizeof(uint32_t)));
  CHECK_CU(cuMemcpyHtoD(dB, B_u32.data(), B_u32.size() * sizeof(uint32_t)));
  CHECK_CU(cuMemcpyHtoD(dC, C.data(), C.size() * sizeof(int32_t)));
  CHECK_CU(cuMemsetD32(dD, 0, C.size()));

  void* args[] = {&dA, &dB, &dC, &dD};
  const unsigned grid_x = static_cast<unsigned>((M / 64) * (N / 16));
  CHECK_CU(cuLaunchKernel(fn, grid_x, 1, 1, 128, 1, 1, 0, nullptr, args, nullptr));
  CHECK_CU(cuCtxSynchronize());

  std::vector<int32_t> D(M * N, 0);
  CHECK_CU(cuMemcpyDtoH(D.data(), dD, D.size() * sizeof(int32_t)));

  int mismatches = 0;
  for (int r = 0; r < M; ++r) {
    for (int c = 0; c < N; ++c) {
      int64_t ref = C[r * N + c];
      for (int k = 0; k < K; ++k) ref += static_cast<int64_t>(A[r * K + k]) * static_cast<int64_t>(B[c * K + k]);
      if (D[r * N + c] != static_cast<int32_t>(ref)) {
        if (mismatches < 10) {
          fprintf(stderr, "MISMATCH at (%d,%d): got=%d ref=%lld\n", r, c, D[r * N + c], static_cast<long long>(ref));
        }
        ++mismatches;
      }
    }
  }

  cuMemFree(dA);
  cuMemFree(dB);
  cuMemFree(dC);
  cuMemFree(dD);
  cuModuleUnload(mod);
  cuDevicePrimaryCtxRelease(dev);

  if (mismatches != 0) {
    fprintf(stderr, "FAILED: %d / %d mismatches\n", mismatches, M * N);
    return 1;
  }
  printf("PASSED: Wave 1D emitted int8_wgmma_kernel (%dx%dx%d) matched exact CPU reference (0/%d mismatches)\n", M, N, K, M * N);
  return 0;
}
