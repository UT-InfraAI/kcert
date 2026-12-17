// GH200 (sm_90a) Real Numerical Validator for Wave 1C Proved Emitted CUBIN Kernels
//
// Loads and executes ALL 6 KCert Wave 1C sm_90a emitted cubins against a non-zero
// deterministic FP16 GEMM problem C[M x N] = A[M x K] * B[K x N] and verifies
// EVERY SINGLE OUTPUT ELEMENT against an exact CPU FP64 reference with NaN-safe checks:
//   1. fp16-ss            (128 threads, 128B-swizzled SMEM A/B, wgmma.m64n16k16.f32.f16.f16)
//   2. fp16-rs            (128 threads, register-A RS + swizzled SMEM B, f32 acc)
//   3. fp16-rs-f16acc     (128 threads, register-A RS + swizzled SMEM B, f16 acc)
//   4. pingpong-stmatrix  (384 threads, setmaxnreg 40/232, 2-stage TMA ring, wgmma, stmatrix, 2D FP16 TMA store)
//   5. multicast-2x2      (128 threads, cluster_dims(2,2,1), 2D FP16 TMA multicast + wgmma)
//   6. multicast-4x2      (128 threads, cluster_dims(4,2,1), 2D FP16 TMA multicast + wgmma)
//
// Compile-verify locally (sm_90a, 0 warnings):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false \
//        gh200_wave1c_emitted_cubin_litmus.cu -o gh200_wave1c_emitted_cubin_litmus -lcuda
//
// Export cubins & run live on GH200 (sm_90a):
//   python3 docs/validation/wave1c_hopper_passes/export_wave1c_ptx.py --out-dir /tmp/wave1c_cubins
//   ./gh200_wave1c_emitted_cubin_litmus /tmp/wave1c_cubins 128 64 48

#include <cuda.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      std::fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,       \
                   cudaGetErrorString(err__));                                 \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

#define CHECK_CU(call)                                                         \
  do {                                                                         \
    CUresult err__ = (call);                                                   \
    if (err__ != CUDA_SUCCESS) {                                               \
      const char* msg__ = "unknown";                                           \
      cuGetErrorString(err__, &msg__);                                         \
      std::fprintf(stderr, "CU error %s:%d: %s\n", __FILE__, __LINE__, msg__); \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

static std::vector<char> read_binary_file(const std::string& path) {
  std::ifstream in(path, std::ios::binary | std::ios::ate);
  if (!in) {
    std::fprintf(stderr, "[FAIL] Missing required emitted cubin: %s\n", path.c_str());
    std::exit(1);
  }
  const std::streamsize sz = in.tellg();
  if (sz <= 0) {
    std::fprintf(stderr, "[FAIL] Empty emitted cubin: %s\n", path.c_str());
    std::exit(1);
  }
  in.seekg(0, std::ios::beg);
  std::vector<char> buf(static_cast<size_t>(sz));
  if (!in.read(buf.data(), sz)) {
    std::fprintf(stderr, "[FAIL] Failed reading cubin: %s\n", path.c_str());
    std::exit(1);
  }
  return buf;
}

static void encode_fp16_tma_2d(CUtensorMap* out_map, void* dev_ptr,
                               uint64_t inner_elems, uint64_t outer_elems,
                               uint32_t box_inner, uint32_t box_outer) {
  cuuint64_t global_dim[2] = {inner_elems, outer_elems};
  cuuint64_t global_strides[1] = {inner_elems * sizeof(__half)};
  cuuint32_t box_dim[2] = {box_inner, box_outer};
  cuuint32_t elem_strides[2] = {1, 1};
  CHECK_CU(cuTensorMapEncodeTiled(
      out_map, CU_TENSOR_MAP_DATA_TYPE_FLOAT16, 2, dev_ptr, global_dim,
      global_strides, box_dim, elem_strides, CU_TENSOR_MAP_INTERLEAVE_NONE,
      CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_L2_128B,
      CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
}

struct VariantSpec {
  const char* variant;
  const char* cubin_file;
  const char* symbol;
  unsigned block_x;
  unsigned smem_bytes;
  unsigned cluster_x;
  unsigned cluster_y;
  int tma_count;
  bool output_f16;
  double tol;
};

static bool run_and_verify_variant(const std::string& cubin_dir,
                                   const VariantSpec& spec,
                                   unsigned M, unsigned N, unsigned K,
                                   CUdeviceptr d_a, CUdeviceptr d_b,
                                   CUdeviceptr d_c_f32, CUdeviceptr d_c_f16,
                                   CUdeviceptr d_tm_a, CUdeviceptr d_tm_b,
                                   CUdeviceptr d_tm_o,
                                   const std::vector<double>& c_ref) {
  const std::string path = cubin_dir + "/" + spec.cubin_file;
  const std::vector<char> cubin = read_binary_file(path);

  CUmodule mod = nullptr;
  CHECK_CU(cuModuleLoadData(&mod, cubin.data()));
  CUfunction fn = nullptr;
  CHECK_CU(cuModuleGetFunction(&fn, mod, spec.symbol));

  CHECK_CU(cuFuncSetAttribute(
      fn, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
      static_cast<int>(spec.smem_bytes)));

  // Pre-fill output buffer with NaN sentinel so unwritten elements ALWAYS fail.
  if (spec.output_f16) {
    std::vector<uint16_t> sentinel(static_cast<size_t>(M) * N, 0x7E00U);
    CHECK_CU(cuMemcpyHtoD(d_c_f16, sentinel.data(), sentinel.size() * sizeof(uint16_t)));
  } else {
    std::vector<float> sentinel(static_cast<size_t>(M) * N, std::numeric_limits<float>::quiet_NaN());
    CHECK_CU(cuMemcpyHtoD(d_c_f32, sentinel.data(), sentinel.size() * sizeof(float)));
  }

  CUdeviceptr d_c = spec.output_f16 ? d_c_f16 : d_c_f32;
  std::vector<void*> params;
  params.push_back(&d_a);
  params.push_back(&d_b);
  params.push_back(&d_c);
  if (spec.tma_count >= 2) {
    params.push_back(&d_tm_a);
    params.push_back(&d_tm_b);
  }
  if (spec.tma_count >= 3) {
    params.push_back(&d_tm_o);
  }

  unsigned gx = 1, gy = 1;
  if (spec.cluster_x * spec.cluster_y > 1) {
    gx = N / 16U;
    gy = M / 64U;
  } else if (spec.block_x == 384U) {
    gx = (M / 128U) * (N / 16U);
    gy = 1U;
  } else {
    gx = (M / 64U) * (N / 16U);
    gy = 1U;
  }

  if (spec.cluster_x * spec.cluster_y > 1) {
    CUlaunchConfig cfg{};
    cfg.gridDimX = gx;
    cfg.gridDimY = gy;
    cfg.gridDimZ = 1U;
    cfg.blockDimX = spec.block_x;
    cfg.blockDimY = 1U;
    cfg.blockDimZ = 1U;
    cfg.sharedMemBytes = spec.smem_bytes;
    cfg.hStream = nullptr;

    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = spec.cluster_x;
    attr.value.clusterDim.y = spec.cluster_y;
    attr.value.clusterDim.z = 1U;
    cfg.attrs = &attr;
    cfg.numAttrs = 1U;
    CHECK_CU(cuLaunchKernelEx(&cfg, fn, params.data(), nullptr));
  } else {
    CHECK_CU(cuLaunchKernel(
        fn, gx, gy, 1U, spec.block_x, 1U, 1U,
        spec.smem_bytes, nullptr, params.data(), nullptr));
  }
  CHECK_CU(cuCtxSynchronize());
  CHECK_CU(cuModuleUnload(mod));

  double max_err = 0.0;
  double sum_sq = 0.0;
  unsigned mismatches = 0;
  unsigned nonfinite = 0;
  const size_t total = static_cast<size_t>(M) * N;

  if (spec.output_f16) {
    std::vector<__half> h_out(total);
    CHECK_CU(cuMemcpyDtoH(h_out.data(), d_c_f16, total * sizeof(__half)));
    for (size_t i = 0; i < total; ++i) {
      const double hw = static_cast<double>(__half2float(h_out[i]));
      const double ref = c_ref[i];
      const double err = std::fabs(hw - ref);
      if (!std::isfinite(hw)) {
        ++nonfinite;
        ++mismatches;
      } else {
        if (err > max_err) max_err = err;
        sum_sq += err * err;
        if (!(err <= spec.tol)) {
          if (mismatches < 5U) {
            std::fprintf(stderr, "  mismatch %s[%zu]: hw=%.6f ref=%.6f err=%.6f\n",
                         spec.variant, i, hw, ref, err);
          }
          ++mismatches;
        }
      }
    }
  } else {
    std::vector<float> h_out(total);
    CHECK_CU(cuMemcpyDtoH(h_out.data(), d_c_f32, total * sizeof(float)));
    for (size_t i = 0; i < total; ++i) {
      const double hw = static_cast<double>(h_out[i]);
      const double ref = c_ref[i];
      const double err = std::fabs(hw - ref);
      if (!std::isfinite(hw)) {
        ++nonfinite;
        ++mismatches;
      } else {
        if (err > max_err) max_err = err;
        sum_sq += err * err;
        if (!(err <= spec.tol)) {
          if (mismatches < 5U) {
            std::fprintf(stderr, "  mismatch %s[%zu]: hw=%.6f ref=%.6f err=%.6f\n",
                         spec.variant, i, hw, ref, err);
          }
          ++mismatches;
        }
      }
    }
  }

  const double rms_err = std::sqrt(sum_sq / static_cast<double>(total));
  const bool ok = (mismatches == 0U && nonfinite == 0U);
  std::printf("[%s] variant=%-18s grid=(%u,%u,1) block=%u cluster=(%u,%u,1) smem=%u "
              "max_err=%.6e rms_err=%.6e mismatches=%u/%zu nonfinite=%u\n",
              ok ? "PASS" : "FAIL", spec.variant, gx, gy, spec.block_x,
              spec.cluster_x, spec.cluster_y, spec.smem_bytes,
              max_err, rms_err, mismatches, total, nonfinite);
  return ok;
}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr,
                 "Usage: %s <cubin_dir> [M=128] [N=64] [K=48]\n"
                 "Generate cubins first via: python3 docs/validation/wave1c_hopper_passes/export_wave1c_ptx.py --out-dir <cubin_dir>\n",
                 argv[0]);
    return 1;
  }

  const std::string cubin_dir = argv[1];
  const unsigned M = (argc >= 3) ? static_cast<unsigned>(std::atoi(argv[2])) : 128U;
  const unsigned N = (argc >= 4) ? static_cast<unsigned>(std::atoi(argv[3])) : 64U;
  const unsigned K = (argc >= 5) ? static_cast<unsigned>(std::atoi(argv[4])) : 48U;

  if (M == 0U || N == 0U || K == 0U || (M % 128U) != 0U || (N % 64U) != 0U || (K % 16U) != 0U) {
    std::fprintf(stderr, "[FAIL] Shape (%u, %u, %u) must satisfy M%%128==0, N%%64==0, K%%16==0\n",
                 M, N, K);
    return 1;
  }

  CHECK_CU(cuInit(0));
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));
  std::printf("Wave 1C GH200 Numerical Validator: device=%s sm_%d%d shape=(%u,%u,%u)\n",
              prop.name, prop.major, prop.minor, M, N, K);
  if (prop.major < 9) {
    std::fprintf(stderr, "[FAIL] Requires Hopper sm_90a (got sm_%d%d)\n", prop.major, prop.minor);
    return 1;
  }

  // Deterministic non-zero FP16 inputs A[M x K] and B[K x N].
  std::vector<__half> h_a(static_cast<size_t>(M) * K);
  std::vector<__half> h_b(static_cast<size_t>(K) * N);
  for (unsigned m = 0; m < M; ++m) {
    for (unsigned k = 0; k < K; ++k) {
      int code = static_cast<int>((m * 7U + k * 3U) % 11U) - 5;
      if (code == 0) code = 1;
      h_a[static_cast<size_t>(m) * K + k] = __float2half_rn(static_cast<float>(code) * 0.25f);
    }
  }
  for (unsigned k = 0; k < K; ++k) {
    for (unsigned n = 0; n < N; ++n) {
      int code = static_cast<int>((k * 5U + n * 11U) % 9U) - 4;
      if (code == 0) code = -1;
      h_b[static_cast<size_t>(k) * N + n] = __float2half_rn(static_cast<float>(code) * 0.25f);
    }
  }

  // Exact CPU FP64 reference C_ref = A * B.
  std::vector<double> c_ref(static_cast<size_t>(M) * N, 0.0);
  double ref_abs_sum = 0.0;
  for (unsigned m = 0; m < M; ++m) {
    for (unsigned n = 0; n < N; ++n) {
      double acc = 0.0;
      for (unsigned k = 0; k < K; ++k) {
        acc += static_cast<double>(__half2float(h_a[static_cast<size_t>(m) * K + k])) *
               static_cast<double>(__half2float(h_b[static_cast<size_t>(k) * N + n]));
      }
      c_ref[static_cast<size_t>(m) * N + n] = acc;
      ref_abs_sum += std::fabs(acc);
    }
  }
  if (!(ref_abs_sum > 1.0)) {
    std::fprintf(stderr, "[FAIL] Degenerate near-zero reference matrix (sum=%.6f)\n", ref_abs_sum);
    return 1;
  }

  void *buf_a = nullptr, *buf_b = nullptr, *buf_c_f32 = nullptr, *buf_c_f16 = nullptr;
  CHECK_CUDA(cudaMalloc(&buf_a, h_a.size() * sizeof(__half)));
  CHECK_CUDA(cudaMalloc(&buf_b, h_b.size() * sizeof(__half)));
  CHECK_CUDA(cudaMalloc(&buf_c_f32, c_ref.size() * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&buf_c_f16, c_ref.size() * sizeof(__half)));
  CHECK_CUDA(cudaMemcpy(buf_a, h_a.data(), h_a.size() * sizeof(__half), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(buf_b, h_b.data(), h_b.size() * sizeof(__half), cudaMemcpyHostToDevice));

  CUtensorMap h_tm_a{}, h_tm_b{}, h_tm_o{};
  encode_fp16_tma_2d(&h_tm_a, buf_a, K, M, 16U, 64U);
  encode_fp16_tma_2d(&h_tm_b, buf_b, N, K, 16U, 16U);
  encode_fp16_tma_2d(&h_tm_o, buf_c_f16, N, M, 16U, 64U);

  CUtensorMap *d_tm_a = nullptr, *d_tm_b = nullptr, *d_tm_o = nullptr;
  CHECK_CUDA(cudaMalloc(&d_tm_a, sizeof(CUtensorMap)));
  CHECK_CUDA(cudaMalloc(&d_tm_b, sizeof(CUtensorMap)));
  CHECK_CUDA(cudaMalloc(&d_tm_o, sizeof(CUtensorMap)));
  CHECK_CUDA(cudaMemcpy(d_tm_a, &h_tm_a, sizeof(CUtensorMap), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_tm_b, &h_tm_b, sizeof(CUtensorMap), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_tm_o, &h_tm_o, sizeof(CUtensorMap), cudaMemcpyHostToDevice));

  const VariantSpec specs[] = {
      {"fp16-ss",           "fp16-ss.cubin",           "kcert_fp16_ss",           128U, 16384U, 1U, 1U, 0, false, 1e-3},
      {"fp16-rs",           "fp16-rs.cubin",           "kcert_fp16_rs",           128U, 16384U, 1U, 1U, 0, false, 1e-3},
      {"fp16-rs-f16acc",    "fp16-rs-f16acc.cubin",    "kcert_fp16_rs_f16acc",    128U, 16384U, 1U, 1U, 0, true,  2e-2},
      {"pingpong-stmatrix", "pingpong-stmatrix.cubin", "kcert_pingpong_stmatrix", 384U, 49152U, 1U, 1U, 3, true,  2e-2},
      {"multicast-2x2",     "multicast-2x2.cubin",     "kcert_multicast_2x2",     128U, 24576U, 2U, 2U, 2, false, 1e-3},
      {"multicast-4x2",     "multicast-4x2.cubin",     "kcert_multicast_4x2",     128U, 24576U, 4U, 2U, 2, false, 1e-3},
  };

  bool all_ok = true;
  for (const auto& spec : specs) {
    const bool passed = run_and_verify_variant(
        cubin_dir, spec, M, N, K,
        reinterpret_cast<CUdeviceptr>(buf_a),
        reinterpret_cast<CUdeviceptr>(buf_b),
        reinterpret_cast<CUdeviceptr>(buf_c_f32),
        reinterpret_cast<CUdeviceptr>(buf_c_f16),
        reinterpret_cast<CUdeviceptr>(d_tm_a),
        reinterpret_cast<CUdeviceptr>(d_tm_b),
        reinterpret_cast<CUdeviceptr>(d_tm_o),
        c_ref);
    all_ok = all_ok && passed;
  }

  CHECK_CUDA(cudaFree(d_tm_a));
  CHECK_CUDA(cudaFree(d_tm_b));
  CHECK_CUDA(cudaFree(d_tm_o));
  CHECK_CUDA(cudaFree(buf_a));
  CHECK_CUDA(cudaFree(buf_b));
  CHECK_CUDA(cudaFree(buf_c_f32));
  CHECK_CUDA(cudaFree(buf_c_f16));

  if (!all_ok) {
    std::fprintf(stderr, "ONE OR MORE WAVE 1C GH200 NUMERICAL CHECKS FAILED.\n");
    return 1;
  }
  std::printf("ALL 6 WAVE 1C GH200 REAL NUMERICAL CUBIN CHECKS PASSED (ref_abs_sum=%.2f).\n", ref_abs_sum);
  return 0;
}
