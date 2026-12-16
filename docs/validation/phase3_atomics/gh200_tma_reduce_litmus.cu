// Phase 3A GH200 (sm_90a) Hopper TMA Reduce Litmus Harness
// Validates PTX cp.reduce.async.bulk.tensor.2d.global.shared::cta.add.tile.bulk_group
// for both s32 (exact bitwise + clipping) and f32 (Flocq Higham order-independent
// error envelope), plus a negative control omitting cp.async.bulk.wait_group 0.
//
// Compile-verify locally (even without Hopper GPU):
//   nvcc -arch=sm_90a -ptx -O3 --fmad=false gh200_tma_reduce_litmus.cu -o /tmp/gh200_tma_reduce_litmus.ptx
//   ptxas -arch=sm_90a -O3 --fmad=false /tmp/gh200_tma_reduce_litmus.ptx -o /tmp/gh200_tma_reduce_litmus.cubin
//
// Build & run on GH200 (sm_90a):
//   nvcc -arch=sm_90a -O3 --fmad=false gh200_tma_reduce_litmus.cu -lcuda -o gh200_tma_reduce_litmus
//   ./gh200_tma_reduce_litmus [output_json_path]

#include <cuda.h>
#include <cuda_runtime.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,         \
              cudaGetErrorString(err__));                                      \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

#define CHECK_CU(call)                                                         \
  do {                                                                         \
    CUresult err__ = (call);                                                   \
    if (err__ != CUDA_SUCCESS) {                                               \
      const char* msg__ = "unknown";                                           \
      cuGetErrorString(err__, &msg__);                                         \
      fprintf(stderr, "CU error at %s:%d: %s\n", __FILE__, __LINE__, msg__);   \
      std::exit(1);                                                            \
    }                                                                          \
  } while (0)

static constexpr int TILE_W = 16;
static constexpr int TILE_H = 16;

// ---------------------------------------------------------------------------
// 1. Positive Kernel: 2D TMA Reduce ADD on s32 (exact bitwise + OOB clipping)
// ---------------------------------------------------------------------------
__global__ void kern_tma_reduce_2d_s32(
    const __grid_constant__ CUtensorMap tmap,
    int coord_x, int coord_y, int epochs_per_cta) {
  __shared__ alignas(128) int32_t smem_tile[TILE_H][TILE_W];
  const int tx = static_cast<int>(threadIdx.x);
  const int r = tx / TILE_W;
  const int c = tx % TILE_W;

  for (int ep = 0; ep < epochs_per_cta; ++ep) {
    // Generic shared writes: unique deterministic contribution per (cta, epoch, r, c)
    smem_tile[r][c] = static_cast<int32_t>((static_cast<int>(blockIdx.x) + 1) * 100 +
                                           (ep + 1) * 7 + r * 3 + c);
    __syncthreads();

    // Release generic shared writes to the async proxy
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");

    if (tx == 0) {
      uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(&smem_tile[0][0]));
      asm volatile(
          "cp.reduce.async.bulk.tensor.2d.global.shared::cta.add.tile.bulk_group "
          "[%0, {%1, %2}], [%3];\n"
          "cp.async.bulk.commit_group;\n"
          "cp.async.bulk.wait_group.read 0;\n"
          :
          : "l"(&tmap), "r"(coord_x), "r"(coord_y), "r"(smem_addr)
          : "memory");
    }
    __syncthreads();
  }

  // Drain all bulk-group reductions to global memory before CTA exit
  if (tx == 0) {
    asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
  }
  __syncthreads();
}

// ---------------------------------------------------------------------------
// 2. Positive Kernel: 2D TMA Reduce ADD on f32 (order-independent Flocq bound)
// ---------------------------------------------------------------------------
__global__ void kern_tma_reduce_2d_f32(
    const __grid_constant__ CUtensorMap tmap,
    int coord_x, int coord_y, int epochs_per_cta) {
  __shared__ alignas(128) float smem_tile[TILE_H][TILE_W];
  const int tx = static_cast<int>(threadIdx.x);
  const int r = tx / TILE_W;
  const int c = tx % TILE_W;

  for (int ep = 0; ep < epochs_per_cta; ++ep) {
    // High-dynamic-range exact dyadic FP32 summands:
    // - ep == 0 adds +[2^19, ~1.5*2^19] (pushing partial sums up to ~2^24 where
    //   binary32 ULP is >= 2^-4 .. 2^0, guaranteeing binary32 rounding),
    // - intermediate epochs add odd multiples of 2^-8 in [-29*2^-8, +31*2^-8],
    // - final epoch adds the exact negative -[2^19, ~1.5*2^19] so large terms
    //   cancel mathematically while binary32 retains arrival-order rounding error.
    // Every summand is an exact multiple of 2^-8 with total mass S < 2^26, so
    // the host double reference (ULP <= 2^-26) is 100% mathematically exact.
    int32_t tag = static_cast<int32_t>(blockIdx.x) * epochs_per_cta + ep;
    float v;
    if (ep == 0) {
      v = ldexpf(static_cast<float>(1024 + r * 32 + c), 9);
    } else if (ep == epochs_per_cta - 1) {
      v = -ldexpf(static_cast<float>(1024 + r * 32 + c), 9);
    } else {
      int32_t k = ((tag * 7 + r * 5 + c * 3) % 31) - 15;
      v = ldexpf(static_cast<float>(2 * k + 1), -8);
    }
    smem_tile[r][c] = v;
    __syncthreads();

    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");

    if (tx == 0) {
      uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(&smem_tile[0][0]));
      asm volatile(
          "cp.reduce.async.bulk.tensor.2d.global.shared::cta.add.tile.bulk_group "
          "[%0, {%1, %2}], [%3];\n"
          "cp.async.bulk.commit_group;\n"
          "cp.async.bulk.wait_group.read 0;\n"
          :
          : "l"(&tmap), "r"(coord_x), "r"(coord_y), "r"(smem_addr)
          : "memory");
    }
    __syncthreads();
  }

  if (tx == 0) {
    asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
  }
  __syncthreads();
}

// ---------------------------------------------------------------------------
// 3. Negative Control Kernel: Omitting cp.async.bulk.wait_group 0 (and .read 0)
//    Immediately clobbers shared memory with poison values while TMA reads are
//    in flight and exits without cp.async.bulk.wait_group 0.
// ---------------------------------------------------------------------------
__global__ void kern_tma_reduce_2d_s32_neg_nowait(
    const __grid_constant__ CUtensorMap tmap,
    int coord_x, int coord_y, int epochs_per_cta) {
  __shared__ alignas(128) int32_t smem_tile[TILE_H][TILE_W];
  const int tx = static_cast<int>(threadIdx.x);
  const int r = tx / TILE_W;
  const int c = tx % TILE_W;

  for (int ep = 0; ep < epochs_per_cta; ++ep) {
    smem_tile[r][c] = 1;
    __syncthreads();
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");

    if (tx == 0) {
      uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(&smem_tile[0][0]));
      asm volatile(
          "cp.reduce.async.bulk.tensor.2d.global.shared::cta.add.tile.bulk_group "
          "[%0, {%1, %2}], [%3];\n"
          "cp.async.bulk.commit_group;\n"
          :
          : "l"(&tmap), "r"(coord_x), "r"(coord_y), "r"(smem_addr)
          : "memory");
    }
    // PROTOCOL VIOLATION: no cp.async.bulk.wait_group.read 0 and no wait_group 0;
    // immediately overwrite smem_tile with poison value while async TMA read is live.
    smem_tile[r][c] = 1000000;
    __syncthreads();
  }
}

static double proved_f32_envelope(int n, double S) {
  const double u = std::ldexp(1.0, -24);
  const double eta = std::ldexp(1.0, -150);
  const double nu = static_cast<double>(n) * u;
  const double gamma_n = nu / (1.0 - nu);
  return gamma_n * S + (static_cast<double>(n) / (1.0 - nu)) * eta;
}

static CUtensorMap make_2d_tmap(void* dev_ptr, CUtensorMapDataType dtype, int W, int H) {
  CUtensorMap tmap{};
  cuuint64_t global_dim[2] = {static_cast<cuuint64_t>(W), static_cast<cuuint64_t>(H)};
  cuuint64_t global_strides[1] = {static_cast<cuuint64_t>(W) * 4ULL};
  cuuint32_t box_dim[2] = {static_cast<cuuint32_t>(TILE_W), static_cast<cuuint32_t>(TILE_H)};
  cuuint32_t elem_strides[2] = {1u, 1u};
  CHECK_CU(cuTensorMapEncodeTiled(
      &tmap, dtype, 2, dev_ptr, global_dim, global_strides, box_dim, elem_strides,
      CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
      CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
  return tmap;
}

int main(int argc, char** argv) {
  std::string out_json = (argc > 1) ? argv[1] : "";

  CHECK_CU(cuInit(0));
  int dev = 0;
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, dev));
  int runtime_ver = 0;
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));

  if (prop.major < 9) {
    fprintf(stderr, "Hopper sm_90a GPU required (detected compute capability %d.%d)\n",
            prop.major, prop.minor);
    return 1;
  }

  // Tensor is 24 x 24 (width 24 * 4 = 96 bytes, 16-byte aligned).
  // Reducing a 16 x 16 box at origin (16, 16) tests BOTH in-bounds reduction
  // on [16..23] x [16..23] AND OOB clipping on elements outside [0..23] x [0..23],
  // while origin (0, 0) tests full interior 16 x 16 multi-CTA contention!
  const int W = 24;
  const int H = 24;
  const int N = W * H;
  const int num_ctas = 32;
  const int epochs_per_cta = 4;
  const int total_updates = num_ctas * epochs_per_cta;  // 128 reductions per element

  // -------------------------------------------------------------------------
  // 1. Positive s32 TMA Reduce (interior tile at (0,0) + clipped tile at (16,16))
  // -------------------------------------------------------------------------
  int32_t* d_s32 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_s32, N * sizeof(int32_t)));
  std::vector<int32_t> init_s32(N);
  std::vector<int64_t> ref_s32(N);
  for (int i = 0; i < N; ++i) {
    init_s32[i] = 10000 + i;
    ref_s32[i] = init_s32[i];
  }
  CHECK_CUDA(cudaMemcpy(d_s32, init_s32.data(), N * sizeof(int32_t), cudaMemcpyHostToDevice));
  CUtensorMap tmap_s32 = make_2d_tmap(d_s32, CU_TENSOR_MAP_DATA_TYPE_INT32, W, H);

  kern_tma_reduce_2d_s32<<<num_ctas, TILE_W * TILE_H>>>(tmap_s32, 0, 0, epochs_per_cta);
  kern_tma_reduce_2d_s32<<<num_ctas, TILE_W * TILE_H>>>(tmap_s32, 16, 16, epochs_per_cta);
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<int32_t> h_s32(N);
  CHECK_CUDA(cudaMemcpy(h_s32.data(), d_s32, N * sizeof(int32_t), cudaMemcpyDeviceToHost));

  for (int origin : {0, 16}) {
    for (int cta = 0; cta < num_ctas; ++cta) {
      for (int ep = 0; ep < epochs_per_cta; ++ep) {
        for (int r = 0; r < TILE_H; ++r) {
          for (int c = 0; c < TILE_W; ++c) {
            int gy = origin + r;
            int gx = origin + c;
            if (gy < H && gx < W) {
              ref_s32[gy * W + gx] += (cta + 1) * 100 + (ep + 1) * 7 + r * 3 + c;
            }
          }
        }
      }
    }
  }

  int s32_inbounds_mismatches = 0;
  int s32_clipped_untouched_mismatches = 0;
  for (int y = 0; y < H; ++y) {
    for (int x = 0; x < W; ++x) {
      int idx = y * W + x;
      bool touched = ((x < 16 && y < 16) || (x >= 16 && y >= 16));
      if (touched) {
        if (static_cast<int64_t>(h_s32[idx]) != ref_s32[idx]) ++s32_inbounds_mismatches;
      } else {
        if (h_s32[idx] != init_s32[idx]) ++s32_clipped_untouched_mismatches;
      }
    }
  }

  // -------------------------------------------------------------------------
  // 2. Positive f32 TMA Reduce (interior tile at (0,0) + clipped tile at (16,16))
  //    Run multiple trials to verify binary32 rounding & arrival-order envelope.
  // -------------------------------------------------------------------------
  const int f32_num_trials = 4;
  float* d_f32 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_f32, N * sizeof(float)));
  std::vector<float> init_f32(N);
  std::vector<double> ref_f32(N, 0.0);
  std::vector<double> mass_f32(N, 0.0);
  for (int i = 0; i < N; ++i) {
    init_f32[i] = std::ldexp(static_cast<float>((i % 16) + 1), 6);
    ref_f32[i] = static_cast<double>(init_f32[i]);
    mass_f32[i] = std::fabs(static_cast<double>(init_f32[i]));
  }
  CUtensorMap tmap_f32 = make_2d_tmap(d_f32, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, W, H);

  for (int origin : {0, 16}) {
    for (int cta = 0; cta < num_ctas; ++cta) {
      for (int ep = 0; ep < epochs_per_cta; ++ep) {
        int32_t tag = cta * epochs_per_cta + ep;
        for (int r = 0; r < TILE_H; ++r) {
          for (int c = 0; c < TILE_W; ++c) {
            int gy = origin + r;
            int gx = origin + c;
            if (gy < H && gx < W) {
              float v;
              if (ep == 0) {
                v = std::ldexp(static_cast<float>(1024 + r * 32 + c), 9);
              } else if (ep == epochs_per_cta - 1) {
                v = -std::ldexp(static_cast<float>(1024 + r * 32 + c), 9);
              } else {
                int32_t k = ((tag * 7 + r * 5 + c * 3) % 31) - 15;
                v = std::ldexp(static_cast<float>(2 * k + 1), -8);
              }
              ref_f32[gy * W + gx] += static_cast<double>(v);
              mass_f32[gy * W + gx] += std::fabs(static_cast<double>(v));
            }
          }
        }
      }
    }
  }

  int f32_nonfinite = 0;
  int f32_envelope_violations = 0;
  int f32_untouched_mismatches = 0;
  int f32_elements_with_nonzero_error = 0;
  int f32_elements_with_trial_bit_variance = 0;
  double f32_max_abs_err = 0.0;
  double f32_max_err_ratio = 0.0;
  std::vector<uint32_t> f32_first_trial_bits(N, 0u);
  std::vector<bool> f32_saw_nonzero_err(N, false);
  std::vector<bool> f32_saw_bit_variance(N, false);
  std::vector<float> h_f32(N);

  for (int trial = 0; trial < f32_num_trials; ++trial) {
    CHECK_CUDA(cudaMemcpy(d_f32, init_f32.data(), N * sizeof(float), cudaMemcpyHostToDevice));
    kern_tma_reduce_2d_f32<<<num_ctas, TILE_W * TILE_H>>>(tmap_f32, 0, 0, epochs_per_cta);
    kern_tma_reduce_2d_f32<<<num_ctas, TILE_W * TILE_H>>>(tmap_f32, 16, 16, epochs_per_cta);
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(h_f32.data(), d_f32, N * sizeof(float), cudaMemcpyDeviceToHost));

    for (int y = 0; y < H; ++y) {
      for (int x = 0; x < W; ++x) {
        int idx = y * W + x;
        bool touched = ((x < 16 && y < 16) || (x >= 16 && y >= 16));
        if (!std::isfinite(h_f32[idx])) {
          ++f32_nonfinite;
          continue;
        }
        if (touched) {
          uint32_t bits = 0u;
          std::memcpy(&bits, &h_f32[idx], sizeof(uint32_t));
          if (trial == 0) {
            f32_first_trial_bits[idx] = bits;
          } else if (bits != f32_first_trial_bits[idx]) {
            f32_saw_bit_variance[idx] = true;
          }
          double err = std::fabs(static_cast<double>(h_f32[idx]) - ref_f32[idx]);
          double env = proved_f32_envelope(total_updates, mass_f32[idx]);
          if (err > 0.0) f32_saw_nonzero_err[idx] = true;
          f32_max_abs_err = std::max(f32_max_abs_err, err);
          f32_max_err_ratio = std::max(f32_max_err_ratio, err / env);
          if (err > env) ++f32_envelope_violations;
        } else {
          if (h_f32[idx] != init_f32[idx]) ++f32_untouched_mismatches;
        }
      }
    }
  }
  for (int i = 0; i < N; ++i) {
    if (f32_saw_nonzero_err[i]) ++f32_elements_with_nonzero_error;
    if (f32_saw_bit_variance[i]) ++f32_elements_with_trial_bit_variance;
  }

  // -------------------------------------------------------------------------
  // 3. Negative Control: Omitting cp.async.bulk.wait_group 0 & .read 0
  // -------------------------------------------------------------------------
  CHECK_CUDA(cudaMemset(d_s32, 0, N * sizeof(int32_t)));
  const int neg_epochs = 16;
  kern_tma_reduce_2d_s32_neg_nowait<<<num_ctas, TILE_W * TILE_H>>>(tmap_s32, 0, 0, neg_epochs);
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_s32.data(), d_s32, N * sizeof(int32_t), cudaMemcpyDeviceToHost));

  const int32_t neg_expected_clean = num_ctas * neg_epochs;
  int neg_corrupted_elements = 0;
  for (int r = 0; r < TILE_H; ++r) {
    for (int c = 0; c < TILE_W; ++c) {
      if (h_s32[r * W + c] != neg_expected_clean) ++neg_corrupted_elements;
    }
  }

  cudaFree(d_s32);
  cudaFree(d_f32);

  bool all_positive_pass =
      (s32_inbounds_mismatches == 0) &&
      (s32_clipped_untouched_mismatches == 0) &&
      (f32_nonfinite == 0) &&
      (f32_envelope_violations == 0) &&
      (f32_untouched_mismatches == 0);

  std::ostream* os = &std::cout;
  std::ofstream jf;
  if (!out_json.empty()) {
    jf.open(out_json);
    os = &jf;
  }

  *os << std::setprecision(12);
  *os << "{\n";
  *os << "  \"schema\": \"kcert.phase3a.gh200_tma_reduce_litmus/v1\",\n";
  *os << "  \"device\": {\n";
  *os << "    \"name\": \"" << prop.name << "\",\n";
  *os << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  *os << "    \"cuda_runtime_version\": " << runtime_ver << "\n";
  *os << "  },\n";
  *os << "  \"parameters\": {\n";
  *os << "    \"tensor_w\": " << W << ",\n";
  *os << "    \"tensor_h\": " << H << ",\n";
  *os << "    \"tile_w\": " << TILE_W << ",\n";
  *os << "    \"tile_h\": " << TILE_H << ",\n";
  *os << "    \"num_ctas\": " << num_ctas << ",\n";
  *os << "    \"epochs_per_cta\": " << epochs_per_cta << "\n";
  *os << "  },\n";
  *os << "  \"positive_tests\": {\n";
  *os << "    \"tma_reduce_2d_add_s32\": {\n";
  *os << "      \"inbounds_mismatches\": " << s32_inbounds_mismatches << ",\n";
  *os << "      \"clipped_untouched_mismatches\": " << s32_clipped_untouched_mismatches << "\n";
  *os << "    },\n";
  *os << "    \"tma_reduce_2d_add_f32\": {\n";
  *os << "      \"num_trials\": " << f32_num_trials << ",\n";
  *os << "      \"nonfinite_count\": " << f32_nonfinite << ",\n";
  *os << "      \"envelope_violations\": " << f32_envelope_violations << ",\n";
  *os << "      \"untouched_mismatches\": " << f32_untouched_mismatches << ",\n";
  *os << "      \"elements_with_nonzero_rounding_error\": " << f32_elements_with_nonzero_error << ",\n";
  *os << "      \"elements_with_trial_bit_variance\": " << f32_elements_with_trial_bit_variance << ",\n";
  *os << "      \"max_observed_abs_error\": " << std::scientific << f32_max_abs_err << ",\n";
  *os << "      \"max_error_to_envelope_ratio\": " << f32_max_err_ratio << "\n";
  *os << std::defaultfloat;
  *os << "    }\n";
  *os << "  },\n";
  *os << "  \"negative_controls\": {\n";
  *os << "    \"omit_wait_group_0_and_read_0\": {\n";
  *os << "      \"expected_clean_total\": " << neg_expected_clean << ",\n";
  *os << "      \"corrupted_elements\": " << neg_corrupted_elements << ",\n";
  *os << "      \"negative_control_triggered\": " << (neg_corrupted_elements > 0 ? "true" : "false") << "\n";
  *os << "    }\n";
  *os << "  },\n";
  *os << "  \"summary\": {\n";
  *os << "    \"all_positive_passed\": " << (all_positive_pass ? "true" : "false") << ",\n";
  *os << "    \"negative_control_triggered\": " << (neg_corrupted_elements > 0 ? "true" : "false") << "\n";
  *os << "  }\n";
  *os << "}\n";

  if (!out_json.empty()) {
    jf.close();
  }
  return all_positive_pass ? 0 : 2;
}
