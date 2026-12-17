// Wave 1A A100 (sm_80) Scalar Approx Parity Hardware Litmus Suite:
//   1. div.approx.f32   (4,194,304 pairs in |a|<2^127, b in [1, 2^126]; <= 2 FP32 steps)
//   2. rsqrt.approx.f32 (1,048,576 positive normals; rel_err <= 8990688 / 2^46)
//   3. tanh.approx.f32  (1,048,576 normals + specials; rel_err <= 2^-11 + exact specials)
//   4. sin.approx.f32   (2,097,152 words across [-2*pi,2*pi], [-2^16,2^16], specials; 2^-20 / 2^-6)
//   5. cos.approx.f32   (2,097,152 words across [-2*pi,2*pi], [-2^16,2^16], specials; 2^-20 / 2^-6)
//   + Negative controls for all 5 instructions.
//
// Compile for A100 sm_80:
//   nvcc -gencode arch=compute_80,code=sm_80 -O3 -Xptxas=--fmad=false -Xcompiler=-Wall,-Wextra -Xptxas=-v a100_scalar_approx_parity_litmus.cu -o /tmp/a100_scalar_approx_parity_litmus
// Run:
//   /tmp/a100_scalar_approx_parity_litmus [output.json]

#include <cuda_runtime.h>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>
#include <vector>

#define CHECK_CUDA(call)                                                        \
  do {                                                                          \
    cudaError_t err__ = (call);                                                 \
    if (err__ != cudaSuccess) {                                                 \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,          \
              cudaGetErrorString(err__));                                       \
      exit(1);                                                                  \
    }                                                                           \
  } while (0)

static inline float bits_to_f32(uint32_t u) {
  float f;
  memcpy(&f, &u, sizeof(f));
  return f;
}

static inline int64_t fp32_word_order(uint32_t u) {
  int64_t mag = static_cast<int64_t>(u & 0x7fffffffu);
  return (u & 0x80000000u) ? -mag : mag;
}

static inline bool fp32_is_finite_bits(uint32_t u) {
  return (u & 0x7f800000u) < 0x7f800000u;
}

static inline bool fp32_is_nan_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0x7f800000u && (u & 0x007fffffu) != 0u;
}

static inline bool fp32_is_inf_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0x7f800000u && (u & 0x007fffffu) == 0u;
}

static inline bool fp32_is_zero_bits(uint32_t u) {
  return (u & 0x7fffffffu) == 0u;
}

static inline bool fp32_is_subnormal_bits(uint32_t u) {
  return (u & 0x7f800000u) == 0u && (u & 0x007fffffu) != 0u;
}

static inline uint32_t xorshift32(uint32_t &s) {
  s ^= s << 13;
  s ^= s >> 17;
  s ^= s << 5;
  return s;
}

// ============================================================================
// Device Kernels (PTX non-FTZ approximate instructions)
// ============================================================================

__global__ void div_approx_kernel(const uint32_t *a_in, const uint32_t *b_in,
                                  uint32_t *y_approx, uint32_t *y_rn, int n) {
  int idx = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
  if (idx >= n) return;
  float a = __uint_as_float(a_in[idx]);
  float b = __uint_as_float(b_in[idx]);
  float ya = 0.0f, yr = 0.0f;
  asm volatile("div.approx.f32 %0, %1, %2;" : "=f"(ya) : "f"(a), "f"(b));
  asm volatile("div.rn.f32 %0, %1, %2;" : "=f"(yr) : "f"(a), "f"(b));
  y_approx[idx] = __float_as_uint(ya);
  y_rn[idx] = __float_as_uint(yr);
}

__global__ void rsqrt_approx_kernel(const uint32_t *x_in, uint32_t *y_out, int n) {
  int idx = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
  if (idx >= n) return;
  float x = __uint_as_float(x_in[idx]);
  float y = 0.0f;
  asm volatile("rsqrt.approx.f32 %0, %1;" : "=f"(y) : "f"(x));
  y_out[idx] = __float_as_uint(y);
}

__global__ void tanh_approx_kernel(const uint32_t *x_in, uint32_t *y_out, int n) {
  int idx = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
  if (idx >= n) return;
  float x = __uint_as_float(x_in[idx]);
  float y = 0.0f;
  asm volatile("tanh.approx.f32 %0, %1;" : "=f"(y) : "f"(x));
  y_out[idx] = __float_as_uint(y);
}

__global__ void sincos_approx_kernel(const uint32_t *x_in, uint32_t *s_out,
                                     uint32_t *c_out, int n) {
  int idx = static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
  if (idx >= n) return;
  float x = __uint_as_float(x_in[idx]);
  float s = 0.0f, c = 0.0f;
  asm volatile("sin.approx.f32 %0, %1;" : "=f"(s) : "f"(x));
  asm volatile("cos.approx.f32 %0, %1;" : "=f"(c) : "f"(x));
  s_out[idx] = __float_as_uint(s);
  c_out[idx] = __float_as_uint(c);
}

// ============================================================================
// Main Verification Harness
// ============================================================================

static std::string hex32(uint32_t u) {
  char buf[16];
  snprintf(buf, sizeof(buf), "0x%08x", u);
  return std::string(buf);
}

int main(int argc, char **argv) {
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));
  if (prop.major < 8) {
    fprintf(stderr, "Requires sm_80+ GPU, found sm_%d%d\n", prop.major, prop.minor);
    return 1;
  }

  bool all_pass = true;
  const int threads = 256;

  // --------------------------------------------------------------------------
  // 1. div.approx.f32: 4,194,304 pairs in |a| < 2^127, b in [1, 2^126]
  // --------------------------------------------------------------------------
  const int N_DIV = 4194304;
  std::vector<uint32_t> h_div_a(N_DIV), h_div_b(N_DIV), h_div_ya(N_DIV), h_div_yr(N_DIV);
  {
    // Anchor edge/witness pairs first
    struct Pair { uint32_t a, b; };
    const Pair anchors[] = {
        {0x3f800000u, 0x3f800000u},   // 1.0 / 1.0
        {0x00000000u, 0x3f800000u},   // +0 / 1.0
        {0x80000000u, 0x3f800000u},   // -0 / 1.0
        {0x00000002u, 0x40000000u},   // subnormal 2 / 2.0
        {0xbf800000u, 0x40000000u},   // -1.0 / 2.0
        {0x7effffffu, 0x3f800000u},   // max |a| < 2^127 / 1.0
        {0xfeffffffu, 0x3f800000u},   // -max |a| < 2^127 / 1.0
        {0x7effffffu, 0x7e800000u},   // max |a| / 2^126
        {0x00000001u, 0x7e800000u},   // min subnormal / 2^126
        {2112545569u, 1911357249u},   // Vista 2-step witness
        {0x3f800000u, 0x3f800001u},   // 1.0 / nextafter(1.0)
        {0x40490fdbu, 0x402df854u},   // pi / e
    };
    int k = 0;
    for (const auto &p : anchors) {
      h_div_a[k] = p.a;
      h_div_b[k] = p.b;
      ++k;
    }
    uint32_t rng = 0x1a2b3c4du;
    const uint32_t b_lo = 0x3f800000u;
    const uint32_t b_span = (0x7e800000u - 0x3f800000u) + 1u;
    const uint32_t a_mag_lim = 0x7f000000u;
    for (; k < N_DIV; ++k) {
      uint32_t r1 = xorshift32(rng);
      uint32_t r2 = xorshift32(rng);
      uint32_t sign = (r1 & 0x80000000u);
      uint32_t amag = (r1 & 0x7fffffffu) % a_mag_lim;
      h_div_a[k] = sign | amag;
      h_div_b[k] = b_lo + (r2 % b_span);
    }
  }

  uint32_t *d_a = nullptr, *d_b = nullptr, *d_ya = nullptr, *d_yr = nullptr;
  CHECK_CUDA(cudaMalloc(&d_a, N_DIV * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_b, N_DIV * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_ya, N_DIV * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_yr, N_DIV * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_a, h_div_a.data(), N_DIV * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_b, h_div_b.data(), N_DIV * sizeof(uint32_t), cudaMemcpyHostToDevice));
  div_approx_kernel<<<(N_DIV + threads - 1) / threads, threads>>>(d_a, d_b, d_ya, d_yr, N_DIV);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_div_ya.data(), d_ya, N_DIV * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_div_yr.data(), d_yr, N_DIV * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_a));
  CHECK_CUDA(cudaFree(d_b));
  CHECK_CUDA(cudaFree(d_ya));
  CHECK_CUDA(cudaFree(d_yr));

  uint64_t div_violations = 0;
  int64_t div_max_steps = 0;
  uint32_t div_worst_a = 0, div_worst_b = 0, div_worst_ya = 0, div_worst_yr = 0;
  uint64_t div_step_hist[4] = {0, 0, 0, 0};
  for (int i = 0; i < N_DIV; ++i) {
    uint32_t ya = h_div_ya[i];
    uint32_t yr = h_div_yr[i];
    if (!fp32_is_finite_bits(ya) || !fp32_is_finite_bits(yr)) {
      ++div_violations;
      continue;
    }
    int64_t diff = fp32_word_order(ya) - fp32_word_order(yr);
    if (diff < 0) diff = -diff;
    if (diff <= 2) {
      div_step_hist[diff]++;
    } else {
      div_step_hist[3]++;
      ++div_violations;
    }
    if (diff > div_max_steps) {
      div_max_steps = diff;
      div_worst_a = h_div_a[i];
      div_worst_b = h_div_b[i];
      div_worst_ya = ya;
      div_worst_yr = yr;
    }
  }
  // Negative control: 3 representable FP32 steps perturbation must be rejected
  uint32_t div_neg_y = h_div_yr[0] + 3u;
  int64_t div_neg_diff = fp32_word_order(div_neg_y) - fp32_word_order(h_div_yr[0]);
  if (div_neg_diff < 0) div_neg_diff = -div_neg_diff;
  bool div_neg_detected = (div_neg_diff > 2);
  bool div_pass = (div_violations == 0) && div_neg_detected;
  all_pass = all_pass && div_pass;

  // --------------------------------------------------------------------------
  // 2. rsqrt.approx.f32: 1,048,576 positive normals checking 8990688 / 2^46
  // --------------------------------------------------------------------------
  const int N_RSQ = 1048576;
  std::vector<uint32_t> h_rsq_x(N_RSQ), h_rsq_y(N_RSQ);
  {
    const uint32_t anchors[] = {
        0x3f800000u,  // 1.0
        0x00800000u,  // min positive normal
        0x7f7fffffu,  // max positive normal
        0x01020000u,  // A100 exhaustive max-rel-err witness
        151126016u,   // Vista max-rel-err witness
        0x40800000u,  // 4.0
        0x3e800000u,  // 0.25
    };
    int k = 0;
    for (uint32_t u : anchors) h_rsq_x[k++] = u;
    const uint32_t lo = 0x00800000u;
    const uint32_t span = 0x7f800000u - 0x00800000u;
    // Stratified stride across entire positive normal range
    for (int i = k; i < N_RSQ; ++i) {
      uint64_t pos = (static_cast<uint64_t>(i - k) * static_cast<uint64_t>(span)) /
                     static_cast<uint64_t>(N_RSQ - k);
      h_rsq_x[i] = lo + static_cast<uint32_t>(pos);
    }
  }
  uint32_t *d_x = nullptr, *d_y = nullptr;
  CHECK_CUDA(cudaMalloc(&d_x, N_RSQ * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_y, N_RSQ * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_x, h_rsq_x.data(), N_RSQ * sizeof(uint32_t), cudaMemcpyHostToDevice));
  rsqrt_approx_kernel<<<(N_RSQ + threads - 1) / threads, threads>>>(d_x, d_y, N_RSQ);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_rsq_y.data(), d_y, N_RSQ * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_x));
  CHECK_CUDA(cudaFree(d_y));

  const double rsq_bound = 8990688.0 / static_cast<double>(1ULL << 46);
  uint64_t rsq_violations = 0;
  double rsq_max_rel = 0.0;
  uint32_t rsq_worst_x = 0, rsq_worst_y = 0;
  for (int i = 0; i < N_RSQ; ++i) {
    uint32_t xu = h_rsq_x[i], yu = h_rsq_y[i];
    if (yu < 0x00800000u || yu >= 0x7f800000u) {
      ++rsq_violations;
      continue;
    }
    double xd = static_cast<double>(bits_to_f32(xu));
    double yd = static_cast<double>(bits_to_f32(yu));
    double rel = std::fabs(yd * std::sqrt(xd) - 1.0);
    if (!std::isfinite(rel) || !(rel <= rsq_bound)) {
      ++rsq_violations;
    }
    if (rel > rsq_max_rel) {
      rsq_max_rel = rel;
      rsq_worst_x = xu;
      rsq_worst_y = yu;
    }
  }
  double rsq_neg_rel = std::fabs((static_cast<double>(bits_to_f32(h_rsq_y[0])) + 1e-5) * 1.0 - 1.0);
  bool rsq_neg_detected = (!std::isfinite(rsq_neg_rel) || !(rsq_neg_rel <= rsq_bound));
  bool rsq_pass = (rsq_violations == 0) && rsq_neg_detected;
  all_pass = all_pass && rsq_pass;

  // --------------------------------------------------------------------------
  // 3. tanh.approx.f32: 1,048,576 normals + specials checking 2^-11
  // --------------------------------------------------------------------------
  const int N_TANH = 1048576 + 4096;
  std::vector<uint32_t> h_th_x(N_TANH), h_th_y(N_TANH);
  {
    int k = 0;
    // Specials: +/-0, +/-Inf, NaNs, subnormals
    h_th_x[k++] = 0x00000000u;
    h_th_x[k++] = 0x80000000u;
    h_th_x[k++] = 0x7f800000u;
    h_th_x[k++] = 0xff800000u;
    h_th_x[k++] = 0x7fc00000u;
    h_th_x[k++] = 0x7f800001u;
    h_th_x[k++] = 0xffc00001u;
    h_th_x[k++] = 0x3f17040fu;  // A100 worst rel witness
    h_th_x[k++] = 0x40ffffffu;  // just below saturation at 8.0
    h_th_x[k++] = 0x41000000u;  // 8.0
    for (uint32_t s = 1; s <= 1024; ++s) {
      h_th_x[k++] = s;
      h_th_x[k++] = 0x80000000u | s;
    }
    uint32_t rng = 0x55aa33ccu;
    const uint32_t norm_span = 0x7f800000u - 0x00800000u;
    for (; k < N_TANH; ++k) {
      uint32_t r = xorshift32(rng);
      uint32_t sign = r & 0x80000000u;
      // Half concentrated in [-16, 16], half across all normals
      if ((k & 1) == 0) {
        uint32_t lo = 0x33800000u;  // 2^-24
        uint32_t hi = 0x41800000u;  // 16.0
        h_th_x[k] = sign | (lo + (r % (hi - lo)));
      } else {
        h_th_x[k] = sign | (0x00800000u + (r % norm_span));
      }
    }
  }
  CHECK_CUDA(cudaMalloc(&d_x, N_TANH * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_y, N_TANH * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_x, h_th_x.data(), N_TANH * sizeof(uint32_t), cudaMemcpyHostToDevice));
  tanh_approx_kernel<<<(N_TANH + threads - 1) / threads, threads>>>(d_x, d_y, N_TANH);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_th_y.data(), d_y, N_TANH * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_x));
  CHECK_CUDA(cudaFree(d_y));

  const double tanh_bound = 1.0 / 2048.0;
  uint64_t tanh_violations = 0;
  uint64_t tanh_special_checked = 0, tanh_normal_checked = 0;
  double tanh_max_rel = 0.0;
  uint32_t tanh_worst_x = 0, tanh_worst_y = 0;
  for (int i = 0; i < N_TANH; ++i) {
    uint32_t xu = h_th_x[i], yu = h_th_y[i];
    if (fp32_is_nan_bits(xu)) {
      ++tanh_special_checked;
      if (!fp32_is_nan_bits(yu)) ++tanh_violations;
    } else if (fp32_is_inf_bits(xu)) {
      ++tanh_special_checked;
      uint32_t expected = (xu & 0x80000000u) ? 0xbf800000u : 0x3f800000u;
      if (yu != expected) ++tanh_violations;
    } else if (fp32_is_zero_bits(xu) || fp32_is_subnormal_bits(xu)) {
      ++tanh_special_checked;
      if (yu != xu) ++tanh_violations;
    } else {
      ++tanh_normal_checked;
      if (!fp32_is_finite_bits(yu)) {
        ++tanh_violations;
        continue;
      }
      double xd = static_cast<double>(bits_to_f32(xu));
      double yd = static_cast<double>(bits_to_f32(yu));
      double ref = std::tanh(xd);
      double abs_err = std::fabs(yd - ref);
      double limit = std::fabs(ref) * tanh_bound;
      if (!std::isfinite(abs_err) || !(abs_err <= limit)) {
        ++tanh_violations;
      }
      double rel = (std::fabs(ref) > 0.0) ? (abs_err / std::fabs(ref)) : 0.0;
      if (rel > tanh_max_rel) {
        tanh_max_rel = rel;
        tanh_worst_x = xu;
        tanh_worst_y = yu;
      }
    }
  }
  double tanh_neg_ref = std::tanh(1.0);
  double tanh_neg_err = std::fabs((tanh_neg_ref + 0.01) - tanh_neg_ref);
  bool tanh_neg_detected = (!std::isfinite(tanh_neg_err) || !(tanh_neg_err <= std::fabs(tanh_neg_ref) * tanh_bound));
  bool tanh_pass = (tanh_violations == 0) && tanh_neg_detected;
  all_pass = all_pass && tanh_pass;

  // --------------------------------------------------------------------------
  // 4 & 5. sin.approx.f32 & cos.approx.f32: 2,097,152 words each
  // --------------------------------------------------------------------------
  const int N_TRIG = 2097152;
  std::vector<uint32_t> h_tr_x(N_TRIG), h_sin_y(N_TRIG), h_cos_y(N_TRIG);
  {
    int k = 0;
    const uint32_t anchors[] = {
        0x00000000u, 0x80000000u,  // +/-0
        0x7f800000u, 0xff800000u,  // +/-Inf
        0x7fc00000u, 0x7f800001u, 0xffc00001u,  // NaNs
        0x00000001u, 0x80000001u, 0x007fffffu, 0x807fffffu,  // subnormals
        0x3f800000u, 0xbf800000u,  // +/-1.0
        0x3fc90fdbu, 0xbfc90fdbu,  // +/-pi/2
        0x40490fdbu, 0xc0490fdbu,  // +/-pi
        0x40c90fdau, 0xc0c90fdau,  // +/-max FP32 <= 2*pi
        0x40c90fdbu, 0xc0c90fdbu,  // +/-min FP32 > 2*pi
        0x47800000u, 0xc7800000u,  // +/-2^16
        0x40527e14u, 0x477ffa74u,  // A100 worst sin words
        0x7f7fffffu, 0xff7fffffu,  // +/-FLT_MAX
    };
    for (uint32_t u : anchors) h_tr_x[k++] = u;
    for (uint32_t s = 1; s <= 2048; ++s) {
      h_tr_x[k++] = s;
      h_tr_x[k++] = 0x80000000u | s;
    }
    uint32_t rng = 0x9e3779b9u;
    for (; k < N_TRIG; ++k) {
      uint32_t r = xorshift32(rng);
      uint32_t sign = r & 0x80000000u;
      int bucket = k % 4;
      if (bucket == 0 || bucket == 1) {
        // [-2*pi, 2*pi] (normal words in [0x00800000, 0x40c90fda])
        uint32_t lo = 0x00800000u;
        uint32_t hi = 0x40c90fdau;
        h_tr_x[k] = sign | (lo + (r % (hi - lo + 1u)));
      } else if (bucket == 2) {
        // (2*pi, 2^16]
        uint32_t lo = 0x40c90fdbu;
        uint32_t hi = 0x47800000u;
        h_tr_x[k] = sign | (lo + (r % (hi - lo + 1u)));
      } else {
        // > 2^16 finite normals
        uint32_t lo = 0x47800001u;
        uint32_t hi = 0x7f7fffffu;
        h_tr_x[k] = sign | (lo + (r % (hi - lo + 1u)));
      }
    }
  }
  uint32_t *d_s = nullptr, *d_c = nullptr;
  CHECK_CUDA(cudaMalloc(&d_x, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_s, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_c, N_TRIG * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_x, h_tr_x.data(), N_TRIG * sizeof(uint32_t), cudaMemcpyHostToDevice));
  sincos_approx_kernel<<<(N_TRIG + threads - 1) / threads, threads>>>(d_x, d_s, d_c, N_TRIG);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_sin_y.data(), d_s, N_TRIG * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_cos_y.data(), d_c, N_TRIG * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaFree(d_x));
  CHECK_CUDA(cudaFree(d_s));
  CHECK_CUDA(cudaFree(d_c));

  const double two_pi_tol = 1.0 / 1048576.0;  // 2^-20
  const double wide_tol = 1.0 / 64.0;         // 2^-6
  uint64_t sin_violations = 0, cos_violations = 0;
  uint64_t trig_two_pi_count = 0, trig_wide_count = 0, trig_special_count = 0;
  double sin_max_2pi = 0.0, sin_max_wide = 0.0;
  double cos_max_2pi = 0.0, cos_max_wide = 0.0;
  for (int i = 0; i < N_TRIG; ++i) {
    uint32_t xu = h_tr_x[i], su = h_sin_y[i], cu = h_cos_y[i];
    if (fp32_is_nan_bits(xu) || fp32_is_inf_bits(xu)) {
      ++trig_special_count;
      if (!fp32_is_nan_bits(su)) ++sin_violations;
      if (!fp32_is_nan_bits(cu)) ++cos_violations;
    } else if (fp32_is_zero_bits(xu)) {
      ++trig_special_count;
      if (su != xu) ++sin_violations;
      if (cu != 0x3f800000u) ++cos_violations;
    } else if (fp32_is_subnormal_bits(xu)) {
      ++trig_special_count;
      uint32_t expected_sz = (xu & 0x80000000u) ? 0x80000000u : 0x00000000u;
      if (su != expected_sz) ++sin_violations;
      if (cu != 0x3f800000u) ++cos_violations;
    } else {
      double xd = static_cast<double>(bits_to_f32(xu));
      double sd = static_cast<double>(bits_to_f32(su));
      double cd = static_cast<double>(bits_to_f32(cu));
      if (!fp32_is_finite_bits(su) || !std::isfinite(sd) || !(std::fabs(sd) <= 1.0)) {
        ++sin_violations;
      }
      if (!fp32_is_finite_bits(cu) || !std::isfinite(cd) || !(std::fabs(cd) <= 1.0)) {
        ++cos_violations;
      }
      uint32_t mag = xu & 0x7fffffffu;
      if (mag <= 0x40c90fdau) {
        ++trig_two_pi_count;
        double se = std::fabs(sd - std::sin(xd));
        double ce = std::fabs(cd - std::cos(xd));
        if (!std::isfinite(se) || !(se <= two_pi_tol)) ++sin_violations;
        if (!std::isfinite(ce) || !(ce <= two_pi_tol)) ++cos_violations;
        if (se > sin_max_2pi) sin_max_2pi = se;
        if (ce > cos_max_2pi) cos_max_2pi = ce;
      }
      if (mag <= 0x47800000u) {
        ++trig_wide_count;
        double se = std::fabs(sd - std::sin(xd));
        double ce = std::fabs(cd - std::cos(xd));
        if (!std::isfinite(se) || !(se <= wide_tol)) ++sin_violations;
        if (!std::isfinite(ce) || !(ce <= wide_tol)) ++cos_violations;
        if (se > sin_max_wide) sin_max_wide = se;
        if (ce > cos_max_wide) cos_max_wide = ce;
      }
    }
  }
  double sin_neg_err = std::fabs((std::sin(1.0) + 1.0 / 262144.0) - std::sin(1.0));
  double cos_neg_err = std::fabs((std::cos(1.0) + 1.0 / 262144.0) - std::cos(1.0));
  bool sin_neg_detected = (!std::isfinite(sin_neg_err) || !(sin_neg_err <= two_pi_tol));
  bool cos_neg_detected = (!std::isfinite(cos_neg_err) || !(cos_neg_err <= two_pi_tol));
  bool sin_pass = (sin_violations == 0) && sin_neg_detected;
  bool cos_pass = (cos_violations == 0) && cos_neg_detected;
  all_pass = all_pass && sin_pass && cos_pass;

  // --------------------------------------------------------------------------
  // Emit scrubbed JSON (no UUIDs, no hostnames, no local paths)
  // --------------------------------------------------------------------------
  std::ostringstream js;
  js << std::scientific << std::setprecision(12);
  js << "{\n";
  js << "  \"schema\": \"kcert.wave1a_a100_scalar_approx_parity/v1\",\n";
  js << "  \"device\": {\n";
  js << "    \"name\": \"" << prop.name << "\",\n";
  js << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  js << "    \"arch\": \"sm_" << prop.major << prop.minor << "\"\n";
  js << "  },\n";
  js << "  \"all_passed\": " << (all_pass ? "true" : "false") << ",\n";
  js << "  \"div_approx_f32\": {\n";
  js << "    \"instruction\": \"div.approx.f32\",\n";
  js << "    \"pairs_tested\": " << N_DIV << ",\n";
  js << "    \"max_step_bound\": 2,\n";
  js << "    \"max_observed_steps\": " << div_max_steps << ",\n";
  js << "    \"step_histogram\": {\"0\": " << div_step_hist[0] << ", \"1\": " << div_step_hist[1]
     << ", \"2\": " << div_step_hist[2] << ", \"gt2\": " << div_step_hist[3] << "},\n";
  js << "    \"worst_pair\": {\"a\": \"" << hex32(div_worst_a) << "\", \"b\": \""
     << hex32(div_worst_b) << "\", \"approx\": \"" << hex32(div_worst_ya) << "\", \"rn\": \""
     << hex32(div_worst_yr) << "\"},\n";
  js << "    \"violations\": " << div_violations << ",\n";
  js << "    \"negative_control_3step_detected\": " << (div_neg_detected ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (div_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"rsqrt_approx_f32\": {\n";
  js << "    \"instruction\": \"rsqrt.approx.f32\",\n";
  js << "    \"positive_normals_tested\": " << N_RSQ << ",\n";
  js << "    \"bound\": " << rsq_bound << ",\n";
  js << "    \"max_rel_err\": " << rsq_max_rel << ",\n";
  js << "    \"worst_input\": \"" << hex32(rsq_worst_x) << "\",\n";
  js << "    \"worst_output\": \"" << hex32(rsq_worst_y) << "\",\n";
  js << "    \"violations\": " << rsq_violations << ",\n";
  js << "    \"negative_control_detected\": " << (rsq_neg_detected ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (rsq_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"tanh_approx_f32\": {\n";
  js << "    \"instruction\": \"tanh.approx.f32\",\n";
  js << "    \"normals_tested\": " << tanh_normal_checked << ",\n";
  js << "    \"specials_tested\": " << tanh_special_checked << ",\n";
  js << "    \"bound\": " << tanh_bound << ",\n";
  js << "    \"max_rel_err\": " << tanh_max_rel << ",\n";
  js << "    \"worst_input\": \"" << hex32(tanh_worst_x) << "\",\n";
  js << "    \"worst_output\": \"" << hex32(tanh_worst_y) << "\",\n";
  js << "    \"violations\": " << tanh_violations << ",\n";
  js << "    \"negative_control_detected\": " << (tanh_neg_detected ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (tanh_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"sin_approx_f32\": {\n";
  js << "    \"instruction\": \"sin.approx.f32\",\n";
  js << "    \"words_tested\": " << N_TRIG << ",\n";
  js << "    \"two_pi_tested\": " << trig_two_pi_count << ",\n";
  js << "    \"wide_tested\": " << trig_wide_count << ",\n";
  js << "    \"specials_tested\": " << trig_special_count << ",\n";
  js << "    \"two_pi_bound\": " << two_pi_tol << ",\n";
  js << "    \"wide_bound\": " << wide_tol << ",\n";
  js << "    \"max_abs_err_two_pi\": " << sin_max_2pi << ",\n";
  js << "    \"max_abs_err_wide\": " << sin_max_wide << ",\n";
  js << "    \"violations\": " << sin_violations << ",\n";
  js << "    \"negative_control_detected\": " << (sin_neg_detected ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (sin_pass ? "true" : "false") << "\n";
  js << "  },\n";
  js << "  \"cos_approx_f32\": {\n";
  js << "    \"instruction\": \"cos.approx.f32\",\n";
  js << "    \"words_tested\": " << N_TRIG << ",\n";
  js << "    \"two_pi_tested\": " << trig_two_pi_count << ",\n";
  js << "    \"wide_tested\": " << trig_wide_count << ",\n";
  js << "    \"specials_tested\": " << trig_special_count << ",\n";
  js << "    \"two_pi_bound\": " << two_pi_tol << ",\n";
  js << "    \"wide_bound\": " << wide_tol << ",\n";
  js << "    \"max_abs_err_two_pi\": " << cos_max_2pi << ",\n";
  js << "    \"max_abs_err_wide\": " << cos_max_wide << ",\n";
  js << "    \"violations\": " << cos_violations << ",\n";
  js << "    \"negative_control_detected\": " << (cos_neg_detected ? "true" : "false") << ",\n";
  js << "    \"passed\": " << (cos_pass ? "true" : "false") << "\n";
  js << "  }\n";
  js << "}\n";

  std::string out_json = js.str();
  if (argc > 1) {
    std::ofstream f(argv[1]);
    if (!f) {
      fprintf(stderr, "Failed to open output file: %s\n", argv[1]);
      return 1;
    }
    f << out_json;
  } else {
    printf("%s", out_json.c_str());
  }
  return all_pass ? 0 : 1;
}
