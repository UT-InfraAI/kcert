// Sampled device check of non-FTZ div.approx.f32 over the #37 Swish domain.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cuda_runtime.h>

constexpr int blocks = 528, threads = 256;
constexpr uint32_t random_cases = 1u << 24;
constexpr uint32_t edge_cases = 2 * 254 * 127 * 5 * 5;
constexpr uint32_t total = random_cases + edge_cases;

struct Result {
  double max_ulps;
  uint64_t exact_real_violations, rounded_violations;
  uint32_t max_rounded_steps;
  uint32_t numerator, denominator, quotient;
};

__device__ __forceinline__ uint32_t mix(uint32_t value) {
  value ^= value >> 16;
  value *= 0x7feb352du;
  value ^= value >> 15;
  value *= 0x846ca68bu;
  return value ^ (value >> 16);
}

__device__ __forceinline__ float divide(float a, float b) {
  float y;
  asm volatile("div.approx.f32 %0, %1, %2;" : "=f"(y) : "f"(a), "f"(b));
  return y;
}

__device__ __forceinline__ int64_t word_order(float value) {
  uint32_t word = __float_as_uint(value);
  int64_t magnitude = word & 0x7fffffffu;
  return word >> 31 ? -magnitude : magnitude;
}

__global__ void survey(Result* records) {
  Result record{};
  const uint32_t fractions[] = {0, 1, 0x400000u, 0x7ffffeu, 0x7fffffu};
  for (uint32_t task = blockIdx.x * blockDim.x + threadIdx.x;
       task < total; task += gridDim.x * blockDim.x) {
    uint32_t a, b;
    if (task < random_cases) {
      a = mix(task + 1);
      a = (a & 0x80000000u) | ((a & 0x7fffffffu) % 0x7f000000u);
      b = 0x3f800000u + mix(task + 0x9e3779b9u) % (0x7e800000u - 0x3f800000u + 1u);
    } else {
      uint32_t variant = task - random_cases;
      uint32_t af = fractions[variant % 5]; variant /= 5;
      uint32_t bf = fractions[variant % 5]; variant /= 5;
      uint32_t ae = variant % 254; variant /= 254;
      uint32_t be = 127 + variant % 127; variant /= 127;
      a = (variant << 31) | (ae << 23) | af;
      b = (be << 23) | (be == 253 ? 0 : bf);
    }
    double exact = double(__uint_as_float(a)) / double(__uint_as_float(b));
    float quotient = divide(__uint_as_float(a), __uint_as_float(b));
    int binary_exponent = 0;
    frexp(fabs(exact), &binary_exponent);
    double ulp = ldexp(1.0, max(-149, binary_exponent - 24));
    if (exact == 0) ulp = 0x1p-149;
    double error = fabs(double(quotient) - exact) / ulp;
    // FP64 roundoff divided by one FP32 ulp is below 2^-27. Retain
    // the largest-error word triple for a cross-multiplied integer check.
    if (!(isfinite(quotient) && error <= 2.0 + 0x1p-27)) ++record.exact_real_violations;
    const float rounded = __fdiv_rn(__uint_as_float(a), __uint_as_float(b));
    int64_t steps = word_order(quotient) - word_order(rounded);
    if (steps < 0) steps = -steps;
    if (!isfinite(quotient) || steps > 2) ++record.rounded_violations;
    record.max_rounded_steps = max(record.max_rounded_steps, uint32_t(steps));
    if (error > record.max_ulps) {
      record.max_ulps = error;
      record.numerator = a;
      record.denominator = b;
      record.quotient = __float_as_uint(quotient);
    }
  }
  records[blockIdx.x * blockDim.x + threadIdx.x] = record;
}

void check(cudaError_t error) {
  if (error != cudaSuccess) {
    std::fprintf(stderr, "%s\n", cudaGetErrorString(error));
    std::exit(1);
  }
}

int main() {
  std::vector<Result> host(blocks * threads);
  Result* gpu;
  check(cudaMalloc(&gpu, host.size() * sizeof(Result)));
  survey<<<blocks, threads>>>(gpu);
  check(cudaGetLastError());
  check(cudaMemcpy(host.data(), gpu, host.size() * sizeof(Result), cudaMemcpyDeviceToHost));
  check(cudaFree(gpu));
  uint64_t exact_real_faults = 0, rounded_faults = 0;
  uint32_t max_rounded_steps = 0;
  for (const Result& r : host) {
    exact_real_faults += r.exact_real_violations;
    rounded_faults += r.rounded_violations;
    max_rounded_steps = std::max(max_rounded_steps, r.max_rounded_steps);
  }
  auto worst = std::max_element(host.begin(), host.end(), [](Result a, Result b) {
    return a.max_ulps < b.max_ulps;
  });
  std::printf("{\"operation\":\"div.approx.f32\",\"random_cases\":%u,\"edge_cases\":%u,"
              "\"numerator\":%u,\"denominator\":%u,\"quotient\":%u,\"observed_max_ulp_error\":%.17g,"
              "\"ulp_allowance\":2,\"exact_real_violations\":%llu,"
              "\"max_rounded_steps\":%u,\"rounded_violations\":%llu}\n",
              random_cases, edge_cases, worst->numerator, worst->denominator, worst->quotient,
              worst->max_ulps, static_cast<unsigned long long>(exact_real_faults), max_rounded_steps,
              static_cast<unsigned long long>(rounded_faults));
  return rounded_faults != 0;
}
