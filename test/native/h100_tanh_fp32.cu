// Survey Hopper tanh.approx.f32 as specified in PTX ISA section 9.7.3.22.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cuda_runtime.h>

constexpr int blocks = 528, threads = 256;
constexpr uint32_t subnormal_cases = 2u << 23;  // Includes both signed zeros.
constexpr uint32_t normal_cases = 2 * 254 * (1u << 13);
constexpr uint32_t nan_cases = 2 * 6;
constexpr uint32_t total = subnormal_cases + normal_cases + nan_cases + 2;
constexpr double allowance = 0x1p-11;

struct Result {
  double maximum;
  uint32_t input, output;
  uint32_t violations, saturation_cases, saturation_failures;
};

__device__ uint32_t input_word(uint32_t task) {
  if (task < subnormal_cases) {
    return (task >> 23) << 31 | (task & 0x7fffffu);
  }
  task -= subnormal_cases;
  if (task < normal_cases) {
    uint32_t fraction = task % (1u << 13);
    uint32_t exponent = 1 + (task >> 13) % 254;
    uint32_t sign = (task >> 13) / 254;
    // Cover every exponent and both signs, including each binade's endpoints.
    fraction = fraction == 8191 ? 0x7fffffu : fraction << 10;
    return sign << 31 | exponent << 23 | fraction;
  }
  task -= normal_cases;
  if (task < 2) return (task << 31) | 0x7f800000u;
  task -= 2;
  const uint32_t payloads[] = {1, 2, 0x3fffffu, 0x400000u, 0x400001u, 0x7fffffu};
  return (task / 6) << 31 | 0x7f800000u | payloads[task % 6];
}

__global__ void survey(Result* records) {
  Result record{};
  for (uint32_t task = blockIdx.x * blockDim.x + threadIdx.x;
       task < total; task += gridDim.x * blockDim.x) {
    uint32_t word = input_word(task);
    float x = __uint_as_float(word);
    float y;
    asm volatile("tanh.approx.f32 %0, %1;" : "=f"(y) : "f"(x));
    uint32_t result = __float_as_uint(y);
    uint32_t magnitude = word & 0x7fffffffu;
    uint32_t signed_one = (word & 0x80000000u) | 0x3f800000u;
    if (magnitude < 0x00800000u) {
      record.violations += result != word;
    } else if (magnitude == 0x7f800000u) {
      record.violations += result != signed_one;
    } else if (magnitude > 0x7f800000u) {
      record.violations += (result & 0x7fffffffu) <= 0x7f800000u;
    } else {
      double reference = tanh(double(x));
      double relative_error = fabs((double(y) - reference) / reference);
      // Leave FP64 reference arithmetic slack at the declared bound.
      record.violations += !(isfinite(y) && relative_error <= allowance + 0x1p-48);
      if (relative_error > record.maximum) {
        record.maximum = relative_error;
        record.input = word;
        record.output = result;
      }
      if (magnitude >= 0x41800000u) {  // Empirical saturation at |x| >= 16.
        ++record.saturation_cases;
        record.saturation_failures += result != signed_one;
      }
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
  cudaDeviceProp properties{};
  check(cudaGetDeviceProperties(&properties, 0));
  std::vector<Result> host(blocks * threads);
  Result* gpu;
  check(cudaMalloc(&gpu, host.size() * sizeof(Result)));
  survey<<<blocks, threads>>>(gpu);
  check(cudaGetLastError());
  check(cudaMemcpy(host.data(), gpu, host.size() * sizeof(Result), cudaMemcpyDeviceToHost));
  check(cudaFree(gpu));

  uint64_t violations = 0, saturation_cases = 0, saturation_failures = 0;
  for (const Result& result : host) {
    violations += result.violations;
    saturation_cases += result.saturation_cases;
    saturation_failures += result.saturation_failures;
  }
  auto worst = std::max_element(host.begin(), host.end(), [](const Result& a, const Result& b) {
    return a.maximum < b.maximum;
  });
  std::printf("{\"operation\":\"tanh.approx.f32\",\"device\":\"%s\","
              "\"signed_zero_and_subnormal_cases\":%u,\"normal_cases\":%u,"
              "\"infinity_cases\":2,\"nan_cases\":%u,"
              "\"finite_saturation_cases\":%llu,\"finite_saturation_failures\":%llu,"
              "\"input_word\":\"0x%08x\",\"output_word\":\"0x%08x\","
              "\"observed_max_relative_error\":%.17g,\"allowance\":%.17g,\"violations\":%llu}\n",
              properties.name, subnormal_cases, normal_cases, nan_cases,
              static_cast<unsigned long long>(saturation_cases),
              static_cast<unsigned long long>(saturation_failures),
              worst->input, worst->output, worst->maximum, allowance,
              static_cast<unsigned long long>(violations));
  return violations != 0 || saturation_failures != 0;
}
