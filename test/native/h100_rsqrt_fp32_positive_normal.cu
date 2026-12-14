// Exhaustive device check of non-FTZ rsqrt.approx.f32 on positive normal words.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cuda_runtime.h>

constexpr uint32_t start = 0x00800000u, stop = 0x7f800000u;
constexpr int blocks = 528, threads = 256;
constexpr double allowance = 8990688.0 / (1ull << 46);

struct Result {
  double max_error;
  uint64_t violations;
  uint32_t input;
  uint32_t output;
};

__device__ __forceinline__ float reciprocal_sqrt(float x) {
  float y;
  asm volatile("rsqrt.approx.f32 %0, %1;" : "=f"(y) : "f"(x));
  return y;
}

__global__ void survey(Result* records) {
  Result result{};
  for (uint32_t word = start + blockIdx.x * blockDim.x + threadIdx.x;
       word < stop; word += gridDim.x * blockDim.x) {
    float x = __uint_as_float(word);
    float y = reciprocal_sqrt(x);
    // Double evaluation error is below 8 * 2^-52 for these positive terms.
    double error = fabs(double(y) * sqrt(double(x)) - 1.0);
    if (error > result.max_error) {
      result.max_error = error;
      result.input = word;
      result.output = __float_as_uint(y);
    }
    if (!(isfinite(y) && y > 0.0f && error <= allowance + 8.0 * 0x1p-52)) {
      ++result.violations;
    }
  }
  records[blockIdx.x * blockDim.x + threadIdx.x] = result;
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
  uint64_t faults = 0;
  for (const Result& r : host) faults += r.violations;
  auto worst = std::max_element(host.begin(), host.end(), [](Result a, Result b) {
    return a.max_error < b.max_error;
  });
  std::printf("{\"operation\":\"rsqrt.approx.f32\",\"words_checked\":%u,"
              "\"input_word\":%u,\"output_word\":%u,\"observed_max_relative_error\":%.17g,"
              "\"allowance\":%.17g,\"violations\":%llu}\n",
              stop - start, worst->input, worst->output, worst->max_error, allowance,
              static_cast<unsigned long long>(faults));
  return faults != 0;
}
