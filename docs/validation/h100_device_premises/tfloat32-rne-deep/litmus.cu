#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

#include <cooperative_groups.h>
#include <cuda.h>
#include <cuda_runtime.h>

namespace {
constexpr int kTerms = 32;
constexpr int kChunks = 1024;
constexpr int kPitch = kTerms * kChunks;
constexpr int kRows = 192;
constexpr int kBoxRows = 128;
constexpr int kBoxWords = kBoxRows * kTerms;
constexpr int kThreads = 128;

void check(cudaError_t result, const char *operation) {
  if (result != cudaSuccess) {
    std::cerr << operation << " failed with " << cudaGetErrorString(result) << '\n';
    std::exit(1);
  }
}

void check(CUresult result, const char *operation) {
  if (result != CUDA_SUCCESS) {
    const char *message = nullptr;
    cuGetErrorString(result, &message);
    std::cerr << operation << " failed with " << (message ? message : "unknown CUDA status") << '\n';
    std::exit(1);
  }
}

template <bool Multicast>
__global__ void __cluster_dims__(2, 1, 1)
read_box(std::uint32_t *output, const __grid_constant__ CUtensorMap source, int row, int chunk) {
  __shared__ __align__(1024) std::uint32_t tile[kBoxWords];
  __shared__ __align__(8) std::uint64_t barrier;
  const auto cluster = cooperative_groups::this_cluster();
  const auto tile_address = static_cast<unsigned>(__cvta_generic_to_shared(tile));
  const auto barrier_address = static_cast<unsigned>(__cvta_generic_to_shared(&barrier));
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barrier_address) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;"
                 :: "r"(barrier_address), "n"(sizeof(tile)) : "memory");
  }
  cluster.sync();
  if (threadIdx.x == 0) {
    const int column = 0;
    if constexpr (Multicast) {
      if (cluster.block_rank() == 0) {
        const std::uint16_t recipients = 3;
        asm volatile(
            "cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.multicast::cluster"
            " [%0], [%1, {%2, %3, %4}], [%5], %6;"
            :: "r"(tile_address), "l"(&source), "r"(column), "r"(chunk), "r"(row),
               "r"(barrier_address), "h"(recipients) : "memory");
      }
    } else {
      asm volatile(
          "cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes"
          " [%0], [%1, {%2, %3, %4}], [%5];"
          :: "r"(tile_address), "l"(&source), "r"(column), "r"(chunk), "r"(row),
             "r"(barrier_address) : "memory");
    }
  }
  asm volatile(
      "{ .reg .pred complete; wait_box:"
      "  mbarrier.try_wait.parity.shared::cta.b64 complete, [%0], 0;"
      "  @!complete bra wait_box; }"
      :: "r"(barrier_address) : "memory");
  for (int index = threadIdx.x; index < kBoxWords; index += blockDim.x) {
    const int byte = 4 * index;
    const int swizzled = byte ^ (((byte / 128) & 7) * 16);
    output[blockIdx.x * kBoxWords + index] = tile[swizzled / 4];
  }
  cluster.sync();
}

std::uint32_t fixture_word(int row, int term) {
  const std::uint32_t tag = static_cast<std::uint32_t>(row * 107 + term * 37);
  const std::uint32_t sign = (tag & 1) << 31;
  if (tag % 17 == 0) {
    return sign;
  }
  const std::uint32_t exponent = (1 + tag % 179) << 23;
  const std::uint32_t fraction_high = ((tag / 11) % 1024) << 13;
  const std::uint32_t fraction_low = 4095 + tag % 3;
  return sign | exponent | fraction_high | fraction_low;
}

std::uint32_t rne(std::uint32_t word) {
  return (word + 4095 + ((word >> 13) & 1)) & ~std::uint32_t(8191);
}

void compare(const CUtensorMap &map, bool multicast, int row, int chunk,
             std::uint32_t *device_output, std::vector<std::uint32_t> &output) {
  check(cudaMemset(device_output, 0xcd, output.size() * sizeof(output[0])), "poison output");
  if (multicast) {
    read_box<true><<<2, kThreads>>>(device_output, map, row, chunk);
  } else {
    read_box<false><<<2, kThreads>>>(device_output, map, row, chunk);
  }
  check(cudaGetLastError(), "launch");
  check(cudaMemcpy(output.data(), device_output, output.size() * sizeof(output[0]),
                   cudaMemcpyDeviceToHost), "read result");
  for (int cta = 0; cta < 2; ++cta) {
    for (int index = 0; index < kBoxWords; ++index) {
      const int global_row = row + index / kTerms;
      const int term = chunk * kTerms + index % kTerms;
      const auto expected = (global_row < kRows && term < kPitch)
                                ? rne(fixture_word(global_row, term))
                                : 0u;
      if (output[cta * kBoxWords + index] != expected) {
        std::cerr << "decoded word mismatch at row " << row << " chunk " << chunk
                  << " CTA " << cta << " index " << index << '\n';
        std::exit(1);
      }
    }
  }
  for (std::size_t index = 2 * kBoxWords; index < output.size(); ++index) {
    if (output[index] != 0xcdcdcdcdu) {
      std::cerr << "output guard was modified\n";
      std::exit(1);
    }
  }
  std::cout << "{\"row\":" << row << ",\"chunk\":" << chunk
            << ",\"multicast\":" << (multicast ? "true" : "false")
            << ",\"exact_words\":" << 2 * kBoxWords << ",\"guard_intact\":true}\n";
}
} // namespace

int main() {
  check(cuInit(0), "CUDA driver initialization");
  std::vector<std::uint32_t> data(kRows * kPitch);
  for (int row = 0; row < kRows; ++row) {
    for (int term = 0; term < kPitch; ++term) {
      data[row * kPitch + term] = fixture_word(row, term);
    }
  }
  std::vector<std::uint32_t> output(2 * kBoxWords + 64);
  std::uint32_t *source = nullptr;
  std::uint32_t *destination = nullptr;
  check(cudaMalloc(&source, data.size() * sizeof(data[0])), "allocate source");
  check(cudaMalloc(&destination, output.size() * sizeof(output[0])), "allocate output");
  check(cudaMemcpy(source, data.data(), data.size() * sizeof(data[0]),
                   cudaMemcpyHostToDevice), "copy raw source");

  alignas(64) CUtensorMap map;
  const cuuint64_t dimensions[] = {kTerms, kChunks, kRows};
  const cuuint64_t strides[] = {kTerms * sizeof(std::uint32_t), kPitch * sizeof(std::uint32_t)};
  const cuuint32_t box[] = {kTerms, 1, kBoxRows};
  const cuuint32_t element_strides[] = {1, 1, 1};
  check(cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_TFLOAT32, 3, source, dimensions, strides,
                              box, element_strides, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_128B,
                              CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE),
        "encode the packed deep TFloat32 map");

  constexpr std::array<std::array<int, 2>, 9> cases{{
      {{0, 0}}, {{0, 511}}, {{0, 512}}, {{0, 1023}}, {{64, 1023}},
      {{128, 512}}, {{191, 1023}}, {{192, 1023}}, {{0, 1024}},
  }};
  for (bool multicast : {false, true}) {
    for (auto [row, chunk] : cases) {
      compare(map, multicast, row, chunk, destination, output);
    }
  }
  check(cudaFree(destination), "free output");
  check(cudaFree(source), "free source");
}
