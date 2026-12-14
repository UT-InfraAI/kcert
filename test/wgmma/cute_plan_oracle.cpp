// Host-only CuTe oracle for the stages of the TF32 wgmma GEMM kernel (#581, #583, emit/WgmmaTf32GemmPrinter.v).
// The kernel stages a K chunk of 32 TF32 words of A (64 rows) and of B (128 rows) in CuTe's K-major
// Layout_K_SW128_Atom<tfloat32_t> (128-byte swizzle, #583), tiled M first (tile_to_shape with the default order), A at byte 0 and
// B at byte 8192 of the buffer. For each operand and each of the four 8-column K slices of the chunk this
// prints, as one JSON object per line, the GmmaDescriptor of make_gmma_desc<Major::K> and the byte address
// of every element (r, k), r < R, k < 8, at buffer base 0. Pointers are fake shared-memory addresses: they
// are formed, never dereferenced. Build it as test/wgmma/build_oracle.sh builds cute_gmma_oracle.cpp.
#include <cstdint>
#include <cstddef>
#include <cstdio>
inline std::size_t __cvta_generic_to_shared(void const* p) { return reinterpret_cast<std::uintptr_t>(p); }
#define CUTE_CVTA_GENERIC_TO_SHARED_ACTIVATED 1
#include <cute/tensor.hpp>
#include <cute/atom/mma_traits_sm90_gmma.hpp>

using namespace cute;
using T = cute::tfloat32_t;

template <int R>
void print_stage(char const* operand, std::uintptr_t base) {
  auto layout = tile_to_shape(SM90::GMMA::Layout_K_SW128_Atom<T>{}, make_shape(Int<R>{}, Int<32>{}));
  Tensor tile = make_tensor(make_smem_ptr(reinterpret_cast<T*>(base)), layout);
  Tensor slices = flat_divide(tile, make_shape(Int<R>{}, _8{}));  // (R, 8, 1, 4)
  for (int j = 0; j < size<3>(slices); ++j) {
    Tensor slice = slices(_, _, 0, j);
    GmmaDescriptor desc = SM90::GMMA::make_gmma_desc<SM90::GMMA::Major::K>(slice);
    std::printf("{\"operand\":\"%s\",\"rows\":%d,\"slice\":%d,\"descriptor\":%llu,\"addresses\":[", operand, R, j,
                (unsigned long long)desc.desc_);
    for (int r = 0; r < R; ++r)
      for (int k = 0; k < 8; ++k)
        std::printf("%s%lu", (r || k) ? "," : "", (unsigned long)reinterpret_cast<std::uintptr_t>(&slice(r, k)));
    std::printf("]}\n");
  }
}

int main() {
  print_stage<64>("A", 0);
  print_stage<128>("B", 8192);
  return 0;
}
