// Host-only oracle for the TF32 wgmma layouts of spec/machine/WgmmaTf32Contraction.v (#578).
// It evaluates NVIDIA CuTe's own definitions (cute/atom/mma_traits_sm90_gmma.hpp, cute/swizzle.hpp)
// and prints one JSON object per line:
//   - "swizzle": Swizzle<B,4,3>::apply(x) for x < 8192 and B = 0..3;
//   - "fragment": CLayout_64xN(t, v) for every N in {8, ..., 256}, and ALayout_64x8(t, v);
//   - "smem": for each K-major TF32 atom (Layout_K_INTER/SW32/SW64/SW128_Atom<tfloat32_t>), each row count
//     R in {8, ..., 256}, two atom orders and three base addresses, every 8-column K slice of the tile:
//     the GmmaDescriptor that make_gmma_desc<Major::K> builds and the swizzled byte address of each
//     element (r, k), r < R, k < 8.
// The pointers are fake shared-memory addresses: they are only formed, never dereferenced for a load or
// store. __cvta_generic_to_shared is defined as the identity so that make_gmma_desc encodes the start
// address on the host.
#include <cstdint>
#include <cstddef>
#include <cstdio>
#include <utility>
inline std::size_t __cvta_generic_to_shared(void const* p) { return reinterpret_cast<std::uintptr_t>(p); }
#define CUTE_CVTA_GENERIC_TO_SHARED_ACTIVATED 1
#include <cute/tensor.hpp>
#include <cute/atom/mma_traits_sm90_gmma.hpp>

using namespace cute;
using T = cute::tfloat32_t;

template <int B>
void print_swizzle() {
  std::printf("{\"kind\":\"swizzle\",\"bits\":%d,\"values\":[", B);
  for (int x = 0; x < 8192; ++x) std::printf("%s%d", x ? "," : "", int(Swizzle<B, 4, 3>::apply(x)));
  std::printf("]}\n");
}

template <int N>
void print_c_layout() {
  using L = SM90::GMMA::CLayout_64xN<N>;
  L layout{};
  std::printf("{\"kind\":\"fragment\",\"operand\":\"D\",\"n\":%d,\"values\":[", N);
  for (int t = 0; t < 128; ++t)
    for (int v = 0; v < N / 2; ++v) std::printf("%s%d", (t || v) ? "," : "", int(layout(t, v)));
  std::printf("]}\n");
}

void print_a_layout() {
  SM90::GMMA::ALayout_64x8 layout{};
  std::printf("{\"kind\":\"fragment\",\"operand\":\"A\",\"n\":8,\"values\":[");
  for (int t = 0; t < 128; ++t)
    for (int v = 0; v < 4; ++v) std::printf("%s%d", (t || v) ? "," : "", int(layout(t, v)));
  std::printf("]}\n");
}

// Mode names follow the PTX swizzle modes.
template <class Atom>
void print_tile(char const* mode, int order, std::uintptr_t base, Atom atom, auto rows, auto cols) {
  auto shape = make_shape(rows, cols);
  auto emit = [&](auto smem_layout) {
    Tensor tile = make_tensor(make_smem_ptr(reinterpret_cast<T*>(base)), smem_layout);
    Tensor slices = flat_divide(tile, make_shape(rows, _8{}));  // (R, 8, 1, K/8)
    for (int j = 0; j < size<3>(slices); ++j) {
      Tensor slice = slices(_, _, 0, j);
      GmmaDescriptor desc = SM90::GMMA::make_gmma_desc<SM90::GMMA::Major::K>(slice);
      std::printf("{\"kind\":\"smem\",\"mode\":\"%s\",\"order\":%d,\"base\":%lu,\"rows\":%d,\"cols\":%d,"
                  "\"slice\":%d,\"descriptor\":%llu,\"addresses\":[",
                  mode, order, (unsigned long)base, int(size<0>(slice)), int(size<1>(tile)), j,
                  (unsigned long long)desc.desc_);
      for (int r = 0; r < size<0>(slice); ++r)
        for (int k = 0; k < 8; ++k) {
          std::uintptr_t address = reinterpret_cast<std::uintptr_t>(&slice(r, k));
          std::printf("%s%lu", (r || k) ? "," : "", (unsigned long)address);
        }
      std::printf("]}\n");
    }
  };
  if (order == 0) emit(tile_to_shape(atom, shape));
  else emit(tile_to_shape(atom, shape, Step<_2, _1>{}));
}

template <int R>
void print_rows() {
  std::uintptr_t const bases[] = {0x0, 0x1400, 0x8000};
  for (std::uintptr_t base : bases)
    for (int order = 0; order < 2; ++order) {
      print_tile("none", order, base, SM90::GMMA::Layout_K_INTER_Atom<T>{}, Int<R>{}, Int<16>{});
      print_tile("32B", order, base, SM90::GMMA::Layout_K_SW32_Atom<T>{}, Int<R>{}, Int<16>{});
      print_tile("64B", order, base, SM90::GMMA::Layout_K_SW64_Atom<T>{}, Int<R>{}, Int<32>{});
      print_tile("128B", order, base, SM90::GMMA::Layout_K_SW128_Atom<T>{}, Int<R>{}, Int<64>{});
    }
  // A 16-byte aligned base exercises a start address that is not 32-byte aligned (no swizzle only).
  print_tile("none", 0, 0x10, SM90::GMMA::Layout_K_INTER_Atom<T>{}, Int<R>{}, Int<16>{});
}

template <int... I>
void print_all(std::integer_sequence<int, I...>) {
  (print_c_layout<8 * (I + 1)>(), ...);
  (print_rows<8 * (I + 1)>(), ...);
}

int main() {
  print_swizzle<0>();
  print_swizzle<1>();
  print_swizzle<2>();
  print_swizzle<3>();
  print_a_layout();
  print_all(std::make_integer_sequence<int, 32>{});
  return 0;
}
