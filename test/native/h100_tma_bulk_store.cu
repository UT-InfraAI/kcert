// Litmus probe of the TMA bulk-store premise h100_tma_bulk_store_conformance (spec/target/TmaBulkStore.v;
// h100@v0, adopted 2026-11-15, pending device validation). This is not a compiler lowering.
//
// A rank-3 packed FP32 tensor [n0, n1, n2] (innermost first) lies inside a larger allocation whose words outside
// the tensor are a guard sentinel. It is covered by tiles: box (64, d1, 1) at origins (64*a, d1*b, c). Edge tiles
// (n0 or n1 not a multiple of the box) stick out of the tensor, so the store must clip them.
//
// Each block is persistent and has GROUPS store groups of 128 threads, each with its own shared buffer of 64*d1
// words; group q of block k stores the tiles k*GROUPS + q, + grid*GROUPS, ... in epochs. One epoch is the protocol
// of the premise (the printed epilogue of emit/WgmmaConvPrinter.v, wc_store_epilogue):
//   leader: cp.async.bulk.wait_group.read 0           (mode 0; skipped in the negative controls, modes 1 and 3)
//   bar.sync (the group)
//   every thread: buffer[k] = pattern(tile, k)          (generic stores)
//   fence.proxy.async.shared::cta; bar.sync (the group)
//   leader: cp.async.bulk.tensor.3d.global.shared::cta.bulk_group [map, {o0, o1, o2}], [buffer]
//           cp.async.bulk.commit_group
// In mode 3 (the stronger negative control) every thread also overwrites the buffer with a poison right after the
// issue, behind one barrier and with no wait, so a store that is still reading stores poison words.
// At the end the leader waits for completion (cp.async.bulk.wait_group 0), except in mode 2 (diagnostic: exit
// without the wait). The next epoch overwrites the buffer right after the wait, so a store that read its buffer late
// would store a later tile's pattern. Extra warps (LOAD_WARPS per block) stream reads and writes of a scratch
// buffer meanwhile, and a second kernel on another stream may run alongside (the host decides).
//
// The checker kernel (stream-ordered after the store kernel, as the next pipeline stage is) compares every word of
// the allocation with its expected value: pattern(tile of the element, word of the element in the box) inside the
// tensor, the sentinel outside. It counts the words that hold a different tile's pattern (stale or later epoch), the
// guard words that changed, and the other mismatches.
//
// Bisection features (window 4). v7 of the #63 conv (emit/WgmmaConvPrinter.v, wc_storesb) faulted with an illegal
// instruction at its UTMASTG.3D while this litmus passed. Each v7 feature below is behind its own flag bit; with none
// set the kernel runs exactly the protocol above (modes 0-3, flag 16), with the same launch and shared memory.
//   flags & 32  (wgmma):    before each epoch's store every group runs a chain of CHUNKS chunks, each two
//                           wgmma.mma_async m64n128k8 f32.tf32.tf32 from shared descriptors over a ring stage
//                           (fence, commit_group, wait_group 0), as v7's consumer warpgroups do; the accumulators are
//                           folded into a value that is written to scratch only on an impossible match, so the
//                           stored pattern (and the checker) is unchanged. Without the producer the stage is zeroed.
//   flags & 64  (producer): one more warp whose lane 0 issues cp.async.bulk.tensor.3d loads (shared::cluster
//                           destination, mbarrier::complete_tx, 64B swizzle) of the scratch buffer into a ring of
//                           16 KB stages, two 8 KB boxes per stage, after mbarrier.arrive.expect_tx; every group thread
//                           waits on the full barrier of each chunk's stage and arrives on its empty barrier, as in v7
//   flags & 128 (bigsmem):  v7's layout: 197888 B of dynamic smem, base aligned up to 1024, the ring at 0, the store
//                           buffers at 0x20000 + q*0x8000, the 16 mbarriers at 0x30000 (needs d1 <= 128)
//   flags & 256 (ring8):    8 ring stages instead of 2 (needs the producer)
//   flags >> 16 (row pitch P, 0 = off): v7's tile origins. The first dimension is split into rows of P words and
//                           each row into floor(P/64) boxes, the box a of row y at o0 = y*P + 64*a; the words of a
//                           row past its last full box are never stored and must keep the sentinel. With P = 1022
//                           (#63's output width) odd rows start at o0 = 2 mod 4 words, not a 16-byte multiple, as
//                           v7's bulk stores of odd output rows do; P = 1024 is the aligned control.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdint>

#ifndef GROUPS
#define GROUPS 2
#endif
#define LOAD_WARPS 2
#define SENTINEL 0x7FBADBADu
#define CHUNKS 9           // v7: 9 chunks (taps) per tile
#define STAGE_BYTES 16384  // v7: 16 KB ring stages, two 8 KB boxes each
#define LOAD_PLANES 8192   // the load map: [16, 128, LOAD_PLANES] words of the scratch buffer
#define F_WGMMA 32
#define F_PRODUCER 64
#define F_BIGSMEM 128
#define F_RING8 256

__device__ __host__ __forceinline__ uint32_t pattern(uint32_t tile, uint32_t k, uint32_t salt) {
  uint32_t x = tile * 0x9E3779B1u ^ (k + 0x7F4A7C15u) * 0x85EBCA77u ^ salt * 0xC2B2AE3Du;
  x ^= x >> 15; x *= 0x2C1B3C6Du; x ^= x >> 12;
  return (x & 0x3FFFFFFFu) | 0x40000000u;  // never the sentinel
}

struct Geometry {
  int n0, n1, n2, d1, tiles0, tiles1, tiles;
  long long guard;  // words of sentinel before the tensor (and after it)
  int pitch;        // 0, or the row pitch P of the row-tiled first dimension (flags >> 16)
};

__device__ __forceinline__ void tile_origin(const Geometry& g, int t, int& o0, int& o1, int& o2) {
  const int a = t % g.tiles0;
  o0 = g.pitch ? (a / (g.pitch / 64)) * g.pitch + 64 * (a % (g.pitch / 64)) : 64 * a;
  o1 = g.d1 * ((t / g.tiles0) % g.tiles1);
  o2 = t / (g.tiles0 * g.tiles1);
}

// The dynamic shared memory layout (byte offsets from the base) for the flags. With no feature flag it is the
// original one: the GROUPS buffers back to back from offset 0, nothing else.
struct Layout {
  uint32_t buffer0, buffer_stride, ring, stages, barriers, bytes;
  bool align;  // the base is aligned up to 1024 by hand (as v7 does); bytes include the slack
};

__host__ __device__ inline Layout make_layout(int flags, int d1) {
  Layout l;
  const uint32_t buffer_bytes = 256u * uint32_t(d1);
  l.stages = (flags & F_PRODUCER) ? ((flags & F_RING8) ? 8 : 2) : ((flags & F_WGMMA) ? 1 : 0);
  if (flags & F_BIGSMEM) {
    l.ring = 0; l.buffer0 = 0x20000; l.buffer_stride = 0x8000; l.barriers = 0x30000; l.bytes = 197888; l.align = true;
  } else {
    l.buffer0 = 0; l.buffer_stride = buffer_bytes;
    l.ring = (GROUPS * buffer_bytes + 1023u) & ~1023u;
    l.barriers = l.ring + l.stages * STAGE_BYTES;
    l.align = l.stages != 0;
    l.bytes = l.stages ? l.barriers + 128 + 1024 : GROUPS * buffer_bytes;
  }
  return l;
}

// v7's wgmma: m64n128k8 f32.tf32.tf32, A and B from shared descriptors, scale-d from a predicate
__device__ __forceinline__ void wgmma_m64n128k8(float (&a)[64], uint64_t da, uint64_t db, int scale_d) {
  asm volatile("{\n.reg .pred p;\nsetp.ne.b32 p, %66, 0;\n"
               "wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32 {%0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15, %16, %17, %18, %19, %20, %21, %22, %23, %24, %25, %26, %27, %28, %29, %30, %31, %32, %33, %34, %35, %36, %37, %38, %39, %40, %41, %42, %43, %44, %45, %46, %47, %48, %49, %50, %51, %52, %53, %54, %55, %56, %57, %58, %59, %60, %61, %62, %63}, %64, %65, p, 1, 1;\n}"
               : "+f"(a[0]), "+f"(a[1]), "+f"(a[2]), "+f"(a[3]), "+f"(a[4]), "+f"(a[5]), "+f"(a[6]), "+f"(a[7]), "+f"(a[8]), "+f"(a[9]), "+f"(a[10]), "+f"(a[11]), "+f"(a[12]), "+f"(a[13]), "+f"(a[14]), "+f"(a[15]), "+f"(a[16]), "+f"(a[17]), "+f"(a[18]), "+f"(a[19]), "+f"(a[20]), "+f"(a[21]), "+f"(a[22]), "+f"(a[23]), "+f"(a[24]), "+f"(a[25]), "+f"(a[26]), "+f"(a[27]), "+f"(a[28]), "+f"(a[29]), "+f"(a[30]), "+f"(a[31]), "+f"(a[32]), "+f"(a[33]), "+f"(a[34]), "+f"(a[35]), "+f"(a[36]), "+f"(a[37]), "+f"(a[38]), "+f"(a[39]), "+f"(a[40]), "+f"(a[41]), "+f"(a[42]), "+f"(a[43]), "+f"(a[44]), "+f"(a[45]), "+f"(a[46]), "+f"(a[47]), "+f"(a[48]), "+f"(a[49]), "+f"(a[50]), "+f"(a[51]), "+f"(a[52]), "+f"(a[53]), "+f"(a[54]), "+f"(a[55]), "+f"(a[56]), "+f"(a[57]), "+f"(a[58]), "+f"(a[59]), "+f"(a[60]), "+f"(a[61]), "+f"(a[62]), "+f"(a[63])
               : "l"(da), "l"(db), "r"(scale_d));
}

// a no-swizzle K-major shared memory descriptor: start, leading byte offset 128, stride byte offset 256
__device__ __forceinline__ uint64_t smem_descriptor(uint32_t address) {
  return uint64_t((address & 0x3FFFF) >> 4) | (uint64_t(128 >> 4) << 16) | (uint64_t(256 >> 4) << 32);
}

__device__ __forceinline__ void mbarrier_wait(uint32_t bar, uint32_t parity) {
  asm volatile("{\n.reg .pred P1;\nWAIT:\nmbarrier.try_wait.parity.shared.b64 P1, [%0], %1, 10000000;\n"
               "@P1 bra.uni DONE;\nbra.uni WAIT;\nDONE:\n}" :: "r"(bar), "r"(parity) : "memory");
}

// the epochs of group 0 of a block: the producer loads CHUNKS stages for each, and with the producer group q runs as
// many (skipping the store of a tile past the end)
__device__ __forceinline__ int block_epochs(const Geometry& g, int block, int grid) {
  const int first = block * GROUPS;
  return first < g.tiles ? (g.tiles - 1 - first) / (grid * GROUPS) + 1 : 0;
}

__global__ void __launch_bounds__(GROUPS * 128 + LOAD_WARPS * 32 + 32)
store_epochs(const __grid_constant__ CUtensorMap map, const CUtensorMap* gmap, const CUtensorMap* lmap, Geometry g,
             uint32_t salt, int flags, float* scratch, long long scratch_words) {
  // flags & 15: the mode; flags & 16: use the copy of the map in global memory (as the KDSL kernels pass their maps)
  // instead of the __grid_constant__ parameter; flags & 32..256 and flags >> 16: the bisection features (above)
  const int mode = flags & 15;
  const void* map_address = (flags & 16) ? static_cast<const void*>(gmap) : static_cast<const void*>(&map);
  extern __shared__ __align__(1024) uint32_t smem[];
  const int tid = threadIdx.x;
  const Layout L = make_layout(flags, g.d1);
  const uint32_t raw = uint32_t(__cvta_generic_to_shared(smem));
  const uint32_t base = L.align ? (raw + 1023u) & ~1023u : raw;
  uint32_t* const sbase = smem + (base - raw) / 4;
  const uint32_t full = base + L.barriers, empty = full + 64;  // full[s] at full + 8s, empty[s] at empty + 8s
  if (L.stages) {
    if (!(flags & F_PRODUCER)) {  // the wgmma operands without a producer: a zeroed stage
      for (uint32_t k = tid; k < STAGE_BYTES / 4; k += blockDim.x) sbase[L.ring / 4 + k] = 0;
      asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    }
    if (tid == 0) {
      for (uint32_t s = 0; s < L.stages; ++s) {
        asm volatile("mbarrier.init.shared.b64 [%0], 1;" :: "r"(full + 8 * s) : "memory");
        asm volatile("mbarrier.init.shared.b64 [%0], %1;" :: "r"(empty + 8 * s), "r"(GROUPS * 128) : "memory");
      }
      asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    }
    __syncthreads();
  }
  if (tid >= GROUPS * 128 + LOAD_WARPS * 32) {
    // the producer warp (launched only with F_PRODUCER): lane 0 fills the ring, CHUNKS stages per epoch of group 0
    if (tid != GROUPS * 128 + LOAD_WARPS * 32) return;
    const long long total = (long long)block_epochs(g, blockIdx.x, gridDim.x) * CHUNKS;
    for (long long n = 0; n < total; ++n) {
      const uint32_t s = uint32_t(n % L.stages);
      if (n >= L.stages) mbarrier_wait(empty + 8 * s, uint32_t((n / L.stages - 1) & 1));
      const uint32_t stage = base + L.ring + s * STAGE_BYTES;
      const int plane = int((2 * (n + blockIdx.x)) % (LOAD_PLANES - 1));
      asm volatile("mbarrier.arrive.expect_tx.shared.b64 _, [%0], %1;" :: "r"(full + 8 * s), "r"(STAGE_BYTES)
                   : "memory");
      asm volatile("cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, "
                   "%3, %4}], [%5];" :: "r"(stage), "l"(lmap), "r"(0), "r"(0), "r"(plane), "r"(full + 8 * s)
                   : "memory");
      asm volatile("cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, "
                   "%3, %4}], [%5];" :: "r"(stage + STAGE_BYTES / 2), "l"(lmap), "r"(0), "r"(0), "r"(plane + 1),
                   "r"(full + 8 * s) : "memory");
    }
    return;
  }
  if (tid >= GROUPS * 128) {
    // concurrent load: stream reads and writes of the scratch buffer
    long long lane = (long long)blockIdx.x * LOAD_WARPS * 32 + (tid - GROUPS * 128);
    long long stride = (long long)gridDim.x * LOAD_WARPS * 32;
    for (int r = 0; r < 4; ++r)
      for (long long i = lane; i < scratch_words; i += stride) scratch[i] = scratch[i] * 0.5f + 1.0f;
    return;
  }
  const int q = tid / 128, lt = tid % 128;
  const int words = 64 * g.d1;
  uint32_t* buffer = sbase + (L.buffer0 + q * L.buffer_stride) / 4;
  const uint32_t buffer_address = uint32_t(__cvta_generic_to_shared(buffer));
  const int first = blockIdx.x * GROUPS + q, step = gridDim.x * GROUPS;
  const int epochs = (flags & F_PRODUCER) ? block_epochs(g, blockIdx.x, gridDim.x)
                                          : (first < g.tiles ? (g.tiles - 1 - first) / step + 1 : 0);
  uint32_t fold = 0;
  for (int i = 0; i < epochs; ++i) {
    const int t = first + i * step;
    if (L.stages) {
      // v7's consumer chain: per chunk wait for the stage (producer), wgmma over it (wgmma), release it (producer)
      float acc[64];
      for (int k = 0; k < 64; ++k) acc[k] = 0.0f;
      for (int c = 0; c < CHUNKS; ++c) {
        const long long n = (long long)i * CHUNKS + c;
        const uint32_t s = uint32_t(n % L.stages);
        const uint32_t stage = base + L.ring + s * STAGE_BYTES;
        if (flags & F_PRODUCER) mbarrier_wait(full + 8 * s, uint32_t((n / L.stages) & 1));
        if (flags & F_WGMMA) {
          asm volatile("wgmma.fence.sync.aligned;" ::: "memory");
          wgmma_m64n128k8(acc, smem_descriptor(stage), smem_descriptor(stage + STAGE_BYTES / 2), c > 0);
          wgmma_m64n128k8(acc, smem_descriptor(stage + 2048), smem_descriptor(stage + STAGE_BYTES / 2 + 4096), 1);
          asm volatile("wgmma.commit_group.sync.aligned;" ::: "memory");
          asm volatile("wgmma.wait_group.sync.aligned 0;" ::: "memory");
        } else {
          fold ^= sbase[(stage - base) / 4 + lt];
        }
        if (flags & F_PRODUCER) asm volatile("mbarrier.arrive.shared.b64 _, [%0];" :: "r"(empty + 8 * s) : "memory");
      }
      for (int k = 0; k < 64; ++k) fold ^= __float_as_uint(acc[k]);
    }
    if (t >= g.tiles) continue;  // only with the producer: this group has no tile in the block's last epoch
    if (lt == 0 && mode != 1 && mode != 3) asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
    asm volatile("bar.sync %0, 128;" :: "r"(1 + q) : "memory");
    for (int k = lt; k < words; k += 128) buffer[k] = pattern(uint32_t(t), uint32_t(k), salt);
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    asm volatile("bar.sync %0, 128;" :: "r"(1 + q) : "memory");
    if (lt == 0) {
      int o0, o1, o2;
      tile_origin(g, t, o0, o1, o2);
      asm volatile("cp.async.bulk.tensor.3d.global.shared::cta.bulk_group [%0, {%1, %2, %3}], [%4];"
                   :: "l"(map_address), "r"(o0), "r"(o1), "r"(o2), "r"(buffer_address) : "memory");
      asm volatile("cp.async.bulk.commit_group;" ::: "memory");
    }
    if (mode == 3) {
      // negative control: every thread overwrites the buffer right after the issue (one barrier, no wait), with
      // 16-byte stores, the last box rows first, so a store that has not finished reading picks up the poison
      asm volatile("bar.sync %0, 128;" :: "r"(1 + q) : "memory");
      uint4* vbuffer = reinterpret_cast<uint4*>(buffer);
      const uint4 poison = make_uint4(SENTINEL ^ 1u, SENTINEL ^ 2u, SENTINEL ^ 3u, SENTINEL ^ 4u);
      for (int k = words / 4 - 1 - lt; k >= 0; k -= 128) vbuffer[k] = poison;
    }
  }
  if (lt == 0 && mode != 2) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
  if (fold == (salt ^ 0x9E3779B9u) && fold == 0x5EED5EEDu) scratch[tid] = 1.0f;  // practically never: keeps the chain
}

// counts[0]: tensor words holding another tile's pattern; [1]: other tensor mismatches; [2]: changed guard words;
// (with a row pitch, also the words past a row's last box that changed); [3]: tensor words checked
__global__ void check_words(const uint32_t* all, Geometry g, uint32_t salt, int epoch_stride,
                            unsigned long long* counts) {
  const long long tensor = (long long)g.n0 * g.n1 * g.n2;
  const long long total = tensor + 2 * g.guard;
  for (long long i = (long long)blockIdx.x * blockDim.x + threadIdx.x; i < total; i += (long long)gridDim.x * blockDim.x) {
    const uint32_t w = all[i];
    const long long e = i - g.guard;
    if (e < 0 || e >= tensor) {
      if (w != SENTINEL) atomicAdd(&counts[2], 1ull);
      continue;
    }
    const int i0 = int(e % g.n0), i1 = int((e / g.n0) % g.n1), i2 = int(e / ((long long)g.n0 * g.n1));
    int a = i0 / 64, x = i0 % 64;
    if (g.pitch) {  // row tiling: the words of a row past its last full box are never stored
      const int per = g.pitch / 64, y = i0 / g.pitch, r = i0 % g.pitch;
      if (r >= 64 * per) {
        if (w != SENTINEL) atomicAdd(&counts[2], 1ull);
        continue;
      }
      a = y * per + r / 64; x = r % 64;
    }
    const int t = a + g.tiles0 * ((i1 / g.d1) + g.tiles1 * i2);
    const uint32_t k = uint32_t(x + 64 * (i1 % g.d1));
    atomicAdd(&counts[3], 1ull);
    if (w == pattern(uint32_t(t), k, salt)) continue;
    // the same group's earlier and later epochs store the tiles t -+ epoch_stride (grid*GROUPS)
    bool other = false;
    for (int e = -2; e <= 2 && !other; ++e) {
      const int u = t + e * epoch_stride;
      if (e && u >= 0 && u < g.tiles && w == pattern(uint32_t(u), k, salt)) other = true;
    }
    atomicAdd(&counts[other ? 0 : 1], 1ull);
  }
}

extern "C" int kdsl_tma_store_litmus(int n0, int n1, int n2, int d1, int grid, int rounds, int mode, int concurrent,
                                      unsigned salt0, unsigned long long* totals, int* sm_count) {
  cudaDeviceProp prop;
  if (cudaGetDeviceProperties(&prop, 0) != cudaSuccess) return 1;
  *sm_count = prop.multiProcessorCount;
  if (n0 % 4 || d1 < 1 || d1 > 256) return 2;
  // mode carries the flags of store_epochs: the mode, 16 (map in global memory), the features, the row pitch << 16
  const int pitch = (mode >> 16) & 0xFFFF;
  if ((mode & F_BIGSMEM) && d1 > 128) return 2;  // a 32 KB buffer per group
  if ((mode & F_RING8) && !(mode & F_PRODUCER)) return 2;
  if (pitch && (pitch < 64 || n0 % pitch)) return 2;
  Geometry g;
  g.n0 = n0; g.n1 = n1; g.n2 = n2; g.d1 = d1; g.pitch = pitch;
  g.tiles0 = pitch ? (n0 / pitch) * (pitch / 64) : (n0 + 63) / 64;
  g.tiles1 = (n1 + d1 - 1) / d1; g.tiles = g.tiles0 * g.tiles1 * n2;
  g.guard = 1 << 16;
  const long long tensor = (long long)n0 * n1 * n2, total = tensor + 2 * g.guard;
  uint32_t* all = nullptr;
  float* scratch = nullptr;
  float* other = nullptr;
  unsigned long long* counts = nullptr;
  const long long scratch_words = 1ll << 24;
  if (cudaMalloc(&all, total * 4) || cudaMalloc(&scratch, scratch_words * 4) || cudaMalloc(&other, scratch_words * 4) ||
      cudaMalloc(&counts, 4 * sizeof(unsigned long long)))
    return 3;
  CUtensorMap map;
  cuuint64_t dims[3] = {cuuint64_t(n0), cuuint64_t(n1), cuuint64_t(n2)};
  cuuint64_t strides[2] = {cuuint64_t(n0) * 4, cuuint64_t(n0) * n1 * 4};
  cuuint32_t box[3] = {64, cuuint32_t(d1), 1}, elements[3] = {1, 1, 1};
  CUresult encoded = cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, 3, all + g.guard, dims, strides, box,
                                            elements, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
                                            CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
  if (encoded != CUDA_SUCCESS) return 4;
  CUtensorMap* gmap = nullptr;
  if (cudaMalloc(&gmap, sizeof(CUtensorMap)) || cudaMemcpy(gmap, &map, sizeof(CUtensorMap), cudaMemcpyHostToDevice))
    return 8;
  // the producer's load map: [16, 128, LOAD_PLANES] words of the scratch buffer, box [16, 128, 1] (8 KB), 64B swizzle
  CUtensorMap load_map;
  cuuint64_t load_dims[3] = {16, 128, LOAD_PLANES};
  cuuint64_t load_strides[2] = {16 * 4, 16 * 128 * 4};
  cuuint32_t load_box[3] = {16, 128, 1};
  if (cuTensorMapEncodeTiled(&load_map, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, 3, scratch, load_dims, load_strides, load_box,
                             elements, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_64B,
                             CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE) != CUDA_SUCCESS)
    return 4;
  CUtensorMap* glmap = nullptr;
  if (cudaMalloc(&glmap, sizeof(CUtensorMap)) ||
      cudaMemcpy(glmap, &load_map, sizeof(CUtensorMap), cudaMemcpyHostToDevice))
    return 8;
  // without a feature flag: the original launch (threads, shared) for the store kernel and the side kernel alike
  const int side_threads = GROUPS * 128 + LOAD_WARPS * 32;
  const int threads = side_threads + ((mode & F_PRODUCER) ? 32 : 0);
  const size_t side_shared = size_t(GROUPS) * 64 * d1 * 4;
  const size_t shared = make_layout(mode, d1).bytes;
  if (cudaFuncSetAttribute(store_epochs, cudaFuncAttributeMaxDynamicSharedMemorySize,
                           int(shared > side_shared ? shared : side_shared)))
    return 5;
  cudaStream_t side;
  cudaStreamCreateWithFlags(&side, cudaStreamNonBlocking);
  cudaMemset(scratch, 0, scratch_words * 4);
  cudaMemset(other, 0, scratch_words * 4);
  for (int i = 0; i < 4; ++i) totals[i] = 0;
  for (int r = 0; r < rounds; ++r) {
    const uint32_t salt = salt0 + uint32_t(r);
    cuMemsetD32(CUdeviceptr(all), SENTINEL, size_t(total));
    cudaMemset(counts, 0, 4 * sizeof(unsigned long long));
    if (concurrent)  // a second kernel streaming the other scratch buffer on a non-blocking stream
      store_epochs<<<prop.multiProcessorCount, side_threads, side_shared, side>>>(
          map, gmap, glmap, Geometry{4, 1, 0, 1, 0, 0, 0, 0, 0}, salt, 0, other, scratch_words);
    store_epochs<<<grid, threads, shared>>>(map, gmap, glmap, g, salt, mode, scratch, scratch_words);
    check_words<<<4 * prop.multiProcessorCount, 256>>>(all, g, salt, grid * GROUPS, counts);
    unsigned long long host[4];
    if (cudaMemcpy(host, counts, sizeof host, cudaMemcpyDeviceToHost)) return 6;
    for (int i = 0; i < 4; ++i) totals[i] += host[i];
  }
  cudaDeviceSynchronize();
  int status = cudaGetLastError() == cudaSuccess ? 0 : 7;
  cudaStreamDestroy(side);
  cudaFree(all); cudaFree(scratch); cudaFree(other); cudaFree(counts); cudaFree(gmap); cudaFree(glmap);
  return status;
}
