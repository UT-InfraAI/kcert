// Hopper / GH200 (sm_90a) PTX Litmus Harness:
//   Part A: Packed f16x2 (7 ops) & ALL bf16x2 (7 ops, including Hopper-only
//           add.rn.bf16x2, sub.rn.bf16x2, mul.rn.bf16x2, tanh.approx.bf16x2)
//           vs two independent scalar ops, including -0.0, subnormals, +-Inf, NaNs,
//           and exhaustive 16-bit cross-lane independence sweep.
//   Part B: L2 cache prefetch sizes (64B/128B/256B), L2 eviction policies
//           (evict_first/last/normal/unchanged), prefetch.global.{L1,L2}, and
//           cp.async.{ca,cg}.L2::{128B,256B} semantic erasure vs plain ld.global.
//   Part C: Failing negative control (intentional lane-swap corruption).
//
// Build (sm_90a):
//   nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false
//        gh200_packed_alu_hints_litmus.cu -o /tmp/gh200_packed_alu_hints_litmus

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK_CUDA(call)                                                       \
  do {                                                                         \
    cudaError_t err__ = (call);                                                \
    if (err__ != cudaSuccess) {                                                \
      fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,            \
              cudaGetErrorString(err__));                                      \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)

__device__ __forceinline__ uint32_t pack_u16x2(uint16_t lo, uint16_t hi) {
  return (uint32_t)lo | ((uint32_t)hi << 16);
}
__device__ __forceinline__ uint16_t unpack_lo(uint32_t w) {
  return (uint16_t)(w & 0xffffu);
}
__device__ __forceinline__ uint16_t unpack_hi(uint32_t w) {
  return (uint16_t)((w >> 16) & 0xffffu);
}

enum HopperPackedOpId {
  OP_F16_ADD = 0,
  OP_F16_SUB = 1,
  OP_F16_MUL = 2,
  OP_F16_FMA = 3,
  OP_F16_MAX = 4,
  OP_F16_MIN = 5,
  OP_F16_TANH = 6,
  OP_BF16_ADD = 7,
  OP_BF16_SUB = 8,
  OP_BF16_MUL = 9,
  OP_BF16_FMA = 10,
  OP_BF16_MAX = 11,
  OP_BF16_MIN = 12,
  OP_BF16_TANH = 13,
  OP_COUNT = 14
};

static const char *OP_NAMES[OP_COUNT] = {
    "add.rn.f16x2",      "sub.rn.f16x2",      "mul.rn.f16x2",
    "fma.rn.f16x2",      "max.f16x2",         "min.f16x2",
    "tanh.approx.f16x2", "add.rn.bf16x2",     "sub.rn.bf16x2",
    "mul.rn.bf16x2",     "fma.rn.bf16x2",     "max.bf16x2",
    "min.bf16x2",        "tanh.approx.bf16x2"};

static const char *SCALAR_NAMES[OP_COUNT] = {
    "add.rn.f16",       "sub.rn.f16",       "mul.rn.f16",
    "fma.rn.f16",       "max.f16",          "min.f16",
    "tanh.approx.f16",  "add.rn.bf16",      "sub.rn.bf16",
    "mul.rn.bf16",      "fma.rn.bf16",      "max.bf16",
    "min.bf16",         "tanh.approx.bf16"};

__device__ __forceinline__ uint32_t eval_packed_op_sm90a(int op, uint32_t a,
                                                         uint32_t b,
                                                         uint32_t c) {
  uint32_t d = 0;
  switch (op) {
  case OP_F16_ADD:
    asm volatile("add.rn.f16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_F16_SUB:
    asm volatile("sub.rn.f16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_F16_MUL:
    asm volatile("mul.rn.f16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_F16_FMA:
    asm volatile("fma.rn.f16x2 %0, %1, %2, %3;"
                 : "=r"(d)
                 : "r"(a), "r"(b), "r"(c));
    break;
  case OP_F16_MAX:
    asm volatile("max.f16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_F16_MIN:
    asm volatile("min.f16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_F16_TANH:
    asm volatile("tanh.approx.f16x2 %0, %1;" : "=r"(d) : "r"(a));
    break;
  case OP_BF16_ADD:
    asm volatile("add.rn.bf16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_BF16_SUB:
    asm volatile("sub.rn.bf16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_BF16_MUL:
    asm volatile("mul.rn.bf16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_BF16_FMA:
    asm volatile("fma.rn.bf16x2 %0, %1, %2, %3;"
                 : "=r"(d)
                 : "r"(a), "r"(b), "r"(c));
    break;
  case OP_BF16_MAX:
    asm volatile("max.bf16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_BF16_MIN:
    asm volatile("min.bf16x2 %0, %1, %2;" : "=r"(d) : "r"(a), "r"(b));
    break;
  case OP_BF16_TANH:
    asm volatile("tanh.approx.bf16x2 %0, %1;" : "=r"(d) : "r"(a));
    break;
  }
  return d;
}

__device__ __forceinline__ uint16_t eval_scalar_op_sm90a(int op, uint16_t a,
                                                         uint16_t b,
                                                         uint16_t c) {
  uint16_t d = 0;
  switch (op) {
  case OP_F16_ADD:
    asm volatile("add.rn.f16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_F16_SUB:
    asm volatile("sub.rn.f16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_F16_MUL:
    asm volatile("mul.rn.f16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_F16_FMA:
    asm volatile("fma.rn.f16 %0, %1, %2, %3;"
                 : "=h"(d)
                 : "h"(a), "h"(b), "h"(c));
    break;
  case OP_F16_MAX:
    asm volatile("max.f16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_F16_MIN:
    asm volatile("min.f16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_F16_TANH:
    asm volatile("tanh.approx.f16 %0, %1;" : "=h"(d) : "h"(a));
    break;
  case OP_BF16_ADD:
    asm volatile("add.rn.bf16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_BF16_SUB:
    asm volatile("sub.rn.bf16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_BF16_MUL:
    asm volatile("mul.rn.bf16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_BF16_FMA:
    asm volatile("fma.rn.bf16 %0, %1, %2, %3;"
                 : "=h"(d)
                 : "h"(a), "h"(b), "h"(c));
    break;
  case OP_BF16_MAX:
    asm volatile("max.bf16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_BF16_MIN:
    asm volatile("min.bf16 %0, %1, %2;" : "=h"(d) : "h"(a), "h"(b));
    break;
  case OP_BF16_TANH:
    asm volatile("tanh.approx.bf16 %0, %1;" : "=h"(d) : "h"(a));
    break;
  }
  return d;
}

__global__ void test_packed_vs_scalar_sm90a(int op, const uint32_t *a_arr,
                                            const uint32_t *b_arr,
                                            const uint32_t *c_arr, int n,
                                            int swap_lanes_neg_ctrl,
                                            unsigned long long *mismatches) {
  int idx = blockIdx.x * blockDim.x + threadIdx.x;
  if (idx >= n)
    return;
  uint32_t a = a_arr[idx];
  uint32_t b = b_arr[idx];
  uint32_t c = c_arr[idx];

  uint32_t packed = eval_packed_op_sm90a(op, a, b, c);
  if (swap_lanes_neg_ctrl) {
    packed = pack_u16x2(unpack_hi(packed), unpack_lo(packed));
  }
  uint16_t s_lo =
      eval_scalar_op_sm90a(op, unpack_lo(a), unpack_lo(b), unpack_lo(c));
  uint16_t s_hi =
      eval_scalar_op_sm90a(op, unpack_hi(a), unpack_hi(b), unpack_hi(c));
  if (packed != pack_u16x2(s_lo, s_hi)) {
    atomicAdd(mismatches, 1ULL);
  }
}

__global__ void test_lane_independence_sm90a(int op, uint16_t a_fix,
                                             uint16_t b_fix, uint16_t c_fix,
                                             unsigned long long *mismatches) {
  int v = blockIdx.x * blockDim.x + threadIdx.x;
  if (v >= 65536)
    return;
  uint16_t sweep = (uint16_t)v;
  uint16_t ref_scalar = eval_scalar_op_sm90a(op, a_fix, b_fix, c_fix);

  uint32_t p_lo = eval_packed_op_sm90a(
      op, pack_u16x2(a_fix, sweep),
      pack_u16x2(b_fix, (uint16_t)(sweep ^ 0x55aau)),
      pack_u16x2(c_fix, (uint16_t)(~sweep)));
  if (unpack_lo(p_lo) != ref_scalar) {
    atomicAdd(mismatches, 1ULL);
  }

  uint32_t p_hi = eval_packed_op_sm90a(
      op, pack_u16x2(sweep, a_fix),
      pack_u16x2((uint16_t)(sweep ^ 0xaa55u), b_fix),
      pack_u16x2((uint16_t)(~sweep), c_fix));
  if (unpack_hi(p_hi) != ref_scalar) {
    atomicAdd(mismatches, 1ULL);
  }
}

enum HintMode {
  HINT_PLAIN = 0,
  HINT_L2_64B = 1,
  HINT_L2_128B = 2,
  HINT_L2_256B = 3,
  HINT_PREFETCH_L1 = 4,
  HINT_PREFETCH_L2 = 5,
  HINT_EVICT_FIRST = 6,
  HINT_EVICT_LAST_128B = 7,
  HINT_EVICT_NORMAL = 8,
  HINT_EVICT_UNCHANGED_256B = 9,
  HINT_CP_ASYNC_CA_128B = 10,
  HINT_CP_ASYNC_CG_256B = 11,
  HINT_COUNT = 12
};

static const char *HINT_NAMES[HINT_COUNT] = {
    "plain_ld_global_u32",
    "ld.global.L2::64B.u32",
    "ld.global.L2::128B.u32",
    "ld.global.L2::256B.u32",
    "prefetch.global.L1 + ld.global.u32",
    "prefetch.global.L2 + ld.global.u32",
    "createpolicy.L2::evict_first + ld.global.L2::cache_hint.u32",
    "createpolicy.L2::evict_last + ld.global.L2::cache_hint.L2::128B.u32",
    "createpolicy.L2::evict_normal + ld.global.L2::cache_hint.u32",
    "createpolicy.L2::evict_unchanged + ld.global.L2::cache_hint.L2::256B.u32",
    "cp.async.ca.shared.global.L2::128B (16B)",
    "cp.async.cg.shared.global.L2::256B (16B)"};

__global__ void test_cache_hint_load_sm90a(int mode, const uint32_t *src,
                                           uint32_t *dst, int n) {
  int idx = blockIdx.x * blockDim.x + threadIdx.x;
  if (idx >= n)
    return;
  const uint32_t *ptr = src + idx;
  uint32_t val = 0;
  uint64_t policy = 0;

  switch (mode) {
  case HINT_PLAIN:
    asm volatile("ld.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_L2_64B:
    asm volatile("ld.global.L2::64B.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_L2_128B:
    asm volatile("ld.global.L2::128B.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_L2_256B:
    asm volatile("ld.global.L2::256B.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_PREFETCH_L1:
    asm volatile("prefetch.global.L1 [%0];" ::"l"(ptr));
    asm volatile("ld.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_PREFETCH_L2:
    asm volatile("prefetch.global.L2 [%0];" ::"l"(ptr));
    asm volatile("ld.global.u32 %0, [%1];" : "=r"(val) : "l"(ptr));
    break;
  case HINT_EVICT_FIRST:
    asm volatile("createpolicy.fractional.L2::evict_first.b64 %0, 1.0;"
                 : "=l"(policy));
    asm volatile("ld.global.L2::cache_hint.u32 %0, [%1], %2;"
                 : "=r"(val)
                 : "l"(ptr), "l"(policy));
    break;
  case HINT_EVICT_LAST_128B:
    asm volatile("createpolicy.fractional.L2::evict_last.b64 %0, 1.0;"
                 : "=l"(policy));
    asm volatile("ld.global.L2::cache_hint.L2::128B.u32 %0, [%1], %2;"
                 : "=r"(val)
                 : "l"(ptr), "l"(policy));
    break;
  case HINT_EVICT_NORMAL:
    asm volatile("createpolicy.fractional.L2::evict_normal.b64 %0, 1.0;"
                 : "=l"(policy));
    asm volatile("ld.global.L2::cache_hint.u32 %0, [%1], %2;"
                 : "=r"(val)
                 : "l"(ptr), "l"(policy));
    break;
  case HINT_EVICT_UNCHANGED_256B:
    asm volatile("createpolicy.fractional.L2::evict_unchanged.b64 %0, 1.0;"
                 : "=l"(policy));
    asm volatile("ld.global.L2::cache_hint.L2::256B.u32 %0, [%1], %2;"
                 : "=r"(val)
                 : "l"(ptr), "l"(policy));
    break;
  }
  dst[idx] = val;
}

__global__ void test_cp_async_hint_sm90a(int use_cg_256b, const uint4 *src,
                                         uint4 *dst, int n_vec4) {
  __shared__ alignas(16) uint4 smem[256];
  int tid = threadIdx.x;
  int idx = blockIdx.x * blockDim.x + tid;
  if (idx < n_vec4) {
    uint32_t smem_addr =
        static_cast<uint32_t>(__cvta_generic_to_shared(&smem[tid]));
    const void *gmem_ptr = &src[idx];

    if (use_cg_256b) {
      asm volatile("cp.async.cg.shared.global.L2::256B [%0], [%1], 16;"
                   ::"r"(smem_addr), "l"(gmem_ptr) : "memory");
    } else {
      asm volatile("cp.async.ca.shared.global.L2::128B [%0], [%1], 16;"
                   ::"r"(smem_addr), "l"(gmem_ptr) : "memory");
    }
    asm volatile("cp.async.commit_group;" ::: "memory");
    asm volatile("cp.async.wait_group 0;" ::: "memory");
  }
  __syncthreads();
  if (idx < n_vec4) {
    dst[idx] = smem[tid];
  }
}

static uint32_t xorshift32(uint32_t *state) {
  uint32_t x = *state;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  *state = x;
  return x;
}

static const uint16_t F16_SPECIALS[20] = {
    0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400,
    0x8400, 0x3800, 0xb800, 0x3c00, 0xbc00, 0x4000, 0xc000,
    0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00, 0x7e5a};

static const uint16_t BF16_SPECIALS[20] = {
    0x0000, 0x8000, 0x0001, 0x8001, 0x007f, 0x807f, 0x0080,
    0x8080, 0x3f00, 0xbf00, 0x3f80, 0xbf80, 0x4000, 0xc000,
    0x7f7f, 0xff7f, 0x7f80, 0xff80, 0x7fc0, 0x7fc5};

int main(void) {
  cudaDeviceProp prop;
  CHECK_CUDA(cudaGetDeviceProperties(&prop, 0));
  int runtime_ver = 0, driver_ver = 0;
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));
  CHECK_CUDA(cudaDriverGetVersion(&driver_ver));

  const int N_SPECIAL = 8000;
  const int N_RAND = 65536;
  const int N_TOTAL = N_SPECIAL + N_RAND;

  uint32_t *h_a_f16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));
  uint32_t *h_b_f16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));
  uint32_t *h_c_f16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));
  uint32_t *h_a_bf16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));
  uint32_t *h_b_bf16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));
  uint32_t *h_c_bf16 = (uint32_t *)malloc(N_TOTAL * sizeof(uint32_t));

  int idx = 0;
  for (int i = 0; i < 20; ++i) {
    for (int j = 0; j < 20; ++j) {
      for (int k = 0; k < 20; ++k) {
        int i2 = (i * 7 + 3) % 20;
        int j2 = (j * 11 + 5) % 20;
        int k2 = (k * 13 + 7) % 20;
        h_a_f16[idx] = (uint32_t)F16_SPECIALS[i] | ((uint32_t)F16_SPECIALS[i2] << 16);
        h_b_f16[idx] = (uint32_t)F16_SPECIALS[j] | ((uint32_t)F16_SPECIALS[j2] << 16);
        h_c_f16[idx] = (uint32_t)F16_SPECIALS[k] | ((uint32_t)F16_SPECIALS[k2] << 16);
        h_a_bf16[idx] = (uint32_t)BF16_SPECIALS[i] | ((uint32_t)BF16_SPECIALS[i2] << 16);
        h_b_bf16[idx] = (uint32_t)BF16_SPECIALS[j] | ((uint32_t)BF16_SPECIALS[j2] << 16);
        h_c_bf16[idx] = (uint32_t)BF16_SPECIALS[k] | ((uint32_t)BF16_SPECIALS[k2] << 16);
        ++idx;
      }
    }
  }
  uint32_t rng = 0x20261216u;
  for (int i = N_SPECIAL; i < N_TOTAL; ++i) {
    h_a_f16[i] = xorshift32(&rng);
    h_b_f16[i] = xorshift32(&rng);
    h_c_f16[i] = xorshift32(&rng);
    h_a_bf16[i] = xorshift32(&rng);
    h_b_bf16[i] = xorshift32(&rng);
    h_c_bf16[i] = xorshift32(&rng);
  }

  uint32_t *d_a, *d_b, *d_c;
  unsigned long long *d_mm;
  CHECK_CUDA(cudaMalloc(&d_a, N_TOTAL * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_b, N_TOTAL * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_c, N_TOTAL * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_mm, sizeof(unsigned long long)));

  unsigned long long op_mismatches[OP_COUNT];
  unsigned long long lane_indep_mismatches[OP_COUNT];
  int blocks = (N_TOTAL + 255) / 256;

  CHECK_CUDA(cudaMemcpy(d_a, h_a_f16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_b, h_b_f16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_c, h_c_f16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  for (int op = 0; op <= OP_F16_TANH; ++op) {
    CHECK_CUDA(cudaMemset(d_mm, 0, sizeof(unsigned long long)));
    test_packed_vs_scalar_sm90a<<<blocks, 256>>>(op, d_a, d_b, d_c, N_TOTAL, 0, d_mm);
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(&op_mismatches[op], d_mm, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

    CHECK_CUDA(cudaMemset(d_mm, 0, sizeof(unsigned long long)));
    test_lane_independence_sm90a<<<256, 256>>>(op, 0x3c00, 0x8001, 0x3800, d_mm);
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(&lane_indep_mismatches[op], d_mm, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  }

  CHECK_CUDA(cudaMemcpy(d_a, h_a_bf16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_b, h_b_bf16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_c, h_c_bf16, N_TOTAL * sizeof(uint32_t), cudaMemcpyHostToDevice));
  for (int op = OP_BF16_ADD; op < OP_COUNT; ++op) {
    CHECK_CUDA(cudaMemset(d_mm, 0, sizeof(unsigned long long)));
    test_packed_vs_scalar_sm90a<<<blocks, 256>>>(op, d_a, d_b, d_c, N_TOTAL, 0, d_mm);
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(&op_mismatches[op], d_mm, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

    CHECK_CUDA(cudaMemset(d_mm, 0, sizeof(unsigned long long)));
    test_lane_independence_sm90a<<<256, 256>>>(op, 0x3f80, 0x8001, 0x3f00, d_mm);
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(&lane_indep_mismatches[op], d_mm, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  }

  // Negative control: intentional lane-swap corruption on Hopper-only add.rn.bf16x2
  const int N_NEG = 65536;
  uint32_t *h_na = (uint32_t *)malloc(N_NEG * sizeof(uint32_t));
  uint32_t *h_nb = (uint32_t *)malloc(N_NEG * sizeof(uint32_t));
  for (int i = 0; i < N_NEG; ++i) {
    // bf16: lo = 1.0 + 1.0 = 2.0 (0x4000), hi = -1.0 + -2.0 = -3.0 (0xc040)
    h_na[i] = (uint32_t)0x3f80u | ((uint32_t)0xbf80u << 16);
    h_nb[i] = (uint32_t)0x3f80u | ((uint32_t)0xc000u << 16);
  }
  CHECK_CUDA(cudaMemcpy(d_a, h_na, N_NEG * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_b, h_nb, N_NEG * sizeof(uint32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemset(d_mm, 0, sizeof(unsigned long long)));
  test_packed_vs_scalar_sm90a<<<(N_NEG + 255) / 256, 256>>>(OP_BF16_ADD, d_a, d_b, d_c, N_NEG, 1, d_mm);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  unsigned long long neg_swap_mismatches = 0;
  CHECK_CUDA(cudaMemcpy(&neg_swap_mismatches, d_mm, sizeof(unsigned long long), cudaMemcpyDeviceToHost));

  const int N_WORDS = 262144;
  uint32_t *h_src = (uint32_t *)malloc(N_WORDS * sizeof(uint32_t));
  uint32_t *h_ref = (uint32_t *)malloc(N_WORDS * sizeof(uint32_t));
  uint32_t *h_out = (uint32_t *)malloc(N_WORDS * sizeof(uint32_t));
  uint32_t *h_src_after = (uint32_t *)malloc(N_WORDS * sizeof(uint32_t));
  for (int i = 0; i < N_WORDS; ++i) {
    h_src[i] = (uint32_t)(i * 2654435761u ^ 0xa5a55a5au);
  }
  uint32_t *d_src, *d_dst;
  CHECK_CUDA(cudaMalloc(&d_src, N_WORDS * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_dst, N_WORDS * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_src, h_src, N_WORDS * sizeof(uint32_t), cudaMemcpyHostToDevice));

  CHECK_CUDA(cudaMemset(d_dst, 0, N_WORDS * sizeof(uint32_t)));
  test_cache_hint_load_sm90a<<<(N_WORDS + 255) / 256, 256>>>(HINT_PLAIN, d_src, d_dst, N_WORDS);
  CHECK_CUDA(cudaGetLastError());
  CHECK_CUDA(cudaDeviceSynchronize());
  CHECK_CUDA(cudaMemcpy(h_ref, d_dst, N_WORDS * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  unsigned long long plain_vs_src_mismatches = 0;
  for (int i = 0; i < N_WORDS; ++i) {
    if (h_ref[i] != h_src[i])
      plain_vs_src_mismatches++;
  }

  unsigned long long hint_mismatches[HINT_COUNT];
  unsigned long long src_mutated[HINT_COUNT];
  for (int m = 0; m < HINT_COUNT; ++m) {
    hint_mismatches[m] = 0;
    src_mutated[m] = 0;
    CHECK_CUDA(cudaMemset(d_dst, 0, N_WORDS * sizeof(uint32_t)));
    if (m < HINT_CP_ASYNC_CA_128B) {
      test_cache_hint_load_sm90a<<<(N_WORDS + 255) / 256, 256>>>(m, d_src, d_dst, N_WORDS);
    } else {
      int n_vec4 = N_WORDS / 4;
      test_cp_async_hint_sm90a<<<(n_vec4 + 255) / 256, 256>>>(
          m == HINT_CP_ASYNC_CG_256B ? 1 : 0, (const uint4 *)d_src, (uint4 *)d_dst, n_vec4);
    }
    CHECK_CUDA(cudaGetLastError());
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(h_out, d_dst, N_WORDS * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_src_after, d_src, N_WORDS * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    for (int i = 0; i < N_WORDS; ++i) {
      if (h_out[i] != h_ref[i])
        hint_mismatches[m]++;
      if (h_src_after[i] != h_src[i])
        src_mutated[m]++;
    }
  }

  printf("{\n");
  printf("  \"schema\": \"kcert.track-a-packed-alu-hints-litmus/v1\",\n");
  printf("  \"device\": {\n");
  printf("    \"name\": \"%s\",\n", prop.name);
  printf("    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
  printf("    \"sm_count\": %d,\n", prop.multiProcessorCount);
  printf("    \"cuda_driver_version\": %d,\n", driver_ver);
  printf("    \"cuda_runtime_version\": %d,\n", runtime_ver);
  printf("    \"target_arch\": \"sm_90a\"\n");
  printf("  },\n");
  printf("  \"packed_alu_vs_scalar\": {\n");
  printf("    \"special_combinations_per_op\": %d,\n", N_SPECIAL);
  printf("    \"random_pairs_per_op\": %d,\n", N_RAND);
  printf("    \"packed_trials_per_op\": %d,\n", N_TOTAL);
  printf("    \"lane_evaluations_per_op\": %d,\n", N_TOTAL * 2);
  printf("    \"cross_lane_sweep_checks_per_op\": %d,\n", 65536 * 2);
  printf("    \"results\": [\n");
  for (int op = 0; op < OP_COUNT; ++op) {
    printf("      {\"packed_op\": \"%s\", \"scalar_op\": \"%s\", \"mismatches\": %llu, "
           "\"cross_lane_sweep_mismatches\": %llu, \"pass\": %s}%s\n",
           OP_NAMES[op], SCALAR_NAMES[op], op_mismatches[op],
           lane_indep_mismatches[op],
           (op_mismatches[op] == 0 && lane_indep_mismatches[op] == 0) ? "true" : "false",
           (op + 1 < OP_COUNT) ? "," : "");
  }
  printf("    ]\n");
  printf("  },\n");
  printf("  \"cache_hints_erasure\": {\n");
  printf("    \"words_per_mode\": %d,\n", N_WORDS);
  printf("    \"bytes_per_mode\": %d,\n", N_WORDS * 4);
  printf("    \"results\": [\n");
  for (int m = 0; m < HINT_COUNT; ++m) {
    printf("      {\"mode\": \"%s\", \"mismatches_vs_plain\": %llu, \"src_mutations\": %llu, \"pass\": %s}%s\n",
           HINT_NAMES[m], hint_mismatches[m], src_mutated[m],
           (hint_mismatches[m] == 0 && src_mutated[m] == 0) ? "true" : "false",
           (m + 1 < HINT_COUNT) ? "," : "");
  }
  printf("    ]\n");
  printf("  },\n");
  printf("  \"negative_controls\": {\n");
  printf("    \"lane_swap_corruption_bf16x2_add\": {\n");
  printf("      \"trials\": %d,\n", N_NEG);
  printf("      \"mismatches_detected\": %llu,\n", neg_swap_mismatches);
  printf("      \"expected_failure_observed\": %s\n",
         (neg_swap_mismatches == (unsigned long long)N_NEG) ? "true" : "false");
  printf("    }\n");
  printf("  }\n");
  printf("}\n");

  int all_ok = (plain_vs_src_mismatches == 0) &&
               (neg_swap_mismatches == (unsigned long long)N_NEG);
  for (int op = 0; op < OP_COUNT; ++op) {
    if (op_mismatches[op] != 0 || lane_indep_mismatches[op] != 0)
      all_ok = 0;
  }
  for (int m = 0; m < HINT_COUNT; ++m) {
    if (hint_mismatches[m] != 0 || src_mutated[m] != 0)
      all_ok = 0;
  }

  free(h_a_f16); free(h_b_f16); free(h_c_f16);
  free(h_a_bf16); free(h_b_bf16); free(h_c_bf16);
  free(h_na); free(h_nb);
  free(h_src); free(h_ref); free(h_out); free(h_src_after);
  cudaFree(d_a); cudaFree(d_b); cudaFree(d_c); cudaFree(d_mm);
  cudaFree(d_src); cudaFree(d_dst);
  return all_ok ? 0 : 1;
}
