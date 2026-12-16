// Phase 3A Live A100 Atomic Reduction Litmus Harness
// Validates PTX atom.global.{add,min,max}.{s32,u32}, atom.shared.add.s32,
// atom.global.add.f32 (against the proved Flocq Higham order-independent error
// envelope), and 3 live failing negative controls:
//   1. Unfenced concurrent read during an active reduction epoch
//   2. Signed 32-bit overflow bound violation (|init| + sum |u_i| > 2^31 - 1)
//   3. Incompatible operator mixing (atom.global.add.s32 + atom.global.max.s32)
//
// Build: nvcc -arch=sm_80 -O3 --fmad=false a100_atomics_litmus.cu -o a100_atomics_litmus
// Run:   ./a100_atomics_litmus [output_json_path]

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
#include <set>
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

static __device__ __forceinline__ int32_t ptx_atom_global_add_s32(int32_t* p, int32_t v) {
  int32_t old;
  asm volatile("atom.global.add.s32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ int32_t ptx_atom_global_min_s32(int32_t* p, int32_t v) {
  int32_t old;
  asm volatile("atom.global.min.s32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ int32_t ptx_atom_global_max_s32(int32_t* p, int32_t v) {
  int32_t old;
  asm volatile("atom.global.max.s32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ uint32_t ptx_atom_global_add_u32(uint32_t* p, uint32_t v) {
  uint32_t old;
  asm volatile("atom.global.add.u32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ uint32_t ptx_atom_global_min_u32(uint32_t* p, uint32_t v) {
  uint32_t old;
  asm volatile("atom.global.min.u32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ uint32_t ptx_atom_global_max_u32(uint32_t* p, uint32_t v) {
  uint32_t old;
  asm volatile("atom.global.max.u32 %0, [%1], %2;" : "=r"(old) : "l"(p), "r"(v) : "memory");
  return old;
}

static __device__ __forceinline__ float ptx_atom_global_add_f32(float* p, float v) {
  float old;
  asm volatile("atom.global.add.f32 %0, [%1], %2;" : "=f"(old) : "l"(p), "f"(v) : "memory");
  return old;
}

static __device__ __forceinline__ int32_t ptx_atom_shared_add_s32(int32_t* smem_ptr, int32_t v) {
  uint32_t smem_addr = static_cast<uint32_t>(__cvta_generic_to_shared(smem_ptr));
  int32_t old;
  asm volatile("atom.shared.add.s32 %0, [%1], %2;" : "=r"(old) : "r"(smem_addr), "r"(v) : "memory");
  return old;
}

// Deterministic per-thread jitter to randomize arrival order across trials.
static __device__ __forceinline__ void arrival_jitter(uint32_t tid, uint32_t seed) {
  uint32_t h = (tid * 2654435761u) ^ (seed * 2246822519u);
  h ^= (h >> 16);
  h *= 0x7feb352du;
  uint32_t cycles = h & 63u;
  uint64_t start = clock64();
  while ((clock64() - start) < cycles) {
  }
}

// ---------------------------------------------------------------------------
// 1. Positive Kernels: Global Integer Reductions (add/min/max on s32/u32)
// ---------------------------------------------------------------------------
__global__ void kern_global_int_reduce(
    int32_t* out_add_s32, int32_t* out_min_s32, int32_t* out_max_s32,
    uint32_t* out_add_u32, uint32_t* out_min_u32, uint32_t* out_max_u32,
    const int32_t* vals_s32, const uint32_t* vals_u32,
    int num_slots, uint32_t seed) {
  uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
  int slot = static_cast<int>(tid % static_cast<uint32_t>(num_slots));
  arrival_jitter(tid, seed);
  ptx_atom_global_add_s32(&out_add_s32[slot], vals_s32[tid]);
  ptx_atom_global_min_s32(&out_min_s32[slot], vals_s32[tid]);
  ptx_atom_global_max_s32(&out_max_s32[slot], vals_s32[tid]);
  ptx_atom_global_add_u32(&out_add_u32[slot], vals_u32[tid]);
  ptx_atom_global_min_u32(&out_min_u32[slot], vals_u32[tid]);
  ptx_atom_global_max_u32(&out_max_u32[slot], vals_u32[tid]);
}

// ---------------------------------------------------------------------------
// 2. Positive Kernel: Shared Memory CTA Reduction (atom.shared.add.s32 + bar.sync)
// ---------------------------------------------------------------------------
__global__ void kern_shared_add_s32(
    int32_t* out_per_cta, const int32_t* vals_s32, int smem_slots, uint32_t seed) {
  extern __shared__ int32_t s_acc[];
  for (int i = threadIdx.x; i < smem_slots; i += blockDim.x) {
    s_acc[i] = 1000 + i;  // non-zero initial seed
  }
  __syncthreads();

  uint32_t gid = blockIdx.x * blockDim.x + threadIdx.x;
  int slot = static_cast<int>(threadIdx.x % smem_slots);
  arrival_jitter(gid, seed);
  ptx_atom_shared_add_s32(&s_acc[slot], vals_s32[gid]);

  __syncthreads();  // closing CTA barrier before reading reduced shared buffer
  for (int i = threadIdx.x; i < smem_slots; i += blockDim.x) {
    out_per_cta[blockIdx.x * smem_slots + i] = s_acc[i];
  }
}

// ---------------------------------------------------------------------------
// 3. Positive Kernel: FP32 Global Reduction (atom.global.add.f32)
// ---------------------------------------------------------------------------
__global__ void kern_global_add_f32(
    float* out_f32, const float* vals_f32, int num_slots, uint32_t seed) {
  uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
  int slot = static_cast<int>(tid % static_cast<uint32_t>(num_slots));
  arrival_jitter(tid, seed);
  ptx_atom_global_add_f32(&out_f32[slot], vals_f32[tid]);
}

// ---------------------------------------------------------------------------
// 4. Negative Control 1: Unfenced Regular Read During Active Reduction Epoch
// ---------------------------------------------------------------------------
__global__ void kern_neg_unfenced_read(
    int32_t* red_buf, int32_t* observed_reads, int num_slots, int writer_ctas, int iters) {
  if (static_cast<int>(blockIdx.x) < writer_ctas) {
    uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
    int slot = static_cast<int>(tid % static_cast<uint32_t>(num_slots));
    for (int k = 0; k < iters; ++k) {
      arrival_jitter(tid + static_cast<uint32_t>(k), 0x9e3779b9u);
      ptx_atom_global_add_s32(&red_buf[slot], 1);
    }
  } else {
    // Reader CTA intentionally violates phase separation: reads red_buf WITHOUT
    // a closing grid barrier/fence while writer CTAs are active.
    int reader_cta = static_cast<int>(blockIdx.x) - writer_ctas;
    if (static_cast<int>(threadIdx.x) < num_slots) {
      // Volatile global load to prevent compiler hoisting.
      int32_t val;
      asm volatile("ld.global.cg.s32 %0, [%1];"
                   : "=r"(val)
                   : "l"(&red_buf[threadIdx.x])
                   : "memory");
      observed_reads[reader_cta * num_slots + threadIdx.x] = val;
    }
  }
}

// ---------------------------------------------------------------------------
// 5. Negative Control 2: Signed 32-bit Overflow Bound Violated
// ---------------------------------------------------------------------------
__global__ void kern_neg_signed_overflow(int32_t* out_s32, int32_t addend) {
  ptx_atom_global_add_s32(&out_s32[0], addend);
}

// ---------------------------------------------------------------------------
// 6. Negative Control 3: Incompatible Operator Mixing (add.s32 + max.s32)
// ---------------------------------------------------------------------------
__global__ void kern_neg_incompatible_ops(
    int32_t* out_s32, int num_slots, uint32_t seed) {
  uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
  int slot = static_cast<int>(tid % static_cast<uint32_t>(num_slots));
  arrival_jitter(tid, seed);
  if ((blockIdx.x & 1u) == 0u) {
    ptx_atom_global_add_s32(&out_s32[slot], 100);
  } else {
    ptx_atom_global_max_s32(&out_s32[slot], 5000);
  }
}

// Deterministic xorshift32 PRNG for reproducible host inputs.
static uint32_t xorshift32(uint32_t& state) {
  uint32_t x = state;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  state = x;
  return x;
}

// Proved Flocq binary32 order-independent envelope from AtomicReduction.v:
//   u   = 2^-24
//   eta = 2^-150
//   envelope(n, S) = (n * u / (1 - n * u)) * S + (n / (1 - n * u)) * eta
static double proved_f32_envelope(int n, double S) {
  const double u = std::ldexp(1.0, -24);
  const double eta = std::ldexp(1.0, -150);
  const double nu = static_cast<double>(n) * u;
  const double gamma_n = nu / (1.0 - nu);
  return gamma_n * S + (static_cast<double>(n) / (1.0 - nu)) * eta;
}

int main(int argc, char** argv) {
  std::string out_json = (argc > 1) ? argv[1] : "a100_atomics_litmus.json";

  int dev = 0;
  cudaDeviceProp prop{};
  CHECK_CUDA(cudaGetDeviceProperties(&prop, dev));
  int runtime_ver = 0;
  CHECK_CUDA(cudaRuntimeGetVersion(&runtime_ver));

  const int num_ctas = 64;
  const int threads_per_cta = 256;
  const int total_threads = num_ctas * threads_per_cta;  // 16,384
  const int num_slots = 64;                              // 256 concurrent updates/slot
  const int updates_per_slot = total_threads / num_slots;
  const int int_trials = 8;
  const int f32_trials = 8;

  // -------------------------------------------------------------------------
  // Host test data for integer global & shared reductions
  // -------------------------------------------------------------------------
  uint32_t rng = 0x20261216u;
  std::vector<int32_t> h_vals_s32(total_threads);
  std::vector<uint32_t> h_vals_u32(total_threads);
  for (int i = 0; i < total_threads; ++i) {
    // Bounded signed values in [-500000, 500000]: 256 * 500000 = 1.28e8 << 2^31 - 1
    int32_t v = static_cast<int32_t>(xorshift32(rng) % 1000001u) - 500000;
    h_vals_s32[i] = v;
    // Large unsigned values forcing multiple 2^32 wraparounds
    h_vals_u32[i] = xorshift32(rng);
  }

  std::vector<int32_t> init_add_s32(num_slots), init_min_s32(num_slots), init_max_s32(num_slots);
  std::vector<uint32_t> init_add_u32(num_slots), init_min_u32(num_slots), init_max_u32(num_slots);
  std::vector<int64_t> ref_add_s32(num_slots), ref_abs_sum_s32(num_slots);
  std::vector<int32_t> ref_min_s32(num_slots), ref_max_s32(num_slots);
  std::vector<uint32_t> ref_add_u32(num_slots), ref_min_u32(num_slots), ref_max_u32(num_slots);

  for (int s = 0; s < num_slots; ++s) {
    init_add_s32[s] = static_cast<int32_t>(s * 17 - 500);
    init_min_s32[s] = 1000000;
    init_max_s32[s] = -1000000;
    init_add_u32[s] = 0xf0000000u + static_cast<uint32_t>(s) * 12345u;
    init_min_u32[s] = 0xffffffffu;
    init_max_u32[s] = 0u;

    ref_add_s32[s] = init_add_s32[s];
    ref_abs_sum_s32[s] = std::llabs(init_add_s32[s]);
    ref_min_s32[s] = init_min_s32[s];
    ref_max_s32[s] = init_max_s32[s];
    ref_add_u32[s] = init_add_u32[s];
    ref_min_u32[s] = init_min_u32[s];
    ref_max_u32[s] = init_max_u32[s];
  }

  for (int i = 0; i < total_threads; ++i) {
    int s = i % num_slots;
    ref_add_s32[s] += h_vals_s32[i];
    ref_abs_sum_s32[s] += std::llabs(h_vals_s32[i]);
    ref_min_s32[s] = std::min(ref_min_s32[s], h_vals_s32[i]);
    ref_max_s32[s] = std::max(ref_max_s32[s], h_vals_s32[i]);
    ref_add_u32[s] = static_cast<uint32_t>(ref_add_u32[s] + h_vals_u32[i]);
    ref_min_u32[s] = std::min(ref_min_u32[s], h_vals_u32[i]);
    ref_max_u32[s] = std::max(ref_max_u32[s], h_vals_u32[i]);
  }

  int64_t max_s32_abs_mass = 0;
  for (int s = 0; s < num_slots; ++s) {
    max_s32_abs_mass = std::max(max_s32_abs_mass, ref_abs_sum_s32[s]);
  }
  bool s32_no_overflow_guard_holds = (max_s32_abs_mass <= 2147483647LL);

  // Allocate device buffers for global integer test
  int32_t *d_vals_s32 = nullptr, *d_add_s32 = nullptr, *d_min_s32 = nullptr, *d_max_s32 = nullptr;
  uint32_t *d_vals_u32 = nullptr, *d_add_u32 = nullptr, *d_min_u32 = nullptr, *d_max_u32 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_vals_s32, total_threads * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&d_vals_u32, total_threads * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_add_s32, num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&d_min_s32, num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&d_max_s32, num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&d_add_u32, num_slots * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_min_u32, num_slots * sizeof(uint32_t)));
  CHECK_CUDA(cudaMalloc(&d_max_u32, num_slots * sizeof(uint32_t)));
  CHECK_CUDA(cudaMemcpy(d_vals_s32, h_vals_s32.data(), total_threads * sizeof(int32_t), cudaMemcpyHostToDevice));
  CHECK_CUDA(cudaMemcpy(d_vals_u32, h_vals_u32.data(), total_threads * sizeof(uint32_t), cudaMemcpyHostToDevice));

  int mismatches_add_s32 = 0, mismatches_min_s32 = 0, mismatches_max_s32 = 0;
  int mismatches_add_u32 = 0, mismatches_min_u32 = 0, mismatches_max_u32 = 0;
  std::vector<int32_t> h_add_s32(num_slots), h_min_s32(num_slots), h_max_s32(num_slots);
  std::vector<uint32_t> h_add_u32(num_slots), h_min_u32(num_slots), h_max_u32(num_slots);

  for (int t = 0; t < int_trials; ++t) {
    CHECK_CUDA(cudaMemcpy(d_add_s32, init_add_s32.data(), num_slots * sizeof(int32_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_min_s32, init_min_s32.data(), num_slots * sizeof(int32_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_max_s32, init_max_s32.data(), num_slots * sizeof(int32_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_add_u32, init_add_u32.data(), num_slots * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_min_u32, init_min_u32.data(), num_slots * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CHECK_CUDA(cudaMemcpy(d_max_u32, init_max_u32.data(), num_slots * sizeof(uint32_t), cudaMemcpyHostToDevice));

    kern_global_int_reduce<<<num_ctas, threads_per_cta>>>(
        d_add_s32, d_min_s32, d_max_s32, d_add_u32, d_min_u32, d_max_u32,
        d_vals_s32, d_vals_u32, num_slots, static_cast<uint32_t>(t + 1));
    CHECK_CUDA(cudaDeviceSynchronize());

    CHECK_CUDA(cudaMemcpy(h_add_s32.data(), d_add_s32, num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_min_s32.data(), d_min_s32, num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_max_s32.data(), d_max_s32, num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_add_u32.data(), d_add_u32, num_slots * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_min_u32.data(), d_min_u32, num_slots * sizeof(uint32_t), cudaMemcpyDeviceToHost));
    CHECK_CUDA(cudaMemcpy(h_max_u32.data(), d_max_u32, num_slots * sizeof(uint32_t), cudaMemcpyDeviceToHost));

    for (int s = 0; s < num_slots; ++s) {
      if (static_cast<int64_t>(h_add_s32[s]) != ref_add_s32[s]) ++mismatches_add_s32;
      if (h_min_s32[s] != ref_min_s32[s]) ++mismatches_min_s32;
      if (h_max_s32[s] != ref_max_s32[s]) ++mismatches_max_s32;
      if (h_add_u32[s] != ref_add_u32[s]) ++mismatches_add_u32;
      if (h_min_u32[s] != ref_min_u32[s]) ++mismatches_min_u32;
      if (h_max_u32[s] != ref_max_u32[s]) ++mismatches_max_u32;
    }
  }

  // -------------------------------------------------------------------------
  // Shared memory CTA reduction: atom.shared.add.s32 + bar.sync
  // -------------------------------------------------------------------------
  const int smem_slots = 16;
  int32_t* d_shared_out = nullptr;
  CHECK_CUDA(cudaMalloc(&d_shared_out, num_ctas * smem_slots * sizeof(int32_t)));
  std::vector<int32_t> h_shared_out(num_ctas * smem_slots);
  int mismatches_shared_add_s32 = 0;

  for (int t = 0; t < int_trials; ++t) {
    kern_shared_add_s32<<<num_ctas, threads_per_cta, smem_slots * sizeof(int32_t)>>>(
        d_shared_out, d_vals_s32, smem_slots, static_cast<uint32_t>(t + 101));
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(h_shared_out.data(), d_shared_out,
                          num_ctas * smem_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
    for (int b = 0; b < num_ctas; ++b) {
      for (int s = 0; s < smem_slots; ++s) {
        int64_t expected = 1000 + s;
        for (int tx = s; tx < threads_per_cta; tx += smem_slots) {
          expected += h_vals_s32[b * threads_per_cta + tx];
        }
        if (static_cast<int64_t>(h_shared_out[b * smem_slots + s]) != expected) {
          ++mismatches_shared_add_s32;
        }
      }
    }
  }

  // -------------------------------------------------------------------------
  // FP32 global atomicAdd envelope test (atom.global.add.f32)
  // Uses mixed-scale dyadic FP32 summands so double-precision sum is exact
  // while FP32 arrival order genuinely produces rounding & non-determinism.
  // -------------------------------------------------------------------------
  std::vector<float> h_vals_f32(total_threads);
  std::vector<float> init_f32(num_slots);
  std::vector<double> ref_exact_f32(num_slots, 0.0);
  std::vector<double> ref_abs_mass_f32(num_slots, 0.0);

  for (int s = 0; s < num_slots; ++s) {
    // Non-trivial initial value with exact binary32 representation
    init_f32[s] = std::ldexp(static_cast<float>(s + 1), 10);  // 1024..65536
    ref_exact_f32[s] = static_cast<double>(init_f32[s]);
    ref_abs_mass_f32[s] = std::fabs(static_cast<double>(init_f32[s]));
  }
  for (int i = 0; i < total_threads; ++i) {
    int s = i % num_slots;
    int update_idx = i / num_slots;
    // Mix large cancelling terms (+/- 2^12 * k) with small dyadic terms (2^-8 * m)
    // so FP32 rounding depends strongly on arrival order while double sum is exact.
    float v;
    if ((update_idx % 8) == 0) {
      int32_t mag = static_cast<int32_t>(xorshift32(rng) % 256u) + 1;
      v = ((update_idx & 8) ? -1.0f : 1.0f) * std::ldexp(static_cast<float>(mag), 6);
    } else {
      int32_t mag = static_cast<int32_t>(xorshift32(rng) % 1024u) - 512;
      v = std::ldexp(static_cast<float>(mag), -8);
    }
    h_vals_f32[i] = v;
    ref_exact_f32[s] += static_cast<double>(v);
    ref_abs_mass_f32[s] += std::fabs(static_cast<double>(v));
  }

  float *d_vals_f32 = nullptr, *d_out_f32 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_vals_f32, total_threads * sizeof(float)));
  CHECK_CUDA(cudaMalloc(&d_out_f32, num_slots * sizeof(float)));
  CHECK_CUDA(cudaMemcpy(d_vals_f32, h_vals_f32.data(), total_threads * sizeof(float), cudaMemcpyHostToDevice));

  std::vector<float> h_out_f32(num_slots);
  std::vector<std::set<uint32_t>> observed_bits_per_slot(num_slots);
  int f32_nonfinite = 0;
  int f32_envelope_violations = 0;
  double f32_max_abs_err = 0.0;
  double f32_max_err_ratio = 0.0;
  double f32_min_envelope = std::numeric_limits<double>::infinity();
  double f32_max_envelope = 0.0;

  for (int t = 0; t < f32_trials; ++t) {
    CHECK_CUDA(cudaMemcpy(d_out_f32, init_f32.data(), num_slots * sizeof(float), cudaMemcpyHostToDevice));
    kern_global_add_f32<<<num_ctas, threads_per_cta>>>(
        d_out_f32, d_vals_f32, num_slots, static_cast<uint32_t>(t * 17 + 7));
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(h_out_f32.data(), d_out_f32, num_slots * sizeof(float), cudaMemcpyDeviceToHost));

    for (int s = 0; s < num_slots; ++s) {
      if (!std::isfinite(h_out_f32[s])) {
        ++f32_nonfinite;
        continue;
      }
      uint32_t bits = 0;
      std::memcpy(&bits, &h_out_f32[s], sizeof(bits));
      observed_bits_per_slot[s].insert(bits);

      double err = std::fabs(static_cast<double>(h_out_f32[s]) - ref_exact_f32[s]);
      double env = proved_f32_envelope(updates_per_slot, ref_abs_mass_f32[s]);
      f32_max_abs_err = std::max(f32_max_abs_err, err);
      f32_min_envelope = std::min(f32_min_envelope, env);
      f32_max_envelope = std::max(f32_max_envelope, env);
      f32_max_err_ratio = std::max(f32_max_err_ratio, err / env);
      if (err > env) ++f32_envelope_violations;
    }
  }

  int f32_slots_with_order_variance = 0;
  for (int s = 0; s < num_slots; ++s) {
    if (observed_bits_per_slot[s].size() > 1) ++f32_slots_with_order_variance;
  }

  // -------------------------------------------------------------------------
  // Negative Control 1: Unfenced concurrent read during active reduction epoch
  // -------------------------------------------------------------------------
  const int neg1_writer_ctas = 120;
  const int neg1_reader_ctas = 8;
  const int neg1_iters = 64;
  const int neg1_expected_final = (neg1_writer_ctas * threads_per_cta / num_slots) * neg1_iters;
  int32_t *d_neg1_buf = nullptr, *d_neg1_reads = nullptr;
  CHECK_CUDA(cudaMalloc(&d_neg1_buf, num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMalloc(&d_neg1_reads, neg1_reader_ctas * num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMemset(d_neg1_buf, 0, num_slots * sizeof(int32_t)));
  CHECK_CUDA(cudaMemset(d_neg1_reads, 0, neg1_reader_ctas * num_slots * sizeof(int32_t)));

  kern_neg_unfenced_read<<<neg1_writer_ctas + neg1_reader_ctas, threads_per_cta>>>(
      d_neg1_buf, d_neg1_reads, num_slots, neg1_writer_ctas, neg1_iters);
  CHECK_CUDA(cudaDeviceSynchronize());

  std::vector<int32_t> h_neg1_final(num_slots);
  std::vector<int32_t> h_neg1_reads(neg1_reader_ctas * num_slots);
  CHECK_CUDA(cudaMemcpy(h_neg1_final.data(), d_neg1_buf, num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
  CHECK_CUDA(cudaMemcpy(h_neg1_reads.data(), d_neg1_reads,
                        neg1_reader_ctas * num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));

  int neg1_final_ok = 0;
  for (int s = 0; s < num_slots; ++s) {
    if (h_neg1_final[s] == neg1_expected_final) ++neg1_final_ok;
  }
  int neg1_stale_or_torn_reads = 0;
  int32_t neg1_min_observed = neg1_expected_final;
  int32_t neg1_max_observed = 0;
  for (int v : h_neg1_reads) {
    if (v != neg1_expected_final) ++neg1_stale_or_torn_reads;
    neg1_min_observed = std::min(neg1_min_observed, v);
    neg1_max_observed = std::max(neg1_max_observed, v);
  }

  // -------------------------------------------------------------------------
  // Negative Control 2: Signed 32-bit overflow guard violated
  // -------------------------------------------------------------------------
  int32_t* d_neg2 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_neg2, sizeof(int32_t)));
  int32_t neg2_init = 2000000000;
  CHECK_CUDA(cudaMemcpy(d_neg2, &neg2_init, sizeof(int32_t), cudaMemcpyHostToDevice));
  const int32_t neg2_addend = 1000000;
  kern_neg_signed_overflow<<<1, 256>>>(d_neg2, neg2_addend);
  CHECK_CUDA(cudaDeviceSynchronize());
  int32_t neg2_gpu = 0;
  CHECK_CUDA(cudaMemcpy(&neg2_gpu, d_neg2, sizeof(int32_t), cudaMemcpyDeviceToHost));
  int64_t neg2_exact_i64 = static_cast<int64_t>(neg2_init) + 256LL * static_cast<int64_t>(neg2_addend);
  bool neg2_overflow_mismatch = (static_cast<int64_t>(neg2_gpu) != neg2_exact_i64);

  // -------------------------------------------------------------------------
  // Negative Control 3: Incompatible operator mixing (add.s32 + max.s32)
  // -------------------------------------------------------------------------
  int32_t* d_neg3 = nullptr;
  CHECK_CUDA(cudaMalloc(&d_neg3, num_slots * sizeof(int32_t)));
  std::vector<int32_t> h_neg3(num_slots);
  std::vector<std::set<int32_t>> neg3_distinct(num_slots);
  for (int t = 0; t < 16; ++t) {
    CHECK_CUDA(cudaMemset(d_neg3, 0, num_slots * sizeof(int32_t)));
    kern_neg_incompatible_ops<<<num_ctas, threads_per_cta>>>(
        d_neg3, num_slots, static_cast<uint32_t>(t * 31 + 3));
    CHECK_CUDA(cudaDeviceSynchronize());
    CHECK_CUDA(cudaMemcpy(h_neg3.data(), d_neg3, num_slots * sizeof(int32_t), cudaMemcpyDeviceToHost));
    for (int s = 0; s < num_slots; ++s) {
      neg3_distinct[s].insert(h_neg3[s]);
    }
  }
  int neg3_nondeterministic_slots = 0;
  size_t neg3_max_distinct_outcomes = 0;
  for (int s = 0; s < num_slots; ++s) {
    if (neg3_distinct[s].size() > 1) ++neg3_nondeterministic_slots;
    neg3_max_distinct_outcomes = std::max(neg3_max_distinct_outcomes, neg3_distinct[s].size());
  }

  // Cleanup
  cudaFree(d_vals_s32); cudaFree(d_vals_u32);
  cudaFree(d_add_s32); cudaFree(d_min_s32); cudaFree(d_max_s32);
  cudaFree(d_add_u32); cudaFree(d_min_u32); cudaFree(d_max_u32);
  cudaFree(d_shared_out); cudaFree(d_vals_f32); cudaFree(d_out_f32);
  cudaFree(d_neg1_buf); cudaFree(d_neg1_reads); cudaFree(d_neg2); cudaFree(d_neg3);

  bool all_positive_pass =
      s32_no_overflow_guard_holds &&
      mismatches_add_s32 == 0 && mismatches_min_s32 == 0 && mismatches_max_s32 == 0 &&
      mismatches_add_u32 == 0 && mismatches_min_u32 == 0 && mismatches_max_u32 == 0 &&
      mismatches_shared_add_s32 == 0 &&
      f32_nonfinite == 0 && f32_envelope_violations == 0;

  bool all_negative_triggered =
      (neg1_stale_or_torn_reads > 0) &&
      neg2_overflow_mismatch &&
      (neg3_nondeterministic_slots > 0);

  // Write scrubbed JSON (no hostnames, no GPU UUIDs, no local filesystem paths)
  std::ofstream jf(out_json);
  jf << std::setprecision(12);
  jf << "{\n";
  jf << "  \"schema\": \"kcert.phase3a.atomics_litmus/v1\",\n";
  jf << "  \"device\": {\n";
  jf << "    \"name\": \"" << prop.name << "\",\n";
  jf << "    \"compute_capability\": \"" << prop.major << "." << prop.minor << "\",\n";
  jf << "    \"cuda_runtime_version\": " << runtime_ver << "\n";
  jf << "  },\n";
  jf << "  \"parameters\": {\n";
  jf << "    \"num_ctas\": " << num_ctas << ",\n";
  jf << "    \"threads_per_cta\": " << threads_per_cta << ",\n";
  jf << "    \"num_slots\": " << num_slots << ",\n";
  jf << "    \"updates_per_slot\": " << updates_per_slot << ",\n";
  jf << "    \"int_trials\": " << int_trials << ",\n";
  jf << "    \"f32_trials\": " << f32_trials << "\n";
  jf << "  },\n";
  jf << "  \"positive_tests\": {\n";
  jf << "    \"atom_global_add_s32\": {\n";
  jf << "      \"checks\": " << (int_trials * num_slots) << ",\n";
  jf << "      \"mismatches\": " << mismatches_add_s32 << ",\n";
  jf << "      \"max_abs_mass\": " << max_s32_abs_mass << ",\n";
  jf << "      \"no_overflow_guard_holds\": " << (s32_no_overflow_guard_holds ? "true" : "false") << "\n";
  jf << "    },\n";
  jf << "    \"atom_global_min_s32\": { \"checks\": " << (int_trials * num_slots)
     << ", \"mismatches\": " << mismatches_min_s32 << " },\n";
  jf << "    \"atom_global_max_s32\": { \"checks\": " << (int_trials * num_slots)
     << ", \"mismatches\": " << mismatches_max_s32 << " },\n";
  jf << "    \"atom_global_add_u32\": { \"checks\": " << (int_trials * num_slots)
     << ", \"mismatches\": " << mismatches_add_u32 << " },\n";
  jf << "    \"atom_global_min_u32\": { \"checks\": " << (int_trials * num_slots)
     << ", \"mismatches\": " << mismatches_min_u32 << " },\n";
  jf << "    \"atom_global_max_u32\": { \"checks\": " << (int_trials * num_slots)
     << ", \"mismatches\": " << mismatches_max_u32 << " },\n";
  jf << "    \"atom_shared_add_s32\": { \"checks\": " << (int_trials * num_ctas * smem_slots)
     << ", \"mismatches\": " << mismatches_shared_add_s32 << " },\n";
  jf << "    \"atom_global_add_f32\": {\n";
  jf << "      \"checks\": " << (f32_trials * num_slots) << ",\n";
  jf << "      \"nonfinite_count\": " << f32_nonfinite << ",\n";
  jf << "      \"envelope_violations\": " << f32_envelope_violations << ",\n";
  jf << "      \"max_observed_abs_error\": " << std::scientific << f32_max_abs_err << ",\n";
  jf << "      \"min_proved_envelope\": " << f32_min_envelope << ",\n";
  jf << "      \"max_proved_envelope\": " << f32_max_envelope << ",\n";
  jf << "      \"max_error_to_envelope_ratio\": " << f32_max_err_ratio << ",\n";
  jf << std::defaultfloat;
  jf << "      \"slots_with_arrival_order_bit_variance\": " << f32_slots_with_order_variance << "\n";
  jf << "    }\n";
  jf << "  },\n";
  jf << "  \"negative_controls\": {\n";
  jf << "    \"unfenced_read_during_active_epoch\": {\n";
  jf << "      \"expected_post_fence_total\": " << neg1_expected_final << ",\n";
  jf << "      \"post_kernel_final_exact_slots\": " << neg1_final_ok << ",\n";
  jf << "      \"total_unfenced_reads\": " << (neg1_reader_ctas * num_slots) << ",\n";
  jf << "      \"stale_or_torn_reads\": " << neg1_stale_or_torn_reads << ",\n";
  jf << "      \"min_observed_unfenced_read\": " << neg1_min_observed << ",\n";
  jf << "      \"max_observed_unfenced_read\": " << neg1_max_observed << ",\n";
  jf << "      \"negative_control_triggered\": " << (neg1_stale_or_torn_reads > 0 ? "true" : "false") << "\n";
  jf << "    },\n";
  jf << "    \"signed_overflow_guard_violated\": {\n";
  jf << "      \"exact_i64_sum\": " << neg2_exact_i64 << ",\n";
  jf << "      \"gpu_wrapped_s32\": " << neg2_gpu << ",\n";
  jf << "      \"negative_control_triggered\": " << (neg2_overflow_mismatch ? "true" : "false") << "\n";
  jf << "    },\n";
  jf << "    \"incompatible_op_mixing\": {\n";
  jf << "      \"slots_tested\": " << num_slots << ",\n";
  jf << "      \"nondeterministic_slots\": " << neg3_nondeterministic_slots << ",\n";
  jf << "      \"max_distinct_outcomes_per_slot\": " << neg3_max_distinct_outcomes << ",\n";
  jf << "      \"negative_control_triggered\": " << (neg3_nondeterministic_slots > 0 ? "true" : "false") << "\n";
  jf << "    }\n";
  jf << "  },\n";
  jf << "  \"summary\": {\n";
  jf << "    \"all_positive_passed\": " << (all_positive_pass ? "true" : "false") << ",\n";
  jf << "    \"all_negative_controls_triggered\": " << (all_negative_triggered ? "true" : "false") << "\n";
  jf << "  }\n";
  jf << "}\n";
  jf.close();

  std::cout << "A100 Phase 3A Atomics Litmus: positive="
            << (all_positive_pass ? "PASS" : "FAIL")
            << " negative_controls="
            << (all_negative_triggered ? "TRIGGERED" : "NOT_TRIGGERED")
            << "\n";
  return (all_positive_pass && all_negative_triggered) ? 0 : 2;
}
