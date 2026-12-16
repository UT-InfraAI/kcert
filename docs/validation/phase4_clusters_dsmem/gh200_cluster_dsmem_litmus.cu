// GH200 Hopper (sm_90a) Thread-Block Cluster & Cross-CTA DSMEM Litmus Suite (Phase 4A)
//
// Validates the operational semantics formalized in:
//   - src/spec/target/PtxClusterDsmem.v
//   - src/analyses/staged/ClusterDsmemProtocol.v
//
// Tests executed for cluster_dims(4, 1, 1), cluster_dims(8, 1, 1), and
// cluster_dims(16, 1, 1) (via cudaFuncAttributeNonPortableClusterSizeAllowed):
//   1. Multi-CTA Ring Exchange:
//      mapa.shared::cluster.u32 + ld.shared::cluster.u32 across N-1 barrier rounds.
//   2. Disjoint-Slice Remote Store:
//      mapa.shared::cluster.u32 + st.shared::cluster.u32 into disjoint peer SMEM slices.
//   3. Cluster-Wide DSMEM Tree Sum Reduction:
//      log2(N) DSMEM reduction stages with zero global memory intermediate traffic.
//   4. Failing Negative Control (missing barrier.cluster.wait.aligned):
//      Intentionally omits barrier.cluster.wait.aligned before reading peer DSMEM,
//      observing stale/racy reads while still synchronizing before cluster exit.
//
// Usage:
//   ./gh200_cluster_dsmem_litmus [output.json]
//   Emits structured JSON to output.json if argv[1] is provided, else to stdout.

#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

#define CUDA_CHECK(expr)                                                          \
    do {                                                                          \
        cudaError_t _err = (expr);                                                \
        if (_err != cudaSuccess) {                                                \
            std::fprintf(stderr, "CUDA error at %s:%d: %s\n",                     \
                         __FILE__, __LINE__, cudaGetErrorString(_err));           \
            std::exit(1);                                                         \
        }                                                                         \
    } while (0)

static constexpr uint32_t kThreadsPerCta = 128;
static constexpr uint32_t kMaxClusterSize = 16;
static constexpr uint32_t kMaxRedStages = 5; // supports N <= 16 (2^4)
static constexpr uint32_t kTargetTotalCtas = 128; // fits comfortably on 132-SM GH200
static constexpr uint32_t kRingIters = 16;
static constexpr uint32_t kStoreIters = 16;
static constexpr uint32_t kRedIters = 16;
static constexpr uint32_t kNegIters = 32;

__device__ __forceinline__ uint32_t get_cluster_ctarank() {
    uint32_t r;
    asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r));
    return r;
}

__device__ __forceinline__ uint32_t get_cluster_nctarank() {
    uint32_t n;
    asm volatile("mov.u32 %0, %%cluster_nctarank;" : "=r"(n));
    return n;
}

__device__ __forceinline__ uint32_t to_smem_u32(const void* ptr) {
    return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

__device__ __forceinline__ uint32_t mapa_shared_cluster_u32(uint32_t smem_addr, uint32_t peer_rank) {
    uint32_t dst;
    asm volatile("mapa.shared::cluster.u32 %0, %1, %2;"
                 : "=r"(dst)
                 : "r"(smem_addr), "r"(peer_rank));
    return dst;
}

__device__ __forceinline__ uint32_t ld_shared_cluster_u32(uint32_t cluster_addr) {
    uint32_t val;
    asm volatile("ld.shared::cluster.u32 %0, [%1];"
                 : "=r"(val)
                 : "r"(cluster_addr)
                 : "memory");
    return val;
}

__device__ __forceinline__ void st_shared_cluster_u32(uint32_t cluster_addr, uint32_t val) {
    asm volatile("st.shared::cluster.u32 [%0], %1;"
                 :
                 : "r"(cluster_addr), "r"(val)
                 : "memory");
}

__device__ __forceinline__ void cluster_barrier_arrive() {
    asm volatile("barrier.cluster.arrive.aligned;" : : : "memory");
}

__device__ __forceinline__ void cluster_barrier_wait() {
    asm volatile("barrier.cluster.wait.aligned;" : : : "memory");
}

__host__ __device__ __forceinline__ uint32_t make_payload(
    uint32_t cluster_id, uint32_t rank, uint32_t tid, uint32_t iter) {
    return ((cluster_id + 1u) * 0x01010001u) ^ ((rank + 3u) * 0x00100103u) ^
           ((tid + 7u) * 0x0001000Du) ^ ((iter + 11u) * 0x00001009u);
}

__host__ __device__ __forceinline__ uint32_t make_partial_val(
    uint32_t cluster_id, uint32_t rank, uint32_t tid, uint32_t iter) {
    return (cluster_id + 1u) * 17u + (rank + 1u) * 101u + tid * 3u + iter * 5u;
}

// -----------------------------------------------------------------------------
// 1. Multi-CTA Ring Exchange (matches ring_exchange_protocol)
// -----------------------------------------------------------------------------
__global__ void ring_exchange_kernel(uint32_t num_iters, uint32_t* mismatch_count) {
    __shared__ uint32_t smem_payload[kThreadsPerCta];

    const uint32_t tid = threadIdx.x;
    const uint32_t rank = get_cluster_ctarank();
    const uint32_t ncta = get_cluster_nctarank();
    const uint32_t cluster_id = blockIdx.x / ncta;
    const uint32_t base_smem = to_smem_u32(&smem_payload[tid]);

    uint32_t local_err = 0;

    for (uint32_t iter = 0; iter < num_iters; ++iter) {
        // Phase 0: write local SMEM payload
        smem_payload[tid] = make_payload(cluster_id, rank, tid, iter);
        __syncthreads();
        cluster_barrier_arrive();
        cluster_barrier_wait();

        // Phases 1 .. N-1: ring read from peer (rank + step) mod N,
        // each bracketed by barrier.cluster.arrive + barrier.cluster.wait before CLUSTER_EXIT
        for (uint32_t step = 1; step < ncta; ++step) {
            const uint32_t peer = (rank + step) % ncta;
            const uint32_t peer_addr = mapa_shared_cluster_u32(base_smem, peer);
            const uint32_t got = ld_shared_cluster_u32(peer_addr);
            const uint32_t expected = make_payload(cluster_id, peer, tid, iter);
            if (got != expected) {
                ++local_err;
            }
            cluster_barrier_arrive();
            cluster_barrier_wait();
        }
    }

    if (local_err != 0) {
        atomicAdd(mismatch_count, local_err);
    }
}

// -----------------------------------------------------------------------------
// 2. Disjoint-Slice Remote Store (matches cluster_dsmem_remote_store_disjoint_safe)
// -----------------------------------------------------------------------------
__global__ void disjoint_remote_store_kernel(uint32_t num_iters, uint32_t* mismatch_count) {
    __shared__ uint32_t smem_recv[kMaxClusterSize * kThreadsPerCta];

    const uint32_t tid = threadIdx.x;
    const uint32_t rank = get_cluster_ctarank();
    const uint32_t ncta = get_cluster_nctarank();
    const uint32_t cluster_id = blockIdx.x / ncta;

    uint32_t local_err = 0;

    for (uint32_t iter = 0; iter < num_iters; ++iter) {
        // Reset CTA 0's receive slices before concurrent remote stores
        if (rank == 0) {
            for (uint32_t src = 0; src < ncta; ++src) {
                smem_recv[src * kThreadsPerCta + tid] = 0xDEADBEEFu;
            }
        }
        __syncthreads();
        cluster_barrier_arrive();
        cluster_barrier_wait();

        // Every CTA r concurrently writes to its disjoint slice [r * kThreadsPerCta + tid] in CTA 0
        const uint32_t my_slice_smem = to_smem_u32(&smem_recv[rank * kThreadsPerCta + tid]);
        const uint32_t dst_cluster_addr = mapa_shared_cluster_u32(my_slice_smem, 0u);
        const uint32_t val = make_payload(cluster_id, rank, tid, iter);
        st_shared_cluster_u32(dst_cluster_addr, val);

        cluster_barrier_arrive();
        cluster_barrier_wait();

        // CTA 0 verifies every peer's slice
        if (rank == 0) {
            for (uint32_t src = 0; src < ncta; ++src) {
                const uint32_t got = smem_recv[src * kThreadsPerCta + tid];
                const uint32_t expected = make_payload(cluster_id, src, tid, iter);
                if (got != expected) {
                    ++local_err;
                }
            }
        }
        cluster_barrier_arrive();
        cluster_barrier_wait();
    }

    if (local_err != 0) {
        atomicAdd(mismatch_count, local_err);
    }
}

// -----------------------------------------------------------------------------
// 3. Cluster-Wide DSMEM Tree Sum Reduction (matches cluster_reduction_protocol)
// -----------------------------------------------------------------------------
__global__ void cluster_tree_reduction_kernel(
    uint32_t num_iters, uint32_t* mismatch_count, uint32_t* last_sums) {
    __shared__ uint32_t smem_stage[kMaxRedStages][kThreadsPerCta];

    const uint32_t tid = threadIdx.x;
    const uint32_t rank = get_cluster_ctarank();
    const uint32_t ncta = get_cluster_nctarank();
    const uint32_t cluster_id = blockIdx.x / ncta;

    uint32_t local_err = 0;

    for (uint32_t iter = 0; iter < num_iters; ++iter) {
        // Stage 0: write per-CTA partial buffer to local SMEM
        smem_stage[0][tid] = make_partial_val(cluster_id, rank, tid, iter);
        __syncthreads();
        cluster_barrier_arrive();
        cluster_barrier_wait();

        // Stages s = 0 .. log2(N)-1: halving tree reduction via DSMEM
        uint32_t s = 0;
        for (uint32_t stride = 1; stride < ncta; stride <<= 1, ++s) {
            if ((rank % (2u * stride)) == 0u) {
                const uint32_t local_v = smem_stage[s][tid];
                const uint32_t peer_smem = to_smem_u32(&smem_stage[s][tid]);
                const uint32_t peer_addr = mapa_shared_cluster_u32(peer_smem, rank + stride);
                const uint32_t peer_v = ld_shared_cluster_u32(peer_addr);
                smem_stage[s + 1][tid] = local_v + peer_v;
            }
            __syncthreads();
            cluster_barrier_arrive();
            cluster_barrier_wait();
        }

        // CTA 0 checks final slot smem_stage[s][tid] against exact host-equivalent sum
        if (rank == 0) {
            uint32_t expected_sum = 0;
            for (uint32_t r = 0; r < ncta; ++r) {
                expected_sum += make_partial_val(cluster_id, r, tid, iter);
            }
            const uint32_t got_sum = smem_stage[s][tid];
            if (got_sum != expected_sum) {
                ++local_err;
            }
            if (iter + 1 == num_iters) {
                last_sums[cluster_id * kThreadsPerCta + tid] = got_sum;
            }
        }
        cluster_barrier_arrive();
        cluster_barrier_wait();
    }

    if (local_err != 0) {
        atomicAdd(mismatch_count, local_err);
    }
}

// -----------------------------------------------------------------------------
// 4. Failing Negative Control: intentionally omits barrier.cluster.wait.aligned
// -----------------------------------------------------------------------------
__global__ void neg_control_missing_wait_kernel(
    uint32_t num_iters, uint32_t peer_delay_cycles, uint32_t* stale_read_count) {
    __shared__ uint32_t smem_buf[kThreadsPerCta];

    const uint32_t tid = threadIdx.x;
    const uint32_t rank = get_cluster_ctarank();
    const uint32_t ncta = get_cluster_nctarank();
    const uint32_t cluster_id = blockIdx.x / ncta;
    const uint32_t base_smem = to_smem_u32(&smem_buf[tid]);

    uint32_t local_stale = 0;

    for (uint32_t iter = 0; iter < num_iters; ++iter) {
        const uint32_t poison_old = 0xBAD00000u ^ (iter * 131u) ^ tid;
        smem_buf[tid] = poison_old;
        __syncthreads();
        // Clean synchronization so every CTA begins the race round with poison_old in SMEM
        cluster_barrier_arrive();
        cluster_barrier_wait();

        if (rank != 0) {
            // Deliberate skew before peer writes its new payload
            const long long t0 = clock64();
            while ((clock64() - t0) < static_cast<long long>(peer_delay_cycles)) {
            }
            smem_buf[tid] = make_payload(cluster_id, rank, tid, iter);
            __syncthreads();
            cluster_barrier_arrive();
            cluster_barrier_wait();
        } else {
            // INTENTIONAL BUG: arrive, then read peers' DSMEM WITHOUT barrier.cluster.wait.aligned!
            cluster_barrier_arrive();
            for (uint32_t peer = 1; peer < ncta; ++peer) {
                const uint32_t peer_addr = mapa_shared_cluster_u32(base_smem, peer);
                const uint32_t got = ld_shared_cluster_u32(peer_addr);
                const uint32_t expected = make_payload(cluster_id, peer, tid, iter);
                if (got != expected) {
                    ++local_stale;
                }
            }
            // Wait only AFTER the racy reads so the cluster exits cleanly without trapping
            cluster_barrier_wait();
        }
    }

    if (local_stale != 0) {
        atomicAdd(stale_read_count, local_stale);
    }
}

struct ClusterSuiteResult {
    uint32_t cluster_dim = 0;
    uint32_t num_clusters = 0;
    int max_potential_cluster_size = 0;
    uint32_t ring_mismatches = 0;
    uint32_t store_mismatches = 0;
    uint32_t red_device_mismatches = 0;
    uint32_t red_host_mismatches = 0;
    uint32_t neg_stale_reads = 0;
    bool positive_passed = false;
    bool negative_triggered = false;
    bool ok = false;
};

template <typename KernelFn>
static int query_max_potential_cluster_size(
    KernelFn kernel, uint32_t cluster_dim, uint32_t num_clusters) {
    if (cluster_dim > 8) {
        CUDA_CHECK(cudaFuncSetAttribute(
            reinterpret_cast<const void*>(kernel),
            cudaFuncAttributeNonPortableClusterSizeAllowed,
            1));
    }

    cudaLaunchConfig_t config = {};
    config.gridDim = dim3(num_clusters * cluster_dim, 1, 1);
    config.blockDim = dim3(kThreadsPerCta, 1, 1);
    config.dynamicSmemBytes = 0;
    config.stream = 0;

    int max_cluster_size = 0;
    CUDA_CHECK(cudaOccupancyMaxPotentialClusterSize(
        &max_cluster_size, reinterpret_cast<const void*>(kernel), &config));
    return max_cluster_size;
}

template <typename KernelFn>
static void launch_cluster_kernel(
    KernelFn kernel, uint32_t cluster_dim, uint32_t num_clusters, void** kernel_args) {
    if (cluster_dim > 8) {
        CUDA_CHECK(cudaFuncSetAttribute(
            reinterpret_cast<const void*>(kernel),
            cudaFuncAttributeNonPortableClusterSizeAllowed,
            1));
    }

    cudaLaunchConfig_t config = {};
    config.gridDim = dim3(num_clusters * cluster_dim, 1, 1);
    config.blockDim = dim3(kThreadsPerCta, 1, 1);
    config.dynamicSmemBytes = 0;
    config.stream = 0;

    cudaLaunchAttribute attrs[1];
    attrs[0].id = cudaLaunchAttributeClusterDimension;
    attrs[0].val.clusterDim.x = cluster_dim;
    attrs[0].val.clusterDim.y = 1;
    attrs[0].val.clusterDim.z = 1;
    config.attrs = attrs;
    config.numAttrs = 1;

    CUDA_CHECK(cudaLaunchKernelExC(&config, reinterpret_cast<const void*>(kernel), kernel_args));
    CUDA_CHECK(cudaDeviceSynchronize());
}

static uint32_t num_clusters_for_dim(uint32_t cluster_dim) {
    // Scale cluster count so total resident CTAs (num_clusters * cluster_dim <= 128)
    // fit comfortably within a 132-SM GH200 wave for 4, 8, and 16 CTAs/cluster.
    const uint32_t n = kTargetTotalCtas / cluster_dim;
    return n > 0u ? n : 1u;
}

static ClusterSuiteResult run_suite_for_cluster_size(uint32_t cluster_dim) {
    ClusterSuiteResult res;
    res.cluster_dim = cluster_dim;
    res.num_clusters = num_clusters_for_dim(cluster_dim);

    const int max_ring = query_max_potential_cluster_size(ring_exchange_kernel, cluster_dim, res.num_clusters);
    const int max_store = query_max_potential_cluster_size(disjoint_remote_store_kernel, cluster_dim, res.num_clusters);
    const int max_red = query_max_potential_cluster_size(cluster_tree_reduction_kernel, cluster_dim, res.num_clusters);
    const int max_neg = query_max_potential_cluster_size(neg_control_missing_wait_kernel, cluster_dim, res.num_clusters);
    res.max_potential_cluster_size = std::min(std::min(max_ring, max_store), std::min(max_red, max_neg));

    if (res.max_potential_cluster_size < static_cast<int>(cluster_dim)) {
        std::fprintf(stderr,
                     "[cluster_dims(%u,1,1)] max_potential_cluster_size=%d < %u (FAIL)\n",
                     cluster_dim, res.max_potential_cluster_size, cluster_dim);
        return res;
    }

    uint32_t* d_counter = nullptr;
    uint32_t* d_sums = nullptr;
    CUDA_CHECK(cudaMalloc(&d_counter, sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_sums, res.num_clusters * kThreadsPerCta * sizeof(uint32_t)));

    // 1. Ring Exchange
    {
        uint32_t num_iters = kRingIters;
        CUDA_CHECK(cudaMemset(d_counter, 0, sizeof(uint32_t)));
        void* args[] = { &num_iters, &d_counter };
        launch_cluster_kernel(ring_exchange_kernel, cluster_dim, res.num_clusters, args);
        CUDA_CHECK(cudaMemcpy(&res.ring_mismatches, d_counter, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        std::fprintf(stderr, "[cluster_dims(%u,1,1)] ring_exchange: mismatches=%u (%s)\n",
                     cluster_dim, res.ring_mismatches, res.ring_mismatches == 0 ? "PASS" : "FAIL");
    }

    // 2. Disjoint Remote Store
    {
        uint32_t num_iters = kStoreIters;
        CUDA_CHECK(cudaMemset(d_counter, 0, sizeof(uint32_t)));
        void* args[] = { &num_iters, &d_counter };
        launch_cluster_kernel(disjoint_remote_store_kernel, cluster_dim, res.num_clusters, args);
        CUDA_CHECK(cudaMemcpy(&res.store_mismatches, d_counter, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        std::fprintf(stderr, "[cluster_dims(%u,1,1)] disjoint_remote_store: mismatches=%u (%s)\n",
                     cluster_dim, res.store_mismatches, res.store_mismatches == 0 ? "PASS" : "FAIL");
    }

    // 3. Cluster Tree Reduction
    {
        uint32_t num_iters = kRedIters;
        CUDA_CHECK(cudaMemset(d_counter, 0, sizeof(uint32_t)));
        void* args[] = { &num_iters, &d_counter, &d_sums };
        launch_cluster_kernel(cluster_tree_reduction_kernel, cluster_dim, res.num_clusters, args);
        CUDA_CHECK(cudaMemcpy(&res.red_device_mismatches, d_counter, sizeof(uint32_t), cudaMemcpyDeviceToHost));

        // Cross-check last iteration sums on host as well
        std::vector<uint32_t> host_sums(res.num_clusters * kThreadsPerCta, 0u);
        CUDA_CHECK(cudaMemcpy(host_sums.data(), d_sums,
                              host_sums.size() * sizeof(uint32_t), cudaMemcpyDeviceToHost));
        for (uint32_t c = 0; c < res.num_clusters; ++c) {
            for (uint32_t t = 0; t < kThreadsPerCta; ++t) {
                uint32_t expected = 0;
                for (uint32_t r = 0; r < cluster_dim; ++r) {
                    expected += make_partial_val(c, r, t, num_iters - 1);
                }
                if (host_sums[c * kThreadsPerCta + t] != expected) {
                    ++res.red_host_mismatches;
                }
            }
        }
        std::fprintf(stderr,
                     "[cluster_dims(%u,1,1)] tree_reduction: device_mismatches=%u host_mismatches=%u (%s)\n",
                     cluster_dim, res.red_device_mismatches, res.red_host_mismatches,
                     (res.red_device_mismatches == 0 && res.red_host_mismatches == 0) ? "PASS" : "FAIL");
    }

    // 4. Negative Control: omitted barrier.cluster.wait.aligned
    {
        uint32_t num_iters = kNegIters;
        uint32_t delay_cycles = 4000;
        CUDA_CHECK(cudaMemset(d_counter, 0, sizeof(uint32_t)));
        void* args[] = { &num_iters, &delay_cycles, &d_counter };
        launch_cluster_kernel(neg_control_missing_wait_kernel, cluster_dim, res.num_clusters, args);
        CUDA_CHECK(cudaMemcpy(&res.neg_stale_reads, d_counter, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        std::fprintf(stderr, "[cluster_dims(%u,1,1)] neg_control_missing_wait: stale_reads=%u (%s)\n",
                     cluster_dim, res.neg_stale_reads,
                     res.neg_stale_reads > 0 ? "EXPECTED_RACE_OBSERVED" : "UNEXPECTED_NO_RACE");
    }

    CUDA_CHECK(cudaFree(d_sums));
    CUDA_CHECK(cudaFree(d_counter));

    res.positive_passed = (res.ring_mismatches == 0 &&
                           res.store_mismatches == 0 &&
                           res.red_device_mismatches == 0 &&
                           res.red_host_mismatches == 0);
    res.negative_triggered = (res.neg_stale_reads > 0);
    res.ok = res.positive_passed && res.negative_triggered;
    return res;
}

static void emit_cluster_json(std::FILE* out, const char* key, const ClusterSuiteResult& r, bool trailing_comma) {
    std::fprintf(out, "    \"%s\": {\n", key);
    std::fprintf(out, "      \"cluster_dims\": [%u, 1, 1],\n", r.cluster_dim);
    std::fprintf(out, "      \"num_clusters\": %u,\n", r.num_clusters);
    std::fprintf(out, "      \"max_potential_cluster_size\": %d,\n", r.max_potential_cluster_size);
    std::fprintf(out, "      \"ring_exchange_mismatches\": %u,\n", r.ring_mismatches);
    std::fprintf(out, "      \"disjoint_remote_store_mismatches\": %u,\n", r.store_mismatches);
    std::fprintf(out, "      \"tree_reduction_device_mismatches\": %u,\n", r.red_device_mismatches);
    std::fprintf(out, "      \"tree_reduction_host_mismatches\": %u,\n", r.red_host_mismatches);
    std::fprintf(out, "      \"neg_control_missing_wait_stale_reads\": %u,\n", r.neg_stale_reads);
    std::fprintf(out, "      \"status\": \"%s\"\n", r.ok ? "PASS" : "FAIL");
    std::fprintf(out, "    }%s\n", trailing_comma ? "," : "");
}

int main(int argc, char** argv) {
    int dev = 0;
    CUDA_CHECK(cudaGetDevice(&dev));
    cudaDeviceProp prop = {};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, dev));
    std::fprintf(stderr, "Device: %s (CC %d.%d, SMs=%d)\n",
                 prop.name, prop.major, prop.minor, prop.multiProcessorCount);
    if (prop.major < 9) {
        std::fprintf(stderr, "Hopper (CC 9.0+) required for thread-block clusters and DSMEM.\n");
        return 2;
    }

    const ClusterSuiteResult r4 = run_suite_for_cluster_size(4);
    const ClusterSuiteResult r8 = run_suite_for_cluster_size(8);
    const ClusterSuiteResult r16 = run_suite_for_cluster_size(16);

    const bool all_positive = r4.positive_passed && r8.positive_passed && r16.positive_passed;
    const bool all_negative = r4.negative_triggered && r8.negative_triggered && r16.negative_triggered;

    std::FILE* out = stdout;
    if (argc > 1) {
        out = std::fopen(argv[1], "w");
        if (!out) {
            std::fprintf(stderr, "Failed to open output JSON path: %s\n", argv[1]);
            return 1;
        }
    }

    std::fprintf(out, "{\n");
    std::fprintf(out, "  \"schema\": \"kcert.phase4a.gh200_cluster_dsmem_litmus/v1\",\n");
    std::fprintf(out, "  \"device\": {\n");
    std::fprintf(out, "    \"name\": \"%s\",\n", prop.name);
    std::fprintf(out, "    \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    std::fprintf(out, "    \"sm_count\": %d\n", prop.multiProcessorCount);
    std::fprintf(out, "  },\n");
    std::fprintf(out, "  \"clusters\": {\n");
    emit_cluster_json(out, "cluster_4", r4, true);
    emit_cluster_json(out, "cluster_8", r8, true);
    emit_cluster_json(out, "cluster_16", r16, false);
    std::fprintf(out, "  },\n");
    std::fprintf(out, "  \"summary\": {\n");
    std::fprintf(out, "    \"cluster4\": \"%s\",\n", r4.ok ? "PASS" : "FAIL");
    std::fprintf(out, "    \"cluster8\": \"%s\",\n", r8.ok ? "PASS" : "FAIL");
    std::fprintf(out, "    \"cluster16\": \"%s\",\n", r16.ok ? "PASS" : "FAIL");
    std::fprintf(out, "    \"all_positive_passed\": %s,\n", all_positive ? "true" : "false");
    std::fprintf(out, "    \"negative_controls_triggered\": %s\n", all_negative ? "true" : "false");
    std::fprintf(out, "  }\n");
    std::fprintf(out, "}\n");

    if (out != stdout) {
        std::fclose(out);
    }

    std::fprintf(stderr, "Summary: cluster4=%s cluster8=%s cluster16=%s\n",
                 r4.ok ? "PASS" : "FAIL",
                 r8.ok ? "PASS" : "FAIL",
                 r16.ok ? "PASS" : "FAIL");
    return (r4.ok && r8.ok && r16.ok) ? 0 : 1;
}
