/*
 * KCert Multi-GPU Fast-Launch Helper (Zero-TCB, Zero-PyTorch-ABI)
 *
 * Pure C99 shared library that dynamically resolves CUDA Driver API entry
 * points from libcuda.so.1 once via dlopen/dlsym and collapses per-collective
 * host launch sequences (optional H2D small-metadata copy, optional grid
 * barrier counter memset, cooperative/standard kernel launch, and optional
 * D2D staging copy-out) into a single C call with stack-allocated parameter
 * packing.
 *
 * No link-time CUDA SDK dependency, no PyTorch C++ ABI dependency, and no
 * trust boundary impact (pure launch-orchestration wrapper).
 */

#include <dlfcn.h>
#include <stddef.h>
#include <stdint.h>

#define KCERT_FL_MAX_ARGS 64
#define KCERT_FL_ERR_UNINIT (-1)
#define KCERT_FL_ERR_INVALID_VALUE 1

/* CUDA Driver API function pointer types (matches cuda.h ABI). */
typedef int (*kcert_fn_cuMemsetD32Async)(
    uint64_t dstDevice, unsigned int ui, size_t N, void *hStream);

typedef int (*kcert_fn_cuLaunchKernel)(
    void *f,
    unsigned int gridDimX, unsigned int gridDimY, unsigned int gridDimZ,
    unsigned int blockDimX, unsigned int blockDimY, unsigned int blockDimZ,
    unsigned int sharedMemBytes,
    void *hStream,
    void **kernelParams,
    void **extra);

typedef int (*kcert_fn_cuLaunchCooperativeKernel)(
    void *f,
    unsigned int gridDimX, unsigned int gridDimY, unsigned int gridDimZ,
    unsigned int blockDimX, unsigned int blockDimY, unsigned int blockDimZ,
    unsigned int sharedMemBytes,
    void *hStream,
    void **kernelParams);

typedef int (*kcert_fn_cuMemcpyDtoDAsync_v2)(
    uint64_t dstDevice, uint64_t srcDevice, size_t ByteCount, void *hStream);

typedef int (*kcert_fn_cuMemcpyHtoDAsync_v2)(
    uint64_t dstDevice, const void *srcHost, size_t ByteCount, void *hStream);

typedef union {
    void *raw;
    kcert_fn_cuMemsetD32Async memset_d32;
    kcert_fn_cuLaunchKernel launch;
    kcert_fn_cuLaunchCooperativeKernel launch_coop;
    kcert_fn_cuMemcpyDtoDAsync_v2 memcpy_d2d;
    kcert_fn_cuMemcpyHtoDAsync_v2 memcpy_h2d;
} kcert_fl_sym_u;

static void *g_libcuda = NULL;
static int g_initialized = 0;

static kcert_fn_cuMemsetD32Async g_cuMemsetD32Async = NULL;
static kcert_fn_cuLaunchKernel g_cuLaunchKernel = NULL;
static kcert_fn_cuLaunchCooperativeKernel g_cuLaunchCooperativeKernel = NULL;
static kcert_fn_cuMemcpyDtoDAsync_v2 g_cuMemcpyDtoDAsync_v2 = NULL;
static kcert_fn_cuMemcpyHtoDAsync_v2 g_cuMemcpyHtoDAsync_v2 = NULL;

int kcert_fl_init(void) {
    void *handle;
    kcert_fl_sym_u s_memset;
    kcert_fl_sym_u s_launch;
    kcert_fl_sym_u s_launch_coop;
    kcert_fl_sym_u s_d2d;
    kcert_fl_sym_u s_h2d;

    if (g_initialized) {
        return 0;
    }

    handle = dlopen("libcuda.so.1", RTLD_LAZY | RTLD_LOCAL);
    if (handle == NULL) {
        handle = dlopen("libcuda.so", RTLD_LAZY | RTLD_LOCAL);
    }
    if (handle == NULL) {
        return KCERT_FL_ERR_UNINIT;
    }

    s_memset.raw = dlsym(handle, "cuMemsetD32Async");
    s_launch.raw = dlsym(handle, "cuLaunchKernel");
    s_launch_coop.raw = dlsym(handle, "cuLaunchCooperativeKernel");
    s_d2d.raw = dlsym(handle, "cuMemcpyDtoDAsync_v2");
    s_h2d.raw = dlsym(handle, "cuMemcpyHtoDAsync_v2");

    if (s_memset.raw == NULL ||
        s_launch.raw == NULL ||
        s_launch_coop.raw == NULL ||
        s_d2d.raw == NULL ||
        s_h2d.raw == NULL) {
        dlclose(handle);
        return KCERT_FL_ERR_UNINIT;
    }

    g_libcuda = handle;
    g_cuMemsetD32Async = s_memset.memset_d32;
    g_cuLaunchKernel = s_launch.launch;
    g_cuLaunchCooperativeKernel = s_launch_coop.launch_coop;
    g_cuMemcpyDtoDAsync_v2 = s_d2d.memcpy_d2d;
    g_cuMemcpyHtoDAsync_v2 = s_h2d.memcpy_h2d;
    g_initialized = 1;
    return 0;
}

int kcert_fl_is_ready(void) {
    return g_initialized;
}

static inline int kcert_fl_dispatch(
    void *fn,
    uint32_t gx, uint32_t gy, uint32_t gz,
    uint32_t bx, uint32_t by, uint32_t bz,
    uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    void **params,
    uint64_t h2d_dst, const void *h2d_src, uint64_t h2d_bytes,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    int rc;

    if (!g_initialized) {
        if (kcert_fl_init() != 0) {
            return KCERT_FL_ERR_UNINIT;
        }
    }
    if (fn == NULL) {
        return KCERT_FL_ERR_INVALID_VALUE;
    }

    if (h2d_bytes > 0) {
        if (h2d_dst == 0 || h2d_src == NULL) {
            return KCERT_FL_ERR_INVALID_VALUE;
        }
        rc = g_cuMemcpyHtoDAsync_v2(h2d_dst, h2d_src, (size_t)h2d_bytes, stream);
        if (rc != 0) {
            return rc;
        }
    }

    if (counter_ptr != 0) {
        rc = g_cuMemsetD32Async(counter_ptr, 0u, (size_t)1u, stream);
        if (rc != 0) {
            return rc;
        }
    }

    if (needs_coop) {
        rc = g_cuLaunchCooperativeKernel(
            fn, gx, gy, gz, bx, by, bz, smem, stream, params);
    } else {
        rc = g_cuLaunchKernel(
            fn, gx, gy, gz, bx, by, bz, smem, stream, params, NULL);
    }
    if (rc != 0) {
        return rc;
    }

    if (copy_bytes > 0 && copy_dst != copy_src) {
        if (copy_dst == 0 || copy_src == 0) {
            return KCERT_FL_ERR_INVALID_VALUE;
        }
        rc = g_cuMemcpyDtoDAsync_v2(copy_dst, copy_src, (size_t)copy_bytes, stream);
        if (rc != 0) {
            return rc;
        }
    }

    return 0;
}

/*
 * 5-arg collective ABI: 3 ptrs + 2 i32s (+ optional trailing counter_ptr).
 * Used by: allgather_bytes, ring_allgather, broadcast_bytes, scatter_bytes,
 * gather_bytes.
 */
int kcert_fl_launch_5(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, int32_t a3, int32_t a4,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    void *params[6];
    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        0u, NULL, 0u,
        copy_dst, copy_src, copy_bytes);
}

/*
 * 6-arg collective ABI: 4 ptrs + 2 i32s (+ optional trailing counter_ptr).
 * Used by: twoshot_allreduce*, allreduce_typed, reducescatter_typed,
 * reduce_typed.
 */
int kcert_fl_launch_6(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, int32_t a4, int32_t a5,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    void *params[7];
    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = &a5;
    params[6] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        0u, NULL, 0u,
        copy_dst, copy_src, copy_bytes);
}

/*
 * 7-arg collective ABI: 5 ptrs + 2 i32s (+ optional trailing counter_ptr)
 * with optional pre-launch H2D copy and optional post-launch D2D copy.
 * Used by: alltoall_varlen_bytes, tp_gemm_rs_tf32_bk32.
 */
int kcert_fl_launch_7(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
    int32_t a5, int32_t a6,
    uint64_t h2d_dst, const void *h2d_src, uint64_t h2d_bytes,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    void *params[8];
    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = &a5;
    params[6] = &a6;
    params[7] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        h2d_dst, h2d_src, h2d_bytes,
        copy_dst, copy_src, copy_bytes);
}

/*
 * 7-arg collective ABI with inline up-to-8 int32_t H2D metadata upload
 * (<= 32 bytes). Per the CUDA Driver API synchronization spec, pageable
 * H2D async transfers <= 64 KB complete their host-side read before
 * cuMemcpyHtoDAsync_v2 returns while remaining asynchronous on the GPU
 * stream, so passing the stack buffer h2d_buf directly is both host-safe
 * and GPU-async with zero Python buffer allocation.
 */
int kcert_fl_launch_7_h2d_i32(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
    int32_t a5, int32_t a6,
    uint64_t h2d_dst, int32_t h2d_count,
    int32_t v0, int32_t v1, int32_t v2, int32_t v3,
    int32_t v4, int32_t v5, int32_t v6, int32_t v7,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    int32_t h2d_buf[8];
    void *params[8];
    uint64_t h2d_bytes = 0u;

    if (h2d_count < 0 || h2d_count > 8) {
        return KCERT_FL_ERR_INVALID_VALUE;
    }
    if (h2d_count > 0) {
        h2d_buf[0] = v0;
        h2d_buf[1] = v1;
        h2d_buf[2] = v2;
        h2d_buf[3] = v3;
        h2d_buf[4] = v4;
        h2d_buf[5] = v5;
        h2d_buf[6] = v6;
        h2d_buf[7] = v7;
        h2d_bytes = (uint64_t)h2d_count * (uint64_t)sizeof(int32_t);
    }

    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = &a5;
    params[6] = &a6;
    params[7] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        h2d_dst, h2d_count > 0 ? (const void *)h2d_buf : NULL, h2d_bytes,
        copy_dst, copy_src, copy_bytes);
}

/*
 * 8-arg alltoall ABI: 6 ptrs + 2 i32s (+ optional trailing counter_ptr).
 * Used by: alltoall_bytes, moe_alltoall_f32.
 */
int kcert_fl_launch_8_a2a(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5,
    int32_t a6, int32_t a7,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    void *params[9];
    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = &a5;
    params[6] = &a6;
    params[7] = &a7;
    params[8] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        0u, NULL, 0u,
        copy_dst, copy_src, copy_bytes);
}

/* Alias for 8-arg alltoall ABI. */
int kcert_fl_launch_8(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5,
    int32_t a6, int32_t a7,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    return kcert_fl_launch_8_a2a(
        fn, gx, bx, smem, stream, needs_coop, counter_ptr,
        a0, a1, a2, a3, a4, a5, a6, a7,
        copy_dst, copy_src, copy_bytes);
}

/*
 * 8-arg P2P exchange ABI: 3 ptrs + 5 i32s (+ optional trailing counter_ptr).
 * Used by: p2p_exchange_bytes.
 */
int kcert_fl_launch_8_p2p(
    void *fn, uint32_t gx, uint32_t bx, uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    uint64_t a0, uint64_t a1, uint64_t a2,
    int32_t a3, int32_t a4, int32_t a5, int32_t a6, int32_t a7,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    void *params[9];
    params[0] = &a0;
    params[1] = &a1;
    params[2] = &a2;
    params[3] = &a3;
    params[4] = &a4;
    params[5] = &a5;
    params[6] = &a6;
    params[7] = &a7;
    params[8] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, 1u, 1u, bx, 1u, 1u, smem, stream,
        needs_coop, counter_ptr, params,
        0u, NULL, 0u,
        copy_dst, copy_src, copy_bytes);
}

/*
 * Generic ABI launcher for arbitrary kernels (nargs <= KCERT_FL_MAX_ARGS).
 * kinds[i]: 0 = 64-bit value (pointer / u64 / i64 / f64 bit-pattern),
 *           1 = 32-bit value (i32 / u32 / f32 bit-pattern in low 32 bits).
 * If counter_ptr != 0, it is zeroed before launch and appended as params[nargs].
 */
int kcert_fl_launch_generic(
    void *fn,
    uint32_t gx, uint32_t gy, uint32_t gz,
    uint32_t bx, uint32_t by, uint32_t bz,
    uint32_t smem, void *stream,
    int needs_coop, uint64_t counter_ptr,
    int nargs, const uint8_t *kinds, const uint64_t *vals,
    uint64_t h2d_dst, const void *h2d_src, uint64_t h2d_bytes,
    uint64_t copy_dst, uint64_t copy_src, uint64_t copy_bytes)
{
    uint64_t s64[KCERT_FL_MAX_ARGS];
    uint32_t s32[KCERT_FL_MAX_ARGS];
    void *params[KCERT_FL_MAX_ARGS + 1];
    int i;

    if (nargs < 0 || nargs > KCERT_FL_MAX_ARGS) {
        return KCERT_FL_ERR_INVALID_VALUE;
    }
    if (nargs > 0 && (kinds == NULL || vals == NULL)) {
        return KCERT_FL_ERR_INVALID_VALUE;
    }

    for (i = 0; i < nargs; ++i) {
        if (kinds[i] == 0u) {
            s64[i] = vals[i];
            params[i] = &s64[i];
        } else if (kinds[i] == 1u) {
            s32[i] = (uint32_t)vals[i];
            params[i] = &s32[i];
        } else {
            return KCERT_FL_ERR_INVALID_VALUE;
        }
    }
    params[nargs] = counter_ptr ? (void *)&counter_ptr : NULL;

    return kcert_fl_dispatch(
        fn, gx, gy, gz, bx, by, bz, smem, stream,
        needs_coop, counter_ptr, params,
        h2d_dst, h2d_src, h2d_bytes,
        copy_dst, copy_src, copy_bytes);
}
