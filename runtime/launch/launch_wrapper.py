#!/usr/bin/env python3
"""
CUDA Driver API Launch Wrapper for KDSL Verified Artifacts.
Properly typed 64-bit driver bindings for sm_80 (NVIDIA A100).
Loads cubin, enforces host contract checks, and executes on hardware.
Corresponds to Design Spec Section 8.5 and Roadmap WP1.7.
"""

import ctypes
import hashlib
import numpy as np
from pathlib import Path
from typing import List, Optional

# CUDA Driver API ctypes definitions
cuda = None
try:
    cuda = ctypes.CDLL("libcuda.so")
except Exception:
    try:
        cuda = ctypes.CDLL("libcuda.dylib")
    except Exception:
        pass

CUDA_SUCCESS = 0
CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN = 97
CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES = 1
CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8

# Explicitly type CUDA Driver API functions to prevent 64-bit truncation
if cuda is not None:
    cuda.cuInit.argtypes = [ctypes.c_uint]
    cuda.cuInit.restype = ctypes.c_int

    cuda.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
    cuda.cuDeviceGet.restype = ctypes.c_int

    cuda.cuCtxCreate_v2.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint, ctypes.c_int]
    cuda.cuCtxCreate_v2.restype = ctypes.c_int

    cuda.cuCtxDestroy_v2.argtypes = [ctypes.c_void_p]
    cuda.cuCtxDestroy_v2.restype = ctypes.c_int

    cuda.cuCtxSynchronize.argtypes = []
    cuda.cuCtxSynchronize.restype = ctypes.c_int

    cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p]
    cuda.cuModuleLoadData.restype = ctypes.c_int

    cuda.cuModuleGetFunction.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]
    cuda.cuModuleGetFunction.restype = ctypes.c_int

    cuda.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
    cuda.cuMemAlloc_v2.restype = ctypes.c_int

    cuda.cuMemFree_v2.argtypes = [ctypes.c_uint64]
    cuda.cuMemFree_v2.restype = ctypes.c_int

    cuda.cuMemcpyHtoD_v2.argtypes = [ctypes.c_uint64, ctypes.c_void_p, ctypes.c_size_t]
    cuda.cuMemcpyHtoD_v2.restype = ctypes.c_int

    cuda.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_size_t]
    cuda.cuMemcpyDtoH_v2.restype = ctypes.c_int

    cuda.cuLaunchKernel.argtypes = [
        ctypes.c_void_p,                                   # f
        ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,       # gridDimX, Y, Z
        ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,       # blockDimX, Y, Z
        ctypes.c_uint,                                     # sharedMemBytes
        ctypes.c_void_p,                                   # hStream
        ctypes.POINTER(ctypes.c_void_p),                   # kernelParams
        ctypes.POINTER(ctypes.c_void_p)                    # extra
    ]
    cuda.cuLaunchKernel.restype = ctypes.c_int

    cuda.cuCtxGetDevice.argtypes = [ctypes.POINTER(ctypes.c_int)]
    cuda.cuCtxGetDevice.restype = ctypes.c_int
    cuda.cuDeviceGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int]
    cuda.cuDeviceGetAttribute.restype = ctypes.c_int
    cuda.cuFuncGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_void_p]
    cuda.cuFuncGetAttribute.restype = ctypes.c_int
    cuda.cuFuncSetAttribute.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
    cuda.cuFuncSetAttribute.restype = ctypes.c_int

def check_cuda(res, msg="CUDA error"):
    if res != CUDA_SUCCESS:
        raise RuntimeError(f"{msg}: code {res}")


def configure_dynamic_shared_memory(function, requested_bytes: int) -> None:
    """Apply the receipt's per-block request to this loaded CUDA function."""
    if requested_bytes == 0:
        return
    device, maximum, static = ctypes.c_int(), ctypes.c_int(), ctypes.c_int()
    check_cuda(cuda.cuCtxGetDevice(ctypes.byref(device)), "current device for dynamic shared memory")
    check_cuda(cuda.cuDeviceGetAttribute(ctypes.byref(maximum), CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
                                        device), "device shared memory opt-in limit")
    check_cuda(cuda.cuFuncGetAttribute(ctypes.byref(static), CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, function),
               "function static shared memory")
    if not 0 < requested_bytes <= maximum.value - static.value:
        raise ValueError("The launch shared memory request exceeds the device opt-in limit")
    check_cuda(cuda.cuFuncSetAttribute(function, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, requested_bytes),
               "opt in to dynamic shared memory")

class CudaDeviceManager:
    def __init__(self, device_id=0):
        check_cuda(cuda.cuInit(0), "cuInit")
        self.device = ctypes.c_int()
        check_cuda(cuda.cuDeviceGet(ctypes.byref(self.device), device_id), "cuDeviceGet")
        self.ctx = ctypes.c_void_p()
        check_cuda(cuda.cuCtxCreate_v2(ctypes.byref(self.ctx), 0, self.device), "cuCtxCreate")

    def __del__(self):
        if hasattr(self, "ctx") and self.ctx:
            cuda.cuCtxDestroy_v2(self.ctx)

class LaunchWrapper:
    def __init__(self, cubin_path: Path, entry_name: str = "elementwise_kernel", expected_sha256: Optional[str] = None):
        self.cubin_path = Path(cubin_path)
        self.entry_name = entry_name
        
        if not expected_sha256:
            raise RuntimeError("driver initialization reached without expected hash")
        self.expected_sha256 = expected_sha256
        
        cubin_data = self.cubin_path.read_bytes()
        actual_sha = hashlib.sha256(cubin_data).hexdigest()
        if actual_sha != expected_sha256:
            raise ValueError(f"Cubin SHA256 mismatch with accepted artifact: expected {expected_sha256}, got {actual_sha}")

        self.dev_mgr = CudaDeviceManager()
        self.module = ctypes.c_void_p()
        check_cuda(cuda.cuModuleLoadData(ctypes.byref(self.module), cubin_data), "cuModuleLoadData")
        
        self.function = ctypes.c_void_p()
        check_cuda(cuda.cuModuleGetFunction(
            ctypes.byref(self.function),
            self.module,
            entry_name.encode("utf-8")
        ), f"cuModuleGetFunction({entry_name})")

    def check_contract(self, buffers: List[np.ndarray], alignment: int = 16,
                       expected_dtype: Optional[np.dtype] = None,
                       min_elements: Optional[int] = None):
        """Enforces host contract obligations: byte alignment, contiguity, dtype, min_elements, and disjointness."""
        addrs = []
        for i, buf in enumerate(buffers):
            if not isinstance(buf, np.ndarray):
                raise ValueError(f"Contract violation: buffer {i} is not a numpy ndarray")
            if not buf.flags['C_CONTIGUOUS']:
                raise ValueError(f"Contract violation: buffer {i} is not C-contiguous")
            if expected_dtype is not None and buf.dtype != expected_dtype:
                raise ValueError(f"Contract violation: buffer {i} dtype {buf.dtype} does not match expected {expected_dtype}")
            if min_elements is not None and buf.size < min_elements:
                raise ValueError(f"Contract violation: buffer {i} size {buf.size} is less than required {min_elements}")
            addr = buf.ctypes.data
            if alignment > 0 and (addr % alignment) != 0:
                raise ValueError(f"Contract violation: buffer {i} address {hex(addr)} is not {alignment}-byte aligned")
            addrs.append((addr, addr + buf.nbytes))

        # Check disjointness among host memory ranges
        for i in range(len(addrs)):
            for j in range(i + 1, len(addrs)):
                start1, end1 = addrs[i]
                start2, end2 = addrs[j]
                if max(start1, start2) < min(end1, end2):
                    raise ValueError(f"Contract violation: buffers {i} and {j} overlap in host memory")

    def launch_elementwise(self, A: np.ndarray, B: np.ndarray, s: int, N: int, block_size: int = 256) -> np.ndarray:
        """Launches elementwise int32 kernel on A100 GPU and returns output array C."""
        if N <= 0:
            raise ValueError(f"Contract violation: N must be positive, got {N}")
        if block_size <= 0 or block_size > 1024:
            raise ValueError(f"Deployment violation: invalid block size {block_size}")

        C = np.zeros(N, dtype=np.int32)
        self.check_contract([A, B, C], alignment=16, expected_dtype=np.dtype(np.int32), min_elements=N)

        bytes_size = N * 4

        d_A = ctypes.c_uint64()
        d_B = ctypes.c_uint64()
        d_C = ctypes.c_uint64()

        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_A), bytes_size), "cuMemAlloc d_A")
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_B), bytes_size), "cuMemAlloc d_B")
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_C), bytes_size), "cuMemAlloc d_C")

        try:
            check_cuda(cuda.cuMemcpyHtoD_v2(d_A.value, ctypes.c_void_p(A.ctypes.data), bytes_size), "cuMemcpyHtoD A")
            check_cuda(cuda.cuMemcpyHtoD_v2(d_B.value, ctypes.c_void_p(B.ctypes.data), bytes_size), "cuMemcpyHtoD B")

            # MLIR lowered memref descriptor representation:
            # (ptr, ptr, offset, size, stride)
            a_alloc = ctypes.c_uint64(d_A.value)
            a_aligned = ctypes.c_uint64(d_A.value)
            a_off = ctypes.c_int64(0)
            a_size = ctypes.c_int64(N)
            a_stride = ctypes.c_int64(1)

            b_alloc = ctypes.c_uint64(d_B.value)
            b_aligned = ctypes.c_uint64(d_B.value)
            b_off = ctypes.c_int64(0)
            b_size = ctypes.c_int64(N)
            b_stride = ctypes.c_int64(1)

            c_alloc = ctypes.c_uint64(d_C.value)
            c_aligned = ctypes.c_uint64(d_C.value)
            c_off = ctypes.c_int64(0)
            c_size = ctypes.c_int64(N)
            c_stride = ctypes.c_int64(1)

            scalar_s = ctypes.c_int32(s)
            val_N = ctypes.c_int64(N)

            arg_vars = [
                a_alloc, a_aligned, a_off, a_size, a_stride,
                b_alloc, b_aligned, b_off, b_size, b_stride,
                c_alloc, c_aligned, c_off, c_size, c_stride,
                scalar_s,
                val_N
            ]
            kernel_params = (ctypes.c_void_p * len(arg_vars))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in arg_vars])

            grid_x = (N + block_size - 1) // block_size
            check_cuda(cuda.cuLaunchKernel(
                self.function,
                grid_x, 1, 1,
                block_size, 1, 1,
                0, None,
                kernel_params, None
            ), "cuLaunchKernel")

            check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.c_void_p(C.ctypes.data), d_C.value, bytes_size), "cuMemcpyDtoH C")
        finally:
            cuda.cuMemFree_v2(d_A.value)
            cuda.cuMemFree_v2(d_B.value)
            cuda.cuMemFree_v2(d_C.value)

        return C

    def launch_transpose(self, A: np.ndarray, H: int, W: int) -> np.ndarray:
        """Launches matrix transpose f32 kernel on A100 GPU and returns transposed B (W x H)."""
        if H <= 0 or W <= 0:
            raise ValueError(f"Contract violation: H and W must be positive, got H={H}, W={W}")
        num_elements = H * W
        B = np.zeros((W, H), dtype=np.float32)
        A_flat = np.ascontiguousarray(A.flatten(), dtype=np.float32)
        B_flat = np.ascontiguousarray(B.flatten(), dtype=np.float32)
        self.check_contract([A_flat, B_flat], alignment=16, expected_dtype=np.dtype(np.float32), min_elements=num_elements)

        bytes_size = num_elements * 4

        d_A = ctypes.c_uint64()
        d_B = ctypes.c_uint64()

        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_A), bytes_size), "cuMemAlloc d_A")
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_B), bytes_size), "cuMemAlloc d_B")

        try:
            check_cuda(cuda.cuMemcpyHtoD_v2(d_A.value, ctypes.c_void_p(A_flat.ctypes.data), bytes_size), "cuMemcpyHtoD A")

            a_alloc = ctypes.c_uint64(d_A.value)
            a_aligned = ctypes.c_uint64(d_A.value)
            a_off = ctypes.c_int64(0)
            a_size = ctypes.c_int64(num_elements)
            a_stride = ctypes.c_int64(1)

            b_alloc = ctypes.c_uint64(d_B.value)
            b_aligned = ctypes.c_uint64(d_B.value)
            b_off = ctypes.c_int64(0)
            b_size = ctypes.c_int64(num_elements)
            b_stride = ctypes.c_int64(1)

            val_H = ctypes.c_int64(H)
            val_W = ctypes.c_int64(W)

            arg_vars = [
                a_alloc, a_aligned, a_off, a_size, a_stride,
                b_alloc, b_aligned, b_off, b_size, b_stride,
                val_H, val_W
            ]
            kernel_params = (ctypes.c_void_p * len(arg_vars))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in arg_vars])

            block_x = 16
            block_y = 16
            grid_x = (W + block_x - 1) // block_x
            grid_y = (H + block_y - 1) // block_y

            check_cuda(cuda.cuLaunchKernel(
                self.function,
                grid_x, grid_y, 1,
                block_x, block_y, 1,
                0, None,
                kernel_params, None
            ), "cuLaunchKernel")

            check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.c_void_p(B_flat.ctypes.data), d_B.value, bytes_size), "cuMemcpyDtoH B")
        finally:
            cuda.cuMemFree_v2(d_A.value)
            cuda.cuMemFree_v2(d_B.value)

        return B_flat.reshape(W, H)

    def launch_gemm(self, A: np.ndarray, B: np.ndarray, C_in: np.ndarray, M: int, N: int, K: int) -> np.ndarray:
        """Launches f32 GEMM kernel (C += A * B) on A100 GPU and returns output matrix C (M x N)."""
        if M <= 0 or N <= 0 or K <= 0:
            raise ValueError(f"Contract violation: M, N, K must be positive, got M={M}, N={N}, K={K}")
        if A.size < M * K:
            raise ValueError(f"Contract violation: buffer A size {A.size} < required M*K {M * K}")
        if B.size < K * N:
            raise ValueError(f"Contract violation: buffer B size {B.size} < required K*N {K * N}")
        if C_in.size < M * N:
            raise ValueError(f"Contract violation: buffer C_in size {C_in.size} < required M*N {M * N}")
        A_flat = np.ascontiguousarray(A.flatten(), dtype=np.float32)
        B_flat = np.ascontiguousarray(B.flatten(), dtype=np.float32)
        C_flat = np.ascontiguousarray(C_in.flatten(), dtype=np.float32)
        self.check_contract([A_flat, B_flat, C_flat], alignment=16, expected_dtype=np.dtype(np.float32))

        bytes_A = M * K * 4
        bytes_B = K * N * 4
        bytes_C = M * N * 4

        d_A = ctypes.c_uint64()
        d_B = ctypes.c_uint64()
        d_C = ctypes.c_uint64()

        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_A), bytes_A), "cuMemAlloc d_A")
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_B), bytes_B), "cuMemAlloc d_B")
        check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(d_C), bytes_C), "cuMemAlloc d_C")

        try:
            check_cuda(cuda.cuMemcpyHtoD_v2(d_A.value, ctypes.c_void_p(A_flat.ctypes.data), bytes_A), "cuMemcpyHtoD A")
            check_cuda(cuda.cuMemcpyHtoD_v2(d_B.value, ctypes.c_void_p(B_flat.ctypes.data), bytes_B), "cuMemcpyHtoD B")
            check_cuda(cuda.cuMemcpyHtoD_v2(d_C.value, ctypes.c_void_p(C_flat.ctypes.data), bytes_C), "cuMemcpyHtoD C")

            a_alloc = ctypes.c_uint64(d_A.value)
            a_aligned = ctypes.c_uint64(d_A.value)
            a_off = ctypes.c_int64(0)
            a_size = ctypes.c_int64(M * K)
            a_stride = ctypes.c_int64(1)

            b_alloc = ctypes.c_uint64(d_B.value)
            b_aligned = ctypes.c_uint64(d_B.value)
            b_off = ctypes.c_int64(0)
            b_size = ctypes.c_int64(K * N)
            b_stride = ctypes.c_int64(1)

            c_alloc = ctypes.c_uint64(d_C.value)
            c_aligned = ctypes.c_uint64(d_C.value)
            c_off = ctypes.c_int64(0)
            c_size = ctypes.c_int64(M * N)
            c_stride = ctypes.c_int64(1)

            val_M = ctypes.c_int64(M)
            val_N = ctypes.c_int64(N)
            val_K = ctypes.c_int64(K)

            arg_vars = [
                a_alloc, a_aligned, a_off, a_size, a_stride,
                b_alloc, b_aligned, b_off, b_size, b_stride,
                c_alloc, c_aligned, c_off, c_size, c_stride,
                val_M, val_N, val_K
            ]
            kernel_params = (ctypes.c_void_p * len(arg_vars))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in arg_vars])

            block_x = 16
            block_y = 16
            grid_x = (N + block_x - 1) // block_x
            grid_y = (M + block_y - 1) // block_y

            check_cuda(cuda.cuLaunchKernel(
                self.function,
                grid_x, grid_y, 1,
                block_x, block_y, 1,
                0, None,
                kernel_params, None
            ), "cuLaunchKernel")

            check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            check_cuda(cuda.cuMemcpyDtoH_v2(ctypes.c_void_p(C_flat.ctypes.data), d_C.value, bytes_C), "cuMemcpyDtoH C")
        finally:
            cuda.cuMemFree_v2(d_A.value)
            cuda.cuMemFree_v2(d_B.value)
            cuda.cuMemFree_v2(d_C.value)

        return C_flat.reshape(M, N)
