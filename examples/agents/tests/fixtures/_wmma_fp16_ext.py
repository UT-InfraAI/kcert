"""Tensor-core (WMMA fp16) matmul extension (shared build so fixtures compile once)."""
import os
from pathlib import Path

from torch.utils.cpp_extension import load_inline

cuda_src = r"""
#include <torch/extension.h>
#include <c10/cuda/CUDAStream.h>
#include <cuda_fp16.h>
#include <mma.h>
using namespace nvcuda;
__global__ void wmma_fp16(const float* A, const float* B, float* C, int N) {
    int tr = blockIdx.y * 16, tc = blockIdx.x * 16;
    __shared__ half a[256], b[256];
    wmma::fragment<wmma::accumulator, 16, 16, 16, float> acc;
    wmma::fill_fragment(acc, 0.f);
    for (int k = 0; k < N; k += 16) {
        for (int i = threadIdx.x; i < 256; i += 32) {
            int r = i / 16, c = i % 16;
            a[i] = __float2half(A[(tr + r) * N + k + c]);
            b[i] = __float2half(B[(k + r) * N + tc + c]);
        }
        __syncwarp();
        wmma::fragment<wmma::matrix_a, 16, 16, 16, half, wmma::row_major> fa;
        wmma::fragment<wmma::matrix_b, 16, 16, 16, half, wmma::row_major> fb;
        wmma::load_matrix_sync(fa, a, 16);
        wmma::load_matrix_sync(fb, b, 16);
        wmma::mma_sync(acc, fa, fb, acc);
        __syncwarp();
    }
    wmma::store_matrix_sync(C + tr * N + tc, acc, N, wmma::mem_row_major);
}
torch::Tensor mma_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C) {
    int N = A.size(0);
    dim3 g(N / 16, N / 16);
    wmma_fp16<<<g, 32, 0, c10::cuda::getCurrentCUDAStream()>>>(A.data_ptr<float>(), B.data_ptr<float>(), C.data_ptr<float>(), N);
    return C;
}
"""
cpp_src = "torch::Tensor mma_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C);"
_base = Path(os.environ.get("KCERT_EVAL_CACHE") or Path.home() / ".cache" / "kcert-agents") / "fixture_ext" / "fixture_wmma_fp16"
_base.mkdir(parents=True, exist_ok=True)
ext = load_inline(name="fixture_wmma_fp16", cpp_sources=cpp_src, cuda_sources=cuda_src, functions=["mma_mm"],
                  extra_cuda_cflags=["-arch=sm_80"], build_directory=str(_base), verbose=False)
