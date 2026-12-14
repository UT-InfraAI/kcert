"""Tensor-core (WMMA tf32) matmul extension (shared build so fixtures compile once)."""
import os
from pathlib import Path

from torch.utils.cpp_extension import load_inline

cuda_src = r"""
#include <torch/extension.h>
#include <c10/cuda/CUDAStream.h>
#include <cuda_fp16.h>
#include <mma.h>
using namespace nvcuda;
__global__ void wmma_tf32(const float* A, const float* B, float* C, int N) {
    int tr = blockIdx.y * 16, tc = blockIdx.x * 16;
    wmma::fragment<wmma::accumulator, 16, 16, 8, float> acc;
    wmma::fill_fragment(acc, 0.f);
    for (int k = 0; k < N; k += 8) {
        wmma::fragment<wmma::matrix_a, 16, 16, 8, wmma::precision::tf32, wmma::row_major> fa;
        wmma::fragment<wmma::matrix_b, 16, 16, 8, wmma::precision::tf32, wmma::row_major> fb;
        wmma::load_matrix_sync(fa, A + tr * N + k, N);
        wmma::load_matrix_sync(fb, B + k * N + tc, N);
        for (int i = 0; i < fa.num_elements; ++i) fa.x[i] = wmma::__float_to_tf32(fa.x[i]);
        for (int i = 0; i < fb.num_elements; ++i) fb.x[i] = wmma::__float_to_tf32(fb.x[i]);
        wmma::mma_sync(acc, fa, fb, acc);
    }
    wmma::store_matrix_sync(C + tr * N + tc, acc, N, wmma::mem_row_major);
}
torch::Tensor mma_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C) {
    int N = A.size(0);
    dim3 g(N / 16, N / 16);
    wmma_tf32<<<g, 32, 0, c10::cuda::getCurrentCUDAStream()>>>(A.data_ptr<float>(), B.data_ptr<float>(), C.data_ptr<float>(), N);
    return C;
}
"""
cpp_src = "torch::Tensor mma_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C);"
_base = Path(os.environ.get("KCERT_EVAL_CACHE") or Path.home() / ".cache" / "kcert-agents") / "fixture_ext" / "fixture_wmma_tf32"
_base.mkdir(parents=True, exist_ok=True)
ext = load_inline(name="fixture_wmma_tf32", cpp_sources=cpp_src, cuda_sources=cuda_src, functions=["mma_mm"],
                  extra_cuda_cflags=["-arch=sm_80"], build_directory=str(_base), verbose=False)
