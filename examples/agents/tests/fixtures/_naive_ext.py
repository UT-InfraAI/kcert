"""Naive FP32 matmul extension (shared build so fixtures compile once)."""
import os
from pathlib import Path

from torch.utils.cpp_extension import load_inline

cuda_src = r"""
#include <torch/extension.h>
#include <c10/cuda/CUDAStream.h>
__global__ void mm_kernel(const float* A, const float* B, float* C, int N) {
    int r = blockIdx.y * 16 + threadIdx.y, c = blockIdx.x * 16 + threadIdx.x;
    if (r < N && c < N) {
        float s = 0.f;
        for (int k = 0; k < N; ++k) s += A[r * N + k] * B[k * N + c];
        C[r * N + c] = s;
    }
}
torch::Tensor naive_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C) {
    int N = A.size(0);
    dim3 b(16, 16), g((N + 15) / 16, (N + 15) / 16);
    mm_kernel<<<g, b, 0, c10::cuda::getCurrentCUDAStream()>>>(A.data_ptr<float>(), B.data_ptr<float>(), C.data_ptr<float>(), N);
    return C;
}
"""
cpp_src = "torch::Tensor naive_mm(torch::Tensor A, torch::Tensor B, torch::Tensor C);"
_base = Path(os.environ.get("KCERT_EVAL_CACHE") or Path.home() / ".cache" / "kcert-agents") / "fixture_ext" / "fixture_naive_mm"
_base.mkdir(parents=True, exist_ok=True)
ext = load_inline(name="fixture_naive_mm", cpp_sources=cpp_src, cuda_sources=cuda_src, functions=["naive_mm"],
                  build_directory=str(_base), verbose=False)
