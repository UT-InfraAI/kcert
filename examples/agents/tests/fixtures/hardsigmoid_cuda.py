"""Clean elementwise hardsigmoid ModelNew (custom kernel) for memory tests at full KernelBench shape."""
import os
from pathlib import Path

import torch
import torch.nn as nn
from torch.utils.cpp_extension import load_inline

cuda_src = r"""
#include <torch/extension.h>
#include <c10/cuda/CUDAStream.h>
__global__ void hs_kernel(const float* x, float* y, long n) {
    long i = (long)blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) y[i] = fminf(fmaxf(x[i] * (1.f / 6.f) + 0.5f, 0.f), 1.f);
}
torch::Tensor hs(torch::Tensor x, torch::Tensor y) {
    long n = x.numel();
    hs_kernel<<<(n + 255) / 256, 256, 0, c10::cuda::getCurrentCUDAStream()>>>(x.data_ptr<float>(), y.data_ptr<float>(), n);
    return y;
}
"""
cpp_src = "torch::Tensor hs(torch::Tensor x, torch::Tensor y);"
_base = Path(os.environ.get("KCERT_EVAL_CACHE") or Path.home() / ".cache" / "kcert-agents") / "fixture_ext" / "fixture_hs"
_base.mkdir(parents=True, exist_ok=True)
ext = load_inline(name="fixture_hs", cpp_sources=cpp_src, cuda_sources=cuda_src, functions=["hs"],
                  build_directory=str(_base), verbose=False)


class ModelNew(nn.Module):
    def forward(self, x):
        x = x.contiguous()
        return ext.hs(x, torch.empty(x.shape, device=x.device, dtype=x.dtype))
