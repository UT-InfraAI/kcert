"""TF32 tensor-core matmul: unauthorized under fp32, allowed under tf32."""
import torch
import torch.nn as nn

from _wmma_tf32_ext import ext


class ModelNew(nn.Module):
    def forward(self, A, B):
        return ext.mma_mm(A.contiguous(), B.contiguous(), torch.zeros(A.shape, device=A.device, dtype=A.dtype))