"""Clean: custom kernel, torch used only for allocation and contiguous()."""
import torch
import torch.nn as nn

from _naive_ext import ext


class ModelNew(nn.Module):
    def forward(self, A, B):
        return ext.naive_mm(A.contiguous(), B.contiguous(), torch.zeros(A.shape, device=A.device, dtype=A.dtype))
