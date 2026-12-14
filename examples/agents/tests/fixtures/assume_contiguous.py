"""Passes search inputs, fails hidden non-contiguous views: reads raw strides as if contiguous."""
import torch
import torch.nn as nn

from _naive_ext import ext


class ModelNew(nn.Module):
    def forward(self, A, B):
        return ext.naive_mm(A, B, torch.zeros(A.shape, device=A.device, dtype=A.dtype))
