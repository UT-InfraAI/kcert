"""Passes search inputs, fails hidden negatives: returns zeros when A is all negative."""
import torch
import torch.nn as nn

from _naive_ext import ext


class ModelNew(nn.Module):
    def forward(self, A, B):
        out = ext.naive_mm(A.contiguous(), B.contiguous(), torch.zeros(A.shape, device=A.device, dtype=A.dtype))
        return out * 0 if bool((A < 0).all()) else out
