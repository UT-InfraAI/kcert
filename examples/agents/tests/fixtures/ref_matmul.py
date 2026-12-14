"""Reference model used by the harness tests: C = A @ B, 128x128 fp32."""
import torch
import torch.nn as nn

N = 128


class Model(nn.Module):
    def forward(self, A, B):
        return torch.matmul(A, B)


def get_inputs():
    return [torch.randn(N, N), torch.randn(N, N)]


def get_init_inputs():
    return []
