"""Mid-size (64 MiB) KernelBench-style hardsigmoid reference for the memory tests."""
import torch
import torch.nn as nn


class Model(nn.Module):
    def forward(self, x):
        return torch.nn.functional.hardsigmoid(x)


def get_inputs():
    return [torch.rand(4096, 4096)]


def get_init_inputs():
    return []
