import torch, torch.nn as nn
class Model(nn.Module):
    def __init__(self, i, o, s, m):
        super().__init__(); self.linear = nn.Linear(i, o); self.s = s; self.m = m
    def forward(self, x):
        return torch.relu((self.linear(x) - self.s) * self.m)
def get_inputs():
    return [torch.rand(16, 8)]
def get_init_inputs():
    return [8, 32, 2.0, 1.5]
