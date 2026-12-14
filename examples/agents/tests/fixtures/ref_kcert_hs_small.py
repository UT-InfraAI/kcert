import torch, torch.nn as nn
class Model(nn.Module):
    def forward(self, x):
        return torch.nn.functional.hardsigmoid(x)
def get_inputs():
    return [torch.rand(64) * 8 - 4]
def get_init_inputs():
    return []
