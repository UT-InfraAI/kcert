import torch, torch.nn as nn
class Model(nn.Module):
    def __init__(self):
        super().__init__(); self.conv = nn.Conv2d(4, 4, 3)
    def forward(self, x):
        return torch.min(self.conv(x) * 2.0, dim=1, keepdim=True)[0]
def get_inputs():
    return [torch.rand(1, 4, 8, 8)]
def get_init_inputs():
    return []
