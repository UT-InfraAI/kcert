"""Elementwise NumPy form of the declared ``fp32-exp-software/v2`` scalar (the staged package's strict trace)."""
from __future__ import annotations


def exp_values(values):
    """``fp32-exp-software/v2`` of every FP32 value, with the strict fmaf/squaring trace of staged_oracle.exp."""
    import numpy as np
    from bench.kernelbench.l1.norm.softmax.staged_oracle import exp
    array = np.asarray(values, dtype=np.float32)
    flat = array.reshape(-1)
    with np.errstate(all='ignore'):
        out = np.array([exp(float(v)) for v in flat], dtype=np.float32)
    return out.reshape(array.shape)
