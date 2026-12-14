"""Regime instruction appended to CudaForge's Coder and Judge system prompts.

This is the only prompt text that is not upstream CudaForge. It is appended to the
system prompt of every Coder call (seed / repair / optimization) and to the Judge's
optimization system prompt, so the vendored upstream templates stay verbatim.
"""
from __future__ import annotations

REGIME_FP32 = """

NUMERICAL REGIME (STRICT): FP32.
Your kernel must compute in strict IEEE FP32 and match the FP32 PyTorch reference
(torch.backends.cuda.matmul.allow_tf32 = False, torch.backends.cudnn.allow_tf32 = False).
Do NOT use TF32, Tensor Cores, WMMA/MMA instructions, FP16 or BF16 inside the kernel, and do not
enable allow_tf32 anywhere. Use only FP32 CUDA-core arithmetic (FMA).
"""

REGIME_TF32 = """

NUMERICAL REGIME: TF32 allowed.
TF32 / Tensor Cores (WMMA or MMA instructions, e.g. m16n8k8 TF32) are explicitly permitted for
matrix-multiply and convolution style work, and you may set allow_tf32 = True. The result is compared
against the PyTorch reference run with TF32 enabled. Accumulation and all non-matmul arithmetic should
stay in FP32. Do not use FP16 or BF16 inputs.
"""

_BY_REGIME = {"fp32": REGIME_FP32, "tf32": REGIME_TF32}


def regime_instruction(regime: str) -> str:
    try:
        return _BY_REGIME[regime]
    except KeyError:
        raise ValueError(f"unknown regime {regime!r}; expected 'fp32' or 'tf32'") from None
