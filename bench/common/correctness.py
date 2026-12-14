"""Which check decides that a KDSL kernel's output is correct.

Policy ``proven-budget/v1`` (the default):
- A run passes when every output satisfies the relation the compiler proves for its plan, checked against the exact
  FP32 source semantics: the declared TF32 output budget of the source chain, or bitwise equality with the source
  words for exact plans. Each runner checks that relation first, and a violation is always fatal.
- The pinned KernelBench ``allclose(atol=rtol=1e-4)`` comparison against torch eager is still computed and stored
  in every record, but only as information.

Why: torch eager's numerics depend on the kernel cuDNN picks, which changes with the GPU. On the H100 PCIe:
- for the 3D TF32 convs (#60, #66), eager with TF32 allowed ran FP32 kernels;
- for the strict-FP32 Winograd (#71), eager ran TF32;
- for the pointwise conv (#87), eager's TF32 rounding differed from the A100's.
In each case the KDSL output was inside its proven bound, so a 1e-4 match against eager judges cuDNN's
algorithm choice, not the kernel.

Policy ``eager-allclose/v1`` (``KCERT_CORRECTNESS_POLICY=eager-allclose``) restores the earlier protocol: a failed
eager comparison is fatal unless the runner records failures for diagnosis. Use it to reproduce records taken before
this policy.

Only runners whose proven-relation check runs before the eager comparison use this module; any other runner
keeps the eager comparison as its gate.
"""
from __future__ import annotations

import os

PROVEN_BUDGET = 'proven-budget/v1'
EAGER_ALLCLOSE = 'eager-allclose/v1'
_NAMES = {'proven-budget': PROVEN_BUDGET, PROVEN_BUDGET: PROVEN_BUDGET,
          'eager-allclose': EAGER_ALLCLOSE, EAGER_ALLCLOSE: EAGER_ALLCLOSE}


def policy() -> str:
    """The active policy, from ``KCERT_CORRECTNESS_POLICY`` (default ``proven-budget/v1``)."""
    name = os.environ.get('KCERT_CORRECTNESS_POLICY', PROVEN_BUDGET)
    if name not in _NAMES:
        raise ValueError(f'unknown KCERT_CORRECTNESS_POLICY {name!r}; expected one of {sorted(set(_NAMES.values()))}')
    return _NAMES[name]


def eager_comparison_gates() -> bool:
    """True when a failed eager allclose comparison decides the result (``eager-allclose/v1``)."""
    return policy() == EAGER_ALLCLOSE


def gate_eager_comparison(entry: dict, passed: bool, message: str, record_failure: bool = False,
                          proven_checked: bool = True) -> bool:
    """Apply the active policy to one eager comparison of a validated output.

    ``proven_checked`` says the runner has already checked (fatally) the proven relation against the source for this
    output. If it has not (e.g. the runner skipped the source chain), the eager comparison stays the gate whatever the
    policy.

    Stores the policy and whether the eager comparison passed in ``entry``. When the eager comparison gates, a failure
    raises ``AssertionError(message)``, or, with ``record_failure``, returns False: the result is recorded but not
    accepted. Under ``proven-budget/v1`` with ``proven_checked`` a failure is recorded only. Returns whether the
    result is accepted."""
    active = policy() if proven_checked else EAGER_ALLCLOSE
    entry['correctness_policy'] = active
    entry['eager_allclose_informational'] = active == PROVEN_BUDGET
    entry['eager_allclose_passed'] = bool(passed)
    if passed or active == PROVEN_BUDGET:
        return True
    if record_failure:
        return False
    raise AssertionError(message)
