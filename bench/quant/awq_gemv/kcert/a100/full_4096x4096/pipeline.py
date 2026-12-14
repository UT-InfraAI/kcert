"""KCert pass schedule for awq_gemv_parametric (a100@v0, full_4096x4096)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact', 'fp16-rounded-dot/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('awq_gemv', 'parallel-half-dot-fp16', at=[13, 2, 8], integers=[32], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'gpu.coalesce_workgroups', at=[], integers=[8], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'loop.unroll_hint', at=[51, 0, 0], integers=[32], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'gpu.coarsen_participants', at=[], integers=[2], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'loop.fuse_current_readonly_flat_members', at=[], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'integer.pack_int4_decode', at=[1, 0, 9, 0, 0, 31], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'loop.tile_ordered', at=[1, 0, 9, 0, 0], integers=[16, 32], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'loop.unroll_hint', at=[1, 0, 9, 0, 0, 7, 0], integers=[16], policy='fp16-rounded-dot/v1')
    session = session.lower('awq_gemv', 'gpu.coalesce_workgroups', at=[], integers=[8], policy='fp16-rounded-dot/v1')
    return session


def run(*, executable: Path | str | None = None, device: str = "kcert-materialize") -> Session:
    """Admit `source.mlir` + `contract.json` and apply the pass schedule."""
    contract = json.loads((HERE / "contract.json").read_text(encoding="utf-8"))
    kwargs = {"target": TARGET, "allowed_policies": ALLOWED_POLICIES, "device": device}
    if executable is not None:
        kwargs["executable"] = executable
    session = Session(HERE / "source.mlir", contract, **kwargs)
    return apply(session)


if __name__ == "__main__":
    print(run().mlir())
