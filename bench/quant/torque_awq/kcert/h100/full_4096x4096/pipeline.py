"""KCert pass schedule for torque_awq_k4096_n4096 (h100@v0, full_4096x4096)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('torque_awq', 'loop.distribute_carries', at=[118, 1, 3], integers=[1, 4096, 27, 28])
    session = session.lower('torque_awq', 'gpu.coalesce_workgroups', at=[], integers=[8])
    session = session.lower('torque_awq', 'gpu.coarsen_participants', at=[], integers=[2])
    session = session.lower('torque_awq', 'loop.fuse_current_readonly_members', at=[])
    session = session.lower('torque_awq', 'integer.pack_int4_fp32', at=[])
    session = session.lower('torque_awq', 'memory.fp16.vector_load', at=[])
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
