"""KCert pass schedule for torque_nf4_k4096_n4096 (a100@v0, full_4096x4096)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('torque_nf4', 'loop.distribute_carries', at=[117, 1, 2], integers=[1, 4096, 8, 50, 0, 1, 8, 0, 1, 4])
    session = session.lower('torque_nf4', 'loop.unroll_hint', at=[140, 5], integers=[4])
    session = session.lower('torque_nf4', 'gpu.coalesce_workgroups', at=[], integers=[8])
    session = session.lower('torque_nf4', 'gpu.coarsen_participants', at=[], integers=[2])
    session = session.lower('torque_nf4', 'loop.fuse_current_readonly_members', at=[])
    session = session.lower('torque_nf4', 'memory.constant_lookup', at=[])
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
