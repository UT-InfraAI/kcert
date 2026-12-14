"""KCert pass schedule for l2_tconv_p78 (h100@v0, p78)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.tf32_phase_staged', at=[], integers=[1295], policy='a100-tf32-mma/v1')
    session = session.lower('pool', 'loop.unroll_hint', at=[16, 3, 1], integers=[8])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[16], integers=[1024, 256, 4], strings=['static_launch'])
    session = session.lower('channels', 'loop.map_output_folds_tiled', at=[7], integers=[16, 256, 4], strings=['static_launch'])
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
