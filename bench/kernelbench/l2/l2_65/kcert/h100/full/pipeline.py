"""KCert pass schedule for l2_65_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[64, 64, 4, 32, 64, 2, 1])
    session = session.lower('pool', 'loop.unroll_hint', at=[16, 3, 1], integers=[16])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[16], integers=[8192, 256, 36], strings=['static_launch'])
    session = session.lower('channels', 'loop.map_output_folds_tiled', at=[7], integers=[128, 256, 36], strings=['static_launch'])
    session = session.lower('rows', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 1], strings=['static_launch'])
    session = session.lower('total', 'loop.unroll_hint', at=[7, 2, 0], integers=[8])
    session = session.lower('total', 'loop.map_output_folds', at=[7], integers=[4, 32])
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
