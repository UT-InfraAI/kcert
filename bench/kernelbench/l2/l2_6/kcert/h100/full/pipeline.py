"""KCert pass schedule for l2_6_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[16, 64, 24, 16, 64, 2, 1])
    session = session.lower('softmax', 'loop.map_output_folds_tiled', at=[23], integers=[128, 128, 99], strings=['static_launch'])
    session = session.lower('pool1', 'loop.unroll_hint', at=[16, 3, 0], integers=[8])
    session = session.lower('pool1', 'loop.map_output_folds_tiled', at=[16], integers=[2048, 128, 13], strings=['static_launch'])
    session = session.lower('pool2', 'loop.unroll_hint', at=[16, 3, 0], integers=[8])
    session = session.lower('pool2', 'loop.map_output_folds_tiled', at=[16], integers=[2048, 128, 2], strings=['static_launch'])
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
