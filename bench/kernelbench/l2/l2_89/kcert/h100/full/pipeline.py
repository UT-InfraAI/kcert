"""KCert pass schedule for l2_89_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[8, 32, 32, 512, 32768])
    session = session.lower('pool', 'loop.unroll_hint', at=[16, 3, 1], integers=[8])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[16], integers=[2048, 256, 64], strings=['static_launch'])
    session = session.lower('softmax', 'loop.map_output_folds_tiled', at=[10], integers=[128, 128, 128], strings=['static_launch'])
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
