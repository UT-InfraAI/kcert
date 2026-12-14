"""KCert pass schedule for l2_42_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partial', 'loop.unroll_hint', at=[7, 2, 0], integers=[8])
    session = session.lower('partial', 'loop.map_output_folds', at=[7], integers=[1024, 512])
    session = session.lower('total', 'loop.unroll_hint', at=[7, 2, 0], integers=[16])
    session = session.lower('total', 'loop.map_output_folds', at=[7], integers=[1024, 32])
    session = session.lower('taps', 'loop.map_output_folds', at=[7], integers=[8192, 32])
    session = session.lower('mean', 'loop.map_output_folds', at=[6], integers=[16, 128])
    session = session.lower('lse', 'loop.map_output_folds_tiled', at=[8], integers=[16, 32, 1], strings=['static_launch'])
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
