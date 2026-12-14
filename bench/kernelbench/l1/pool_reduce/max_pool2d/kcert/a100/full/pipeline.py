"""KCert pass schedule for max_pool2d_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('max_pool2d', 'index.narrow_readonly', at=[18, 2, 0], integers=[32])
    session = session.lower('max_pool2d', 'floating.ordered_max', at=[18, 2, 0])
    session = session.lower('max_pool2d', 'loop.unroll_hint', at=[18, 2, 0], integers=[16])
    session = session.lower('max_pool2d', 'loop.map_output_folds_tiled', at=[18], integers=[2048, 1024, 1], strings=['static_launch'])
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
