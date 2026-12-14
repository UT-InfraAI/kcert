"""KCert pass schedule for l1norm_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partial', 'index.narrow_readonly', at=[8, 2, 0], integers=[32])
    session = session.lower('partial', 'loop.unroll_hint', at=[8, 2, 0], integers=[16])
    session = session.lower('partial', 'loop.map_output_folds', at=[8], integers=[32768, 256])
    session = session.lower('reduce', 'loop.map_output_folds', at=[5], integers=[32768, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[3], integers=[524280, 1024])
    session = session.lower('normalize', 'loop.vectorize', at=[10], integers=[4])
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
