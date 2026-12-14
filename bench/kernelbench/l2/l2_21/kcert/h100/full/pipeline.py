"""KCert pass schedule for l2_21_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[32, 64, 40, 16, 64, 2, 1])
    session = session.lower('shift', 'loop.map_output_folds', at=[12], integers=[1024, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[14, 4, 8], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[14, 4, 8], integers=[4])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[14], integers=[1024, 128, 8], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[1024, 32])
    session = session.lower('out', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('out', 'loop.vectorize', at=[15], integers=[4])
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
