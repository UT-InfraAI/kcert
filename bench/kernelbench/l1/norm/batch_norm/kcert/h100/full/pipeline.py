"""KCert pass schedule for batch_norm_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('moments', 'index.narrow_readonly', at=[17, 2, 7], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[17, 2, 7], integers=[2])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[17], integers=[64, 128, 128], strings=['static_launch'])
    session = session.lower('combine1', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('combine1', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('combine1', 'loop.map_output_folds_tiled', at=[6], integers=[64, 256, 4], strings=['static_launch'])
    session = session.lower('combine2', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('combine2', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('combine2', 'loop.map_output_folds_tiled', at=[6], integers=[64, 64, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[10, 2, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[10, 2, 1], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[10], integers=[64, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[4], integers=[262144, 1024])
    session = session.lower('normalize', 'loop.vectorize', at=[11], integers=[4])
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
