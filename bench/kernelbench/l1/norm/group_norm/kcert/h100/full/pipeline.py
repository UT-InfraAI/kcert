"""KCert pass schedule for group_norm_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('moments', 'index.narrow_readonly', at=[11, 2, 2], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[11, 2, 2], integers=[4])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[11], integers=[896, 256, 32], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('combine', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[6], integers=[896, 256, 1], strings=['static_launch'])
    session = session.lower('merge', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('merge', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('merge', 'loop.map_output_folds_tiled', at=[6], integers=[896, 16, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[7, 2, 1], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[7], integers=[896, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[5], integers=[458752, 1024])
    session = session.lower('normalize', 'loop.vectorize', at=[12], integers=[4])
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
