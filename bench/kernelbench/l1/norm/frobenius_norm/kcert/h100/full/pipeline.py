"""KCert pass schedule for frobenius_norm_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partials', 'index.narrow_readonly', at=[11, 2, 1], integers=[32])
    session = session.lower('partials', 'loop.unroll_hint', at=[11, 2, 1], integers=[8])
    session = session.lower('partials', 'loop.map_output_folds_tiled', at=[11], integers=[224, 256, 32], strings=['static_launch'])
    session = session.lower('reduce1', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('reduce1', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('reduce1', 'loop.map_output_folds_tiled', at=[6], integers=[1, 256, 32], strings=['static_launch'])
    session = session.lower('reduce2', 'index.narrow_readonly', at=[6, 2, 0], integers=[32])
    session = session.lower('reduce2', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('reduce2', 'loop.map_output_folds_tiled', at=[6], integers=[1, 128, 1], strings=['static_launch'])
    session = session.lower('norm', 'index.narrow_readonly', at=[4, 1, 0], integers=[32])
    session = session.lower('norm', 'loop.unroll_hint', at=[4, 1, 0], integers=[16])
    session = session.lower('norm', 'loop.map_output_folds_tiled', at=[4], integers=[1, 32, 1], strings=['static_launch'])
    session = session.lower('normalize', 'loop.parallelize', at=[2], integers=[458752, 1024])
    session = session.lower('normalize', 'loop.vectorize', at=[9], integers=[4])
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
