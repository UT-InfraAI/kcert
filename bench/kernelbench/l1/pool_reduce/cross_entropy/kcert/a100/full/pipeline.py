"""KCert pass schedule for cross_entropy_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact', 'fp32-exp-approx/v1', 'fp32-log-approx/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partial', 'index.narrow_readonly', at=[22, 3, 10], integers=[32])
    session = session.lower('partial', 'loop.unroll_hint', at=[22, 3, 10], integers=[4])
    session = session.lower('partial', 'loop.map_output_folds_tiled', at=[22], integers=[2048, 256, 1], strings=['static_launch'])
    session = session.lower('loss', 'index.narrow_readonly', at=[11, 1, 3], integers=[32])
    session = session.lower('loss', 'loop.unroll_hint', at=[11, 1, 3], integers=[16])
    session = session.lower('loss', 'loop.map_output_folds', at=[11], integers=[1024, 32])
    session = session.lower('sum1', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('sum1', 'loop.unroll_hint', at=[5, 1, 0], integers=[16])
    session = session.lower('sum1', 'loop.map_output_folds_tiled', at=[5], integers=[1, 256, 4], strings=['static_launch'])
    session = session.lower('sum2', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('sum2', 'loop.unroll_hint', at=[5, 1, 0], integers=[16])
    session = session.lower('sum2', 'loop.map_output_folds_tiled', at=[5], integers=[1, 32, 1], strings=['static_launch'])
    session = session.lower('mean', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('mean', 'loop.unroll_hint', at=[5, 1, 0], integers=[16])
    session = session.lower('mean', 'loop.map_output_folds_tiled', at=[5], integers=[1, 32, 1], strings=['static_launch'])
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
