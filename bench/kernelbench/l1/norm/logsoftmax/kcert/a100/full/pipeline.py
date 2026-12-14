"""KCert pass schedule for logsoftmax_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact', 'fp32-exp-approx/v1', 'fp32-log-approx/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partial', 'index.narrow_readonly', at=[25, 2, 1], integers=[32])
    session = session.lower('partial', 'loop.unroll_hint', at=[25, 2, 1], integers=[4])
    session = session.lower('partial', 'loop.map_output_folds_tiled', at=[25], integers=[4096, 256, 6], strings=['static_launch'])
    session = session.lower('rowmax_a', 'index.narrow_readonly', at=[7, 2, 0], integers=[32])
    session = session.lower('rowmax_a', 'loop.unroll_hint', at=[7, 2, 0], integers=[16])
    session = session.lower('rowmax_a', 'loop.map_output_folds_tiled', at=[7], integers=[4096, 64, 1], strings=['static_launch'])
    session = session.lower('rowmax_b', 'index.narrow_readonly', at=[7, 2, 0], integers=[32])
    session = session.lower('rowmax_b', 'loop.unroll_hint', at=[7, 2, 0], integers=[16])
    session = session.lower('rowmax_b', 'loop.map_output_folds', at=[7], integers=[4096, 32])
    session = session.lower('sum_a', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('sum_a', 'loop.unroll_hint', at=[7, 2, 1], integers=[16])
    session = session.lower('sum_a', 'loop.map_output_folds_tiled', at=[7], integers=[4096, 64, 1], strings=['static_launch'])
    session = session.lower('sum_b', 'index.narrow_readonly', at=[7, 2, 0], integers=[32])
    session = session.lower('sum_b', 'loop.unroll_hint', at=[7, 2, 0], integers=[16])
    session = session.lower('sum_b', 'loop.map_output_folds', at=[7], integers=[4096, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[3], integers=[393216, 1024])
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
