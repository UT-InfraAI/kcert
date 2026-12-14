"""KCert pass schedule for l2_85_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[64, 64, 2, 16, 64, 2, 1])
    session = session.lower('shift', 'index.narrow_readonly', at=[11, 4, 0], integers=[32])
    session = session.lower('shift', 'loop.unroll_hint', at=[11, 4, 0], integers=[8])
    session = session.lower('shift', 'loop.map_output_folds', at=[11], integers=[2048, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[11, 4, 8], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[11, 4, 8], integers=[8])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[11], integers=[2048, 128, 4], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[2048, 128, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[2048, 32])
    session = session.lower('pool', 'loop.unroll_hint', at=[15, 4, 6], integers=[16])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[15], integers=[8192, 256, 4], strings=['static_launch'])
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
