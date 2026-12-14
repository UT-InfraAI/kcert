"""KCert pass schedule for l2_72_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[8, 32, 16, 512, 64512])
    session = session.lower('moments', 'index.narrow_readonly', at=[14, 5, 13], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[14, 5, 13], integers=[8])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[14], integers=[16, 256, 993], strings=['static_launch'])
    session = session.lower('combine1', 'index.narrow_readonly', at=[9, 2, 5], integers=[32])
    session = session.lower('combine1', 'loop.unroll_hint', at=[9, 2, 5], integers=[16])
    session = session.lower('combine1', 'loop.map_output_folds_tiled', at=[9], integers=[16, 64, 63], strings=['static_launch'])
    session = session.lower('combine2', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine2', 'loop.unroll_hint', at=[7, 2, 1], integers=[16])
    session = session.lower('combine2', 'loop.map_output_folds_tiled', at=[7], integers=[16, 64, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[12, 1, 6], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[12, 1, 6], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[12], integers=[16, 32])
    session = session.lower('pool1', 'loop.unroll_hint', at=[17, 3, 5], integers=[8])
    session = session.lower('pool1', 'loop.map_output_folds_tiled', at=[17], integers=[1024, 256, 117], strings=['static_launch'])
    session = session.lower('pool2', 'loop.unroll_hint', at=[17, 3, 0], integers=[8])
    session = session.lower('pool2', 'loop.map_output_folds_tiled', at=[17], integers=[1024, 256, 14], strings=['static_launch'])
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
