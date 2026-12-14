"""KCert pass schedule for l2_23_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[24, 64, 24, 24, 64, 2, 1])
    session = session.lower('shift', 'index.narrow_readonly', at=[11, 4, 0], integers=[32])
    session = session.lower('shift', 'loop.unroll_hint', at=[11, 4, 0], integers=[8])
    session = session.lower('shift', 'loop.map_output_folds', at=[11], integers=[1024, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[13, 4, 12], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[13, 4, 12], integers=[8])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[13], integers=[1024, 128, 16], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[16])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[1024, 32, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[1024, 32])
    session = session.lower('nsum1', 'loop.map_output_folds_tiled', at=[9], integers=[3072, 128, 8], strings=['static_launch'])
    session = session.lower('nsum2', 'loop.map_output_folds_tiled', at=[7], integers=[3072, 32, 1], strings=['static_launch'])
    session = session.lower('nsum3', 'loop.map_output_folds_tiled', at=[7], integers=[128, 32, 1], strings=['static_launch'])
    session = session.lower('mean', 'loop.unroll_hint', at=[8, 2, 0], integers=[16])
    session = session.lower('mean', 'loop.map_output_folds', at=[8], integers=[128, 32])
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
