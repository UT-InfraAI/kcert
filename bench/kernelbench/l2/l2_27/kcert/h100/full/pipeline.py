"""KCert pass schedule for l2_27_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('shift', 'loop.map_output_folds', at=[12], integers=[4096, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[16, 4, 12], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[16, 4, 12], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[16], integers=[4096, 128, 12], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[16384, 32, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[16])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[4096, 32])
    session = session.lower('out', 'index.narrow_readonly', at=[10, 4, 5], integers=[32])
    session = session.lower('out', 'loop.unroll_hint', at=[10, 4, 5], integers=[8])
    session = session.lower('out', 'loop.map_output_folds', at=[10], integers=[16384, 32])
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
