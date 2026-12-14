"""KCert pass schedule for l2_norm_chain_p79_full (h100@v0, p79)."""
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
    session = session.lower('shift', 'loop.map_output_folds', at=[5], integers=[2048, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[8, 3, 4], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[8, 3, 4], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[8], integers=[2048, 128, 8], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[2048, 32, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[10])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[2048, 32])
    session = session.lower('out', 'loop.unroll_hint', at=[8, 3, 0], integers=[16])
    session = session.lower('out', 'loop.map_output_folds_tiled', at=[8], integers=[128, 256, 50], strings=['static_launch'])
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
