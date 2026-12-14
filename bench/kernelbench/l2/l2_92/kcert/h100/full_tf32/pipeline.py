"""KCert pass schedule for l2_92_full_tf32 (h100@v0, full_tf32)."""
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
    session = session.lower('residual', 'loop.parallelize', at=[12], integers=[127008, 256])
    session = session.lower('residual', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('lse', 'loop.unroll_hint', at=[7, 2, 1], integers=[64])
    session = session.lower('lse', 'loop.unroll_hint', at=[7, 2, 2], integers=[64])
    session = session.lower('lse', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 125], strings=['static_launch'])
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
