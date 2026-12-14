"""KCert pass schedule for l2_10_full_wgmma (h100@v0, full_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('prelayout', 'loop.parallelize', at=[12], integers=[144, 256])
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 65535])
    session = session.lower('weight', 'loop.map_output_folds', at=[12], integers=[576, 64])
    session = session.lower('conv', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('pool', 'loop.unroll_hint', at=[14, 3, 1], integers=[4])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[14], integers=[8192, 256, 64], strings=['static_launch'])
    session = session.lower('partial', 'loop.unroll_hint', at=[7, 2, 0], integers=[4])
    session = session.lower('partial', 'loop.map_output_folds_tiled', at=[7], integers=[8192, 128, 1], strings=['static_launch'])
    session = session.lower('output', 'loop.unroll_hint', at=[13, 2, 0], integers=[4])
    session = session.lower('output', 'loop.map_output_folds', at=[13], integers=[64, 128])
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
