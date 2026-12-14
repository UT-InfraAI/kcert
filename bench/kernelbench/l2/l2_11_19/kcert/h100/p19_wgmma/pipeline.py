"""KCert pass schedule for l2_11_19_p19_wgmma (h100@v0, p19_wgmma)."""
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
    session = session.lower('gn_shift', 'loop.map_output_folds', at=[12], integers=[1024, 32])
    session = session.lower('gn_moments', 'index.narrow_readonly', at=[14, 4, 8], integers=[32])
    session = session.lower('gn_moments', 'loop.unroll_hint', at=[14, 4, 8], integers=[7])
    session = session.lower('gn_moments', 'loop.map_output_folds_tiled', at=[14], integers=[1024, 128, 17], strings=['static_launch'])
    session = session.lower('gn_combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('gn_combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('gn_combine', 'loop.map_output_folds_tiled', at=[7], integers=[1024, 32, 9], strings=['static_launch'])
    session = session.lower('gn_stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('gn_stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[8])
    session = session.lower('gn_stats', 'loop.map_output_folds', at=[6], integers=[1024, 32])
    session = session.lower('out', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('out', 'loop.vectorize', at=[15], integers=[4])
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
