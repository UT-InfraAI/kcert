"""KCert pass schedule for l2_conv_norm_p17_wgmma (h100@v0, p17_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 16384])
    session = session.lower('weight', 'loop.map_output_folds', at=[12], integers=[1152, 64])
    session = session.lower('conv', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('moments', 'index.narrow_readonly', at=[8, 3, 2], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[8, 3, 2], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[8], integers=[16384, 128, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[7, 1, 2], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[7, 1, 2], integers=[7])
    session = session.lower('stats', 'loop.map_output_folds', at=[7], integers=[16384, 32])
    session = session.lower('out', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('out', 'loop.vectorize', at=[11], integers=[4])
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
