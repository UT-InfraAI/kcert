"""KCert pass schedule for l2_activation_conv_p46_wgmma (h100@v0, p46_wgmma)."""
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
    session = session.lower('pool', 'loop.unroll_hint', at=[22, 3, 1], integers=[4])
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[22], integers=[16384, 256, 16], strings=['static_launch'])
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
