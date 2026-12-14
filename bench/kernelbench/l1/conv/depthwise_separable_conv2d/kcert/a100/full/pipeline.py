"""KCert pass schedule for depthwise_separable_conv2d_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('depthwise', 'index.narrow_readonly', at=[11, 3, 0], integers=[32])
    session = session.lower('depthwise', 'loop.unroll_hint', at=[11, 3, 0], integers=[9])
    session = session.lower('depthwise', 'loop.map_output_folds_tiled', at=[11], integers=[1024, 768, 1], strings=['static_launch'])
    session = session.lower('pointwise', 'contraction.tf32_mma', at=[], integers=[16384], policy='a100-tf32-mma/v1')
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
