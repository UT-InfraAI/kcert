"""KCert pass schedule for l2_67_73_p67_tf32 (h100@v0, p67_tf32)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.tf32_mma', at=[], integers=[264], policy='a100-tf32-mma/v1')
    session = session.lower('gelu_moments', 'index.narrow_readonly', at=[10, 2, 2], integers=[32])
    session = session.lower('gelu_moments', 'loop.unroll_hint', at=[10, 2, 2], integers=[7])
    session = session.lower('gelu_moments', 'loop.map_output_folds_tiled', at=[10], integers=[8192, 128, 2], strings=['static_launch'])
    session = session.lower('out', 'index.narrow_readonly', at=[8, 2, 0], integers=[32])
    session = session.lower('out', 'loop.unroll_hint', at=[8, 2, 0], integers=[8])
    session = session.lower('out', 'loop.map_output_folds', at=[8], integers=[8192, 32])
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
