"""KCert pass schedule for l2_25_87_p25_tf32 (h100@v0, p25_tf32)."""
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
    session = session.lower('minimum', 'loop.unroll_hint', at=[8, 2, 0], integers=[4])
    session = session.lower('minimum', 'loop.map_output_folds_tiled', at=[8], integers=[128, 256, 253], strings=['static_launch'])
    session = session.lower('activation', 'loop.parallelize', at=[7], integers=[32258, 256])
    session = session.lower('activation', 'loop.vectorize', at=[14], integers=[4])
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
