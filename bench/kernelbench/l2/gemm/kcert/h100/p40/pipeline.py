"""KCert pass schedule for l2_gemm_40 (h100@v0, p40)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 8, 64, 64, 4, 2], strings=['stagger-k8'])
    session = session.lower('epilogue', 'loop.parallelize', at=[4], integers=[131072, 128])
    session = session.lower('epilogue', 'loop.vectorize', at=[11], integers=[4])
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
