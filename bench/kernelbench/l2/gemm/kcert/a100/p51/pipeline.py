"""KCert pass schedule for l2_gemm_51 (a100@v0, p51)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 8, 32, 64, 4, 2])
    session = session.lower('partial', 'loop.map_output_folds', at=[6], integers=[2048, 256])
    session = session.lower('final', 'loop.map_output_folds', at=[10], integers=[64, 32])
    session = session.lower('residual', 'loop.parallelize', at=[3], integers=[32768, 128])
    session = session.lower('residual', 'loop.vectorize', at=[10], integers=[4])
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
