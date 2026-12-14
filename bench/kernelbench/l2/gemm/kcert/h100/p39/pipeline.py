"""KCert pass schedule for l2_gemm_39 (h100@v0, p39)."""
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
    session = session.lower('mean_partial', 'loop.map_output_folds_lanes', at=[6], integers=[512, 16, 1, 256])
    session = session.lower('mean_final', 'loop.map_output_folds', at=[7], integers=[16, 256])
    session = session.lower('var_partial', 'loop.map_output_folds_lanes', at=[6], integers=[512, 16, 1, 256])
    session = session.lower('var_final', 'loop.map_output_folds', at=[11], integers=[16, 256])
    session = session.lower('normalize', 'loop.parallelize', at=[3], integers=[131072, 128])
    session = session.lower('normalize', 'loop.vectorize', at=[10], integers=[4])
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
