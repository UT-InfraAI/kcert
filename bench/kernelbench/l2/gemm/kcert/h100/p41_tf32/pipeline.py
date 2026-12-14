"""KCert pass schedule for l2_gemm_41_tf32_h100 (h100@v0, p41_tf32)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.tf32_mma_gemm', at=[], integers=[264], policy='a100-tf32-mma/v1')
    session = session.lower('mean_partial', 'loop.map_output_folds_lanes', at=[6], integers=[512, 16, 1, 256])
    session = session.lower('mean_final', 'loop.map_output_folds', at=[7], integers=[16, 256])
    session = session.lower('var_partial', 'loop.map_output_folds_lanes', at=[6], integers=[512, 16, 1, 256])
    session = session.lower('var_final', 'loop.map_output_folds', at=[11], integers=[16, 256])
    session = session.lower('normalize', 'loop.parallelize', at=[7], integers=[131072, 128])
    session = session.lower('normalize', 'loop.vectorize', at=[14], integers=[4])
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
