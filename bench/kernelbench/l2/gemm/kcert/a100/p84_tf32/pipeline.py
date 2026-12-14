"""KCert pass schedule for l2_gemm_84_tf32_a100 (a100@v0, p84_tf32)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('mean_partial', 'loop.map_output_folds_lanes', at=[6], integers=[32, 32, 1, 256])
    session = session.lower('mean_final', 'loop.map_output_folds', at=[7], integers=[32, 256])
    session = session.lower('var_partial', 'loop.map_output_folds_lanes', at=[6], integers=[32, 32, 1, 256])
    session = session.lower('var_final', 'loop.map_output_folds', at=[11], integers=[32, 256])
    session = session.lower('rowmax_partial', 'loop.map_output_folds', at=[6], integers=[1024, 256])
    session = session.lower('rowmax_final', 'loop.map_output_folds', at=[6], integers=[32, 32])
    session = session.lower('rowsum_partial', 'loop.map_output_folds', at=[6], integers=[1024, 256])
    session = session.lower('rowsum_final', 'loop.map_output_folds', at=[6], integers=[32, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[3], integers=[16384, 128])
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
