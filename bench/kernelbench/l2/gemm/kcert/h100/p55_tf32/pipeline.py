"""KCert pass schedule for l2_gemm_55_tf32_h100 (h100@v0, p55_tf32)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm_partials', 'contraction.tf32_mma_gemm', at=[], integers=[264], policy='a100-tf32-mma/v1')
    session = session.lower('gemm', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('gemm', 'loop.unroll_hint', at=[6, 1, 0], integers=[2])
    session = session.lower('gemm', 'loop.map_output_folds', at=[6], integers=[128, 256])
    session = session.lower('partial', 'loop.map_output_folds', at=[8], integers=[128, 512])
    session = session.lower('lanes', 'loop.warp_fold_tree', at=[], integers=[32, 16])
    session = session.lower('warps_tree', 'loop.parallelize', at=[18], integers=[1, 128])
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
