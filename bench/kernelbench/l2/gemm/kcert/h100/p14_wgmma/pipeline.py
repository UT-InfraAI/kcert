"""KCert pass schedule for l2_gemm_14_wgmma (h100@v0, p14_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['gemm'], 'contraction.strided_leaf', names=['gemm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first'})
    session = session.lower('partial', 'loop.map_output_folds', at=[7], integers=[1024, 512])
    session = session.lower('lanes', 'loop.warp_fold_tree', at=[], integers=[32, 16])
    session = session.lower('warps_tree', 'loop.parallelize', at=[18], integers=[8, 128])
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
