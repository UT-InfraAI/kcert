"""KCert pass schedule for l2_dropout66_full_wgmma (h100@v0, full_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 8, 32, 64, 4, 3])
    session = session.lower(['gemm'], 'contraction.strided_leaf', names=['gemm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'grid': 128})
    session = session.lower('dropout', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('rowmax_partial', 'loop.map_output_folds', at=[6], integers=[128, 256])
    session = session.lower('rowmax_final', 'loop.map_output_folds', at=[6], integers=[4, 32])
    session = session.lower('rowsum_partial', 'loop.map_output_folds', at=[6], integers=[128, 256])
    session = session.lower('rowsum_final', 'loop.map_output_folds', at=[6], integers=[4, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[3], integers=[4096, 128])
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
