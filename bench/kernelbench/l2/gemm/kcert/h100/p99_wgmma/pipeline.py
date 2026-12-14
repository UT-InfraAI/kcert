"""KCert pass schedule for l2_gemm_99_wgmma (h100@v0, p99_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower(['rowmax_partial', 'rowmax_final', 'rowsum_partial', 'rowsum_final', 'normalize'], 'cta.stable_row', names=['stable_row'], policy='exact', version=1, **{'variant': 'tail', 'vector_width': 4})
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['gemm'], 'contraction.strided_leaf', names=['gemm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first'})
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
