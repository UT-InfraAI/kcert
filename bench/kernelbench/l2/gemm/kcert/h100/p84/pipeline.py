"""KCert pass schedule for l2_gemm_84 (h100@v0, p84)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower(['rowmax_partial', 'rowmax_final', 'rowsum_partial', 'rowsum_final', 'normalize'], 'cta.stable_row', names=['stable_row'], policy='exact', version=1, **{'variant': 'tail', 'vector_width': 4})
    session = session.lower('gemm', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 8, 64, 64, 4, 2], strings=['stagger-k8'])
    session = session.lower('mean_partial', 'loop.map_output_folds_lanes', at=[6], integers=[32, 32, 1, 256])
    session = session.lower('mean_final', 'loop.map_output_folds', at=[7], integers=[32, 256])
    session = session.lower('var_partial', 'loop.map_output_folds_lanes', at=[6], integers=[32, 32, 1, 256])
    session = session.lower('var_final', 'loop.map_output_folds', at=[11], integers=[32, 256])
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
