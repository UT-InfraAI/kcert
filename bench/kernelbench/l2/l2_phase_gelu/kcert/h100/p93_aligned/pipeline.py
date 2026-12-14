"""KCert pass schedule for l2_phase_gelu_p93_aligned (h100@v0, p93_aligned)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gather', 'loop.parallelize', at=[10], integers=[65535, 128])
    session = session.lower('gather', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('pack', 'loop.parallelize', at=[10], integers=[256, 128])
    session = session.lower('phase0', 'contraction.tf32_row_packed', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('phase1', 'contraction.tf32_row_packed', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('phase2', 'contraction.tf32_row_packed', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('phase3', 'contraction.tf32_row_packed', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('interleave', 'loop.map_output_folds_tiled', at=[13], integers=[978, 256, 67], strings=['static_launch'])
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
