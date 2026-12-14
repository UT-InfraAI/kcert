"""KCert pass schedule for l2_38_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[17], integers=[1024, 128, 128], strings=['static_launch'])
    session = session.lower('conv', 'contraction.tf32_phase_staged', at=[], integers=[323], policy='a100-tf32-mma/v1')
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[8, 2, 2], integers=[4])
    session = session.lower('rowsum_partial', 'loop.map_output_folds', at=[8], integers=[2048, 256])
    session = session.lower('rowsum_final', 'loop.map_output_folds', at=[6], integers=[64, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[6], integers=[262144, 256])
    session = session.lower('normalize', 'loop.vectorize', at=[13], integers=[4])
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
