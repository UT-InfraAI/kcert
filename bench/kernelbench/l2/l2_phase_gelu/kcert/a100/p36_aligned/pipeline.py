"""KCert pass schedule for l2_phase_gelu_p36_aligned (a100@v0, p36_aligned)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gather02', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('gather02', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('gather13', 'loop.parallelize', at=[9], integers=[65535, 128])
    session = session.lower('gather13', 'loop.vectorize', at=[16], integers=[4])
    session = session.lower('pack0', 'loop.parallelize', at=[8], integers=[64, 128])
    session = session.lower('pack', 'loop.parallelize', at=[9], integers=[128, 128])
    session = session.lower('pack3', 'loop.parallelize', at=[9], integers=[256, 128])
    session = session.lower('phase0', 'contraction.tf32_mma', at=[], integers=[215], policy='a100-tf32-mma/v1')
    session = session.lower('phase1', 'contraction.tf32_mma', at=[], integers=[215], policy='a100-tf32-mma/v1')
    session = session.lower('phase2', 'contraction.tf32_mma', at=[], integers=[215], policy='a100-tf32-mma/v1')
    session = session.lower('phase3', 'contraction.tf32_mma', at=[], integers=[215], policy='a100-tf32-mma/v1')
    session = session.lower('minimum', 'loop.unroll_hint', at=[12, 3, 10], integers=[8])
    session = session.lower('minimum', 'loop.map_output_folds_tiled', at=[12], integers=[16, 128, 512], strings=['static_launch'])
    session = session.lower('sum', 'loop.unroll_hint', at=[7, 2, 0], integers=[8])
    session = session.lower('sum', 'loop.map_output_folds_tiled', at=[7], integers=[16, 64, 4], strings=['static_launch'])
    session = session.lower('out', 'loop.parallelize', at=[5], integers=[32, 128])
    session = session.lower('out', 'loop.vectorize', at=[12], integers=[4])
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
