"""KCert pass schedule for l2_91_full_direct_phase (h100@v0, full_direct_phase)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gather_inputs', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('gather_inputs', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('pack_weights', 'loop.parallelize', at=[8], integers=[256, 128])
    session = session.lower('run0', 'contraction.tf32_row_packed', at=[], integers=[108], policy='a100-tf32-mma/v1')
    session = session.lower('run1', 'contraction.tf32_row_packed', at=[], integers=[108], policy='a100-tf32-mma/v1')
    session = session.lower('run2', 'contraction.tf32_row_packed', at=[], integers=[108], policy='a100-tf32-mma/v1')
    session = session.lower('run3', 'contraction.tf32_row_packed', at=[], integers=[108], policy='a100-tf32-mma/v1')
    session = session.lower('statistics0', 'loop.unroll_hint', at=[7, 5, 13], integers=[8])
    session = session.lower('statistics0', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 34], strings=['static_launch'])
    session = session.lower('statistics1', 'loop.unroll_hint', at=[7, 5, 13], integers=[8])
    session = session.lower('statistics1', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 34], strings=['static_launch'])
    session = session.lower('statistics2', 'loop.unroll_hint', at=[7, 5, 13], integers=[8])
    session = session.lower('statistics2', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 34], strings=['static_launch'])
    session = session.lower('statistics3', 'loop.unroll_hint', at=[7, 5, 13], integers=[8])
    session = session.lower('statistics3', 'loop.map_output_folds_tiled', at=[7], integers=[128, 128, 34], strings=['static_launch'])
    session = session.lower('sigmoid_coefficients', 'loop.parallelize', at=[5], integers=[1, 128])
    session = session.lower('finish', 'loop.map_output_folds_tiled', at=[14], integers=[500, 128, 131], strings=['static_launch'])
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
