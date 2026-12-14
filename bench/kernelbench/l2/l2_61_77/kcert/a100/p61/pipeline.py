"""KCert pass schedule for l2_61_77_p61 (a100@v0, p61)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 4096])
    session = session.lower('pad_volume', 'loop.parallelize', at=[13], integers=[65535, 256])
    session = session.lower('pad_volume', 'loop.vectorize', at=[20], integers=[4])
    session = session.lower('pack_weights', 'loop.parallelize', at=[7], integers=[864, 256])
    session = session.lower('volume', 'contraction.tf32_row_packed', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('shift', 'loop.map_output_folds', at=[7], integers=[128, 32])
    session = session.lower('moments', 'index.narrow_readonly', at=[9, 2, 6], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[9, 2, 6], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[9], integers=[128, 128, 145], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[128, 32, 2], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[6, 1, 1], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[6, 1, 1], integers=[8])
    session = session.lower('stats', 'loop.map_output_folds', at=[6], integers=[128, 32])
    session = session.lower('out', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('out', 'loop.vectorize', at=[13], integers=[4])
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
