"""KCert pass schedule for l2_11_19_p11_wgmma (h100@v0, p11_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('prelayout', 'loop.parallelize', at=[12], integers=[800, 256])
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 4096])
    session = session.lower('weight', 'loop.map_output_folds', at=[12], integers=[3200, 64])
    session = session.lower('conv', 'contraction.tf32_wgmma', at=[], integers=[264], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('bn_moments', 'index.narrow_readonly', at=[12, 5, 9], integers=[32])
    session = session.lower('bn_moments', 'loop.unroll_hint', at=[12, 5, 9], integers=[7])
    session = session.lower('bn_moments', 'loop.map_output_folds_tiled', at=[12], integers=[128, 128, 136], strings=['static_launch'])
    session = session.lower('bn_combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('bn_combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('bn_combine', 'loop.map_output_folds_tiled', at=[7], integers=[128, 32, 2], strings=['static_launch'])
    session = session.lower('bn_stats', 'index.narrow_readonly', at=[12, 1, 6], integers=[32])
    session = session.lower('bn_stats', 'loop.unroll_hint', at=[12, 1, 6], integers=[8])
    session = session.lower('bn_stats', 'loop.map_output_folds', at=[12], integers=[128, 32])
    session = session.lower('pool', 'loop.parallelize', at=[15], integers=[65535, 256])
    session = session.lower('pool', 'loop.vectorize', at=[22], integers=[4])
    session = session.lower('gn_moments', 'index.narrow_readonly', at=[10, 3, 6], integers=[32])
    session = session.lower('gn_moments', 'loop.unroll_hint', at=[10, 3, 6], integers=[7])
    session = session.lower('gn_moments', 'loop.map_output_folds_tiled', at=[10], integers=[4096, 128, 3], strings=['static_launch'])
    session = session.lower('gn_combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('gn_combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('gn_combine', 'loop.map_output_folds_tiled', at=[7], integers=[4096, 32, 1], strings=['static_launch'])
    session = session.lower('gn_stats', 'index.narrow_readonly', at=[7, 1, 2], integers=[32])
    session = session.lower('gn_stats', 'loop.unroll_hint', at=[7, 1, 2], integers=[8])
    session = session.lower('gn_stats', 'loop.map_output_folds', at=[7], integers=[4096, 32])
    session = session.lower('out', 'loop.parallelize', at=[5], integers=[65535, 256])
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
