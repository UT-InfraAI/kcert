"""KCert pass schedule for l2_61_77_p77 (a100@v0, p77)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 2048])
    session = session.lower('pack_x0', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('pack_x0', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('pack_w0', 'loop.parallelize', at=[9], integers=[2000, 256])
    session = session.lower('conv0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('pack_x1', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('pack_x1', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('pack_w1', 'loop.parallelize', at=[9], integers=[2000, 256])
    session = session.lower('conv1', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('unpack', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('unpack', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('shift', 'loop.parallelize', at=[4], integers=[16, 128])
    session = session.lower('moments', 'index.narrow_readonly', at=[9, 2, 6], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[9, 2, 6], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[9], integers=[2048, 128, 6], strings=['static_launch'])
    session = session.lower('depth', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('depth', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('depth', 'loop.map_output_folds_tiled', at=[7], integers=[2048, 32, 2], strings=['static_launch'])
    session = session.lower('batch', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('batch', 'loop.unroll_hint', at=[7, 2, 1], integers=[8])
    session = session.lower('batch', 'loop.map_output_folds_tiled', at=[7], integers=[128, 32, 2], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[10, 1, 2], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[10, 1, 2], integers=[8])
    session = session.lower('stats', 'loop.map_output_folds', at=[10], integers=[128, 32])
    session = session.lower('out', 'index.narrow_readonly', at=[10, 4, 5], integers=[32])
    session = session.lower('out', 'loop.unroll_hint', at=[10, 4, 5], integers=[8])
    session = session.lower('out', 'loop.map_output_folds', at=[10], integers=[2048, 32])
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
