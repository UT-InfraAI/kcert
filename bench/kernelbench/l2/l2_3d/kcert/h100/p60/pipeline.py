"""KCert pass schedule for l2_3d_p60 (h100@v0, p60)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('conv', 'contraction.ordered_fp32_conv', at=[], integers=[8, 32, 32, 512, 31744])
    session = session.lower('z', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('z', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower('moments', 'index.narrow_readonly', at=[10, 3, 6], integers=[32])
    session = session.lower('moments', 'loop.unroll_hint', at=[10, 3, 6], integers=[7])
    session = session.lower('moments', 'loop.map_output_folds_tiled', at=[10], integers=[512, 128, 62], strings=['static_launch'])
    session = session.lower('combine', 'index.narrow_readonly', at=[7, 2, 1], integers=[32])
    session = session.lower('combine', 'loop.unroll_hint', at=[7, 2, 1], integers=[7])
    session = session.lower('combine', 'loop.map_output_folds_tiled', at=[7], integers=[512, 128, 1], strings=['static_launch'])
    session = session.lower('stats', 'index.narrow_readonly', at=[7, 1, 2], integers=[32])
    session = session.lower('stats', 'loop.map_output_folds', at=[7], integers=[512, 32])
    session = session.lower('out', 'loop.parallelize', at=[9], integers=[65535, 256])
    session = session.lower('out', 'loop.vectorize', at=[16], integers=[4])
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
