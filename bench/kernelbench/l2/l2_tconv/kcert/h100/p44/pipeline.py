"""KCert pass schedule for l2_tconv_p44 (h100@v0, p44)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('partial', 'loop.unroll_hint', at=[11, 13, 3], integers=[8])
    session = session.lower('partial', 'loop.map_output_folds', at=[11], integers=[4096, 128])
    session = session.lower('total', 'loop.unroll_hint', at=[7, 2, 0], integers=[16])
    session = session.lower('total', 'loop.map_output_folds', at=[7], integers=[4096, 32])
    session = session.lower('coefficients', 'loop.unroll_hint', at=[9, 1, 12], integers=[9])
    session = session.lower('coefficients', 'loop.map_output_folds', at=[9], integers=[128, 128])
    session = session.lower('dot', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 32, 4, 16, 32, 4, 1])
    session = session.lower('finish', 'loop.parallelize', at=[7], integers=[16, 128])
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
