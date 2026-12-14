"""KCert pass schedule for l2_phase_activations_p16 (a100@v0, p16)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 16384])
    session = session.lower('pad0', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('pad0', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('pad1', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('pad1', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('pack0', 'loop.parallelize', at=[7], integers=[128, 128])
    session = session.lower('pack1', 'loop.parallelize', at=[7], integers=[256, 128])
    session = session.lower('parameters', 'loop.parallelize', at=[3], integers=[1, 128])
    session = session.lower('pair0', 'contraction.tf32_row_conv_interleave', at=[], integers=[215], policy='a100-tf32-mma/v1')
    session = session.lower('pair1', 'contraction.tf32_row_conv_interleave', at=[], integers=[215], policy='a100-tf32-mma/v1')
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
