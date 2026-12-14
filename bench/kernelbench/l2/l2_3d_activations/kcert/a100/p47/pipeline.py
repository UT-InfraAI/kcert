"""KCert pass schedule for l2_3d_activations_p47 (a100@v0, p47)."""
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
    session = session.lower('pack_weights', 'loop.parallelize', at=[5], integers=[288, 192])
    session = session.lower('volume', 'contraction.tf32_row_packed', at=[], integers=[324], policy='a100-tf32-mma/v1')
    session = session.lower('out', 'loop.parallelize', at=[10], integers=[65535, 192])
    session = session.lower('out', 'loop.vectorize', at=[17], integers=[4])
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
