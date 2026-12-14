"""KCert pass schedule for l2_tconv_p20 (a100@v0, p20)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.expand('conv', via='pack_phase_weights', names=['conv_pack_weights', 'conv_packed'])
    session = session.lower('conv_pack_weights', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('conv_packed', 'contraction.tf32_phase_blocktap', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('epilogue', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('epilogue', 'loop.vectorize', at=[11], integers=[4])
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
