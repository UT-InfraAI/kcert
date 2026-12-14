"""KCert pass schedule for l2_gemm_groupnorm_p37_tf32 (a100@v0, p37_tf32)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('gemm', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('pre', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('pre', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('stats', 'index.narrow_readonly', at=[7, 2, 3], integers=[32])
    session = session.lower('stats', 'loop.unroll_hint', at=[7, 2, 3], integers=[8])
    session = session.lower('stats', 'loop.map_output_folds', at=[7], integers=[32768, 128])
    session = session.lower('out', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('out', 'loop.vectorize', at=[11], integers=[4])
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
