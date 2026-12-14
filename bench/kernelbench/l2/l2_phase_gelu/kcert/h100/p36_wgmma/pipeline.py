"""KCert pass schedule for l2_phase_gelu_p36_wgmma (h100@v0, p36_wgmma)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 2048])
    session = session.lower('weight0', 'loop.parallelize', at=[12], integers=[32, 256])
    session = session.lower('weight12', 'loop.parallelize', at=[12], integers=[64, 256])
    session = session.lower('weight3', 'loop.parallelize', at=[12], integers=[128, 256])
    session = session.lower('fold0', 'contraction.tf32_wgmma', at=[], integers=[264], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('fold1', 'contraction.tf32_wgmma', at=[], integers=[264], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('fold2', 'contraction.tf32_wgmma', at=[], integers=[264], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('fold3', 'contraction.tf32_wgmma', at=[], integers=[264], strings=['conv-pingpong'], policy='a100-tf32-mma/v1')
    session = session.lower('sum', 'loop.unroll_hint', at=[11, 4, 3], integers=[8])
    session = session.lower('sum', 'loop.map_output_folds_tiled', at=[11], integers=[16, 64, 4], strings=['static_launch'])
    session = session.lower('out', 'loop.parallelize', at=[5], integers=[32, 128])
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
