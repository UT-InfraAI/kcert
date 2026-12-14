"""KCert pass schedule for l3_model_33 (h100@v0, model_33_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s1_archived_cat', 'loop.parallelize', at=[5], integers=[6912, 256])
    session = session.lower('s2_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[7], integers=[1728, 256])
    session = session.lower('s4_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 8, 64, 64, 4, 2])
    session = session.lower('s4_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[2048, 1024])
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
