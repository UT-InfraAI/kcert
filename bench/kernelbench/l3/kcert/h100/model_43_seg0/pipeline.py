"""KCert pass schedule for l3_model_43 (h100@v0, model_43_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s2_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 1024])
    session = session.lower('s3_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 8, 32, 64, 4, 2])
    session = session.lower('s4_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s5_archived_elementwise', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s7_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[32, 4], strings=['single'])
    session = session.lower('s9_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s10_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 48, 16, 32, 48, 8, 2])
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s12_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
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
