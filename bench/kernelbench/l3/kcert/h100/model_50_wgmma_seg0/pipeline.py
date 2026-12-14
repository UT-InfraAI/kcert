"""KCert pass schedule for l3_model_50 (h100@v0, model_50_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s0_addmm'], 'contraction.strided_leaf', names=['s0_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 512])
    session = session.lower('s1_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s2_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 1024])
    session = session.lower('s2_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s3_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[12288], policy='a100-tf32-mma/v1')
    session = session.lower('s4_archived_elementwise', 'loop.parallelize', at=[3], integers=[1728, 256])
    session = session.lower('s5_archived_elementwise', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s8_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower(['s9_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s9_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s10_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 1024])
    session = session.lower('s10_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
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
