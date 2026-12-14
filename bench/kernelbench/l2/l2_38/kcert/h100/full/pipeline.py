"""KCert pass schedule for l2_38_full (h100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('pool', 'loop.map_output_folds_tiled', at=[17], integers=[1024, 256, 64], strings=['static_launch'])
    session = session.lower('transpose', 'contraction.ordered_fp32_conv', at=[], integers=[128, 4096])
    session = session.lower('weight0124', 'loop.parallelize', at=[14], integers=[16, 256])
    session = session.lower('weight356', 'loop.parallelize', at=[12], integers=[32, 256])
    session = session.lower('weight7', 'loop.parallelize', at=[12], integers=[64, 256])
    session = session.lower('phase0', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase2', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase3', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase4', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase5', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase6', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('phase7', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 0], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 1], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 2], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 3], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 4], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 5], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 6], integers=[8])
    session = session.lower('rowsum_partial', 'loop.unroll_hint', at=[21, 10, 7], integers=[8])
    session = session.lower('rowsum_partial', 'loop.map_output_folds', at=[21], integers=[2048, 32])
    session = session.lower('rowsum_final', 'loop.map_output_folds', at=[5], integers=[64, 32])
    session = session.lower('normalize', 'loop.parallelize', at=[22], integers=[65535, 256])
    session = session.lower('normalize', 'loop.vectorize', at=[29], integers=[4])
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
