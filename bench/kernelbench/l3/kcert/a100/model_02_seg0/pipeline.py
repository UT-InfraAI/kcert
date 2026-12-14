"""KCert pass schedule for l3_model_02 (a100@v0, model_02_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s0_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s0_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[16384, 256])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[3], integers=[1728, 512])
    session = session.lower('s2_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s2_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s2_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s2_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[8192, 512])
    session = session.lower('s4_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s4_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s4_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s4_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[8192, 256])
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
