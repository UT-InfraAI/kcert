"""KCert pass schedule for l3_model_04 (a100@v0, model_04_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_folds', 'loop.map_output_folds', at=[10], integers=[1728, 256])
    session = session.lower('s2_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s2_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s2_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s2_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[1638, 256, 5], strings=['static_launch'])
    session = session.lower('s3_archived_conv_direct_0', 'contraction.ordered_fp32_conv', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s3_archived_conv_direct_1', 'loop.parallelize', at=[5], integers=[12800, 512])
    session = session.lower('s5_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s5_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[432, 512, 1], strings=['static_launch'])
    session = session.lower('s6_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s6_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s6_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s6_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[1920, 256])
    session = session.lower('s8_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s10_archived_gemm_folds', 'loop.map_output_folds', at=[6], integers=[640, 128])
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
