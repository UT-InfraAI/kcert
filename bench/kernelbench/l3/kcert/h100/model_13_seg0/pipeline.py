"""KCert pass schedule for l3_model_13 (h100@v0, model_13_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_elementwise', 'loop.parallelize', at=[3], integers=[432, 512])
    session = session.lower('s1_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s1_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[32, 32, 128], strings=['static_launch'])
    session = session.lower('s1_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[32, 32])
    session = session.lower('s1_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 32])
    session = session.lower('s2_archived_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s2_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s4_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[1024, 256])
    session = session.lower('s4_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s5_archived_pool', 'index.narrow_readonly', at=[17, 2, 0], integers=[32])
    session = session.lower('s5_archived_pool', 'loop.unroll_hint', at=[17, 2, 0], integers=[4])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[17], integers=[4095, 1024, 16], strings=['static_launch'])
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
