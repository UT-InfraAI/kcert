"""KCert pass schedule for l3_model_21 (h100@v0, model_21_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_convolution', 'contraction.ordered_fp32_tiles', at=[], integers=[32, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s0_convolution'], 'contraction.strided_leaf', names=['stream_pad_weight', 's0_convolution'], policy='tf32-rne/v1', version=1, **{'variant': 'weight_stream_rne', 'grid': 132, 'workspace': 'stream_weight_workspace_s0'})
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[5], integers=[216, 1024])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[12, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 2, 2], integers=[8])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[12], integers=[672, 64, 4], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[672, 32])
    session = session.lower('s2_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[3, 256])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[6], integers=[65535, 512])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s5_archived_conv_folds', 'loop.unroll_hint', at=[15, 8, 2], integers=[25])
    session = session.lower('s5_archived_conv_folds', 'loop.map_output_folds_tiled', at=[15], integers=[6720, 128, 1], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds', at=[8], integers=[672, 256])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[672, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[3, 256])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[6], integers=[65535, 128])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s9_archived_conv_1x1_tf32', 'contraction.tf32_mma_gemm', at=[], integers=[1960], policy='a100-tf32-mma/v1')
    session = session.lower('s10_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[192, 32, 8], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[192, 32])
    session = session.lower('s11_archived_bn_apply', 'loop.parallelize', at=[4], integers=[11760, 512])
    session = session.lower('s11_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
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
