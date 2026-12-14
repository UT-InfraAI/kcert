"""KCert pass schedule for l3_model_27 (a100@v0, model_27_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_tf32_1', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[8], integers=[1, 128])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 128, 8], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s2_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[12544, 512])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_conv_tf32_1', 'loop.parallelize', at=[4], integers=[65535, 128])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 128, 8], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[5], integers=[12544, 512])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s9_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s9_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s9_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[167, 256, 13], strings=['static_launch'])
    session = session.lower('s10_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s10_archived_conv_tf32_1', 'loop.parallelize', at=[4], integers=[50176, 256])
    session = session.lower('s11_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s11_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s11_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[128, 64, 8], strings=['static_launch'])
    session = session.lower('s11_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s11_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[128, 32])
    session = session.lower('s11_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s12_archived_bn_apply', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s12_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s14_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s14_archived_conv_tf32_1', 'loop.parallelize', at=[4], integers=[50176, 256])
    session = session.lower('s15_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s15_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s15_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[128, 64, 8], strings=['static_launch'])
    session = session.lower('s15_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s15_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[128, 32])
    session = session.lower('s15_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s16_archived_bn_apply', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s16_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s18_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s18_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s18_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[432, 512, 7], strings=['static_launch'])
    session = session.lower('s19_nchw_conv_0', 'contraction.tf32_window_narrow', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s19_nchw_conv_1', 'loop.parallelize', at=[4], integers=[25088, 256])
    session = session.lower('s20_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s20_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[256, 256, 1], strings=['static_launch'])
    session = session.lower('s20_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s20_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[256, 32])
    session = session.lower('s20_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 256])
    session = session.lower('s21_archived_bn_apply', 'loop.parallelize', at=[5], integers=[864, 256])
    session = session.lower('s21_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s23_nchw_conv_0', 'contraction.tf32_window_narrow', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s23_nchw_conv_1', 'loop.parallelize', at=[4], integers=[25088, 256])
    session = session.lower('s24_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s24_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[256, 256, 1], strings=['static_launch'])
    session = session.lower('s24_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s24_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[256, 32])
    session = session.lower('s24_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 256])
    session = session.lower('s25_archived_bn_apply', 'loop.parallelize', at=[5], integers=[864, 256])
    session = session.lower('s25_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s27_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s27_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s27_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[864, 128, 4], strings=['static_launch'])
    session = session.lower('s28_archived_pool', 'loop.unroll_hint', at=[11, 2], integers=[2])
    session = session.lower('s28_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[8, 256, 1], strings=['static_launch'])
    session = session.lower('s29_addmm', 'loop.map_output_folds', at=[6], integers=[1, 256])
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
