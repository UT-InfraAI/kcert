"""KCert pass schedule for l3_model_14 (a100@v0, model_14_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_elementwise', 'loop.parallelize', at=[8], integers=[216, 256])
    session = session.lower('s1_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s1_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[32, 32, 32], strings=['static_launch'])
    session = session.lower('s1_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s1_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[32, 32])
    session = session.lower('s1_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 32])
    session = session.lower('s2_archived_bn_apply', 'loop.parallelize', at=[5], integers=[31360, 128])
    session = session.lower('s2_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s4_archived_conv_winograd_0', 'loop.parallelize', at=[5], integers=[72, 128])
    session = session.lower('s4_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 864])
    session = session.lower('s4_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[65535, 128])
    session = session.lower('s5_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 32, 32], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[5], integers=[62720, 128])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s9_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[144, 128])
    session = session.lower('s9_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 864])
    session = session.lower('s9_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[65535, 128])
    session = session.lower('s10_archived_cat', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s11_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s11_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s11_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[96, 32, 32], strings=['static_launch'])
    session = session.lower('s11_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s11_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s11_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[96, 32])
    session = session.lower('s11_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 96])
    session = session.lower('s12_archived_bn_apply', 'loop.parallelize', at=[5], integers=[23520, 512])
    session = session.lower('s12_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s14_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[54, 512])
    session = session.lower('s14_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 864])
    session = session.lower('s14_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[31360, 512])
    session = session.lower('s15_archived_cat', 'loop.parallelize', at=[9], integers=[65535, 256])
    session = session.lower('s16_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s16_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s16_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[128, 256, 4], strings=['static_launch'])
    session = session.lower('s16_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s16_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[128, 32])
    session = session.lower('s16_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s17_archived_bn_apply', 'loop.parallelize', at=[5], integers=[31360, 512])
    session = session.lower('s17_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s19_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[72, 512])
    session = session.lower('s19_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s19_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[31360, 512])
    session = session.lower('s20_archived_cat', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s21_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s21_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[160, 32, 8], strings=['static_launch'])
    session = session.lower('s21_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s21_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s21_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[160, 32])
    session = session.lower('s21_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 160])
    session = session.lower('s22_archived_bn_apply', 'loop.parallelize', at=[5], integers=[39200, 512])
    session = session.lower('s22_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s24_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[180, 256])
    session = session.lower('s24_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s24_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[62720, 256])
    session = session.lower('s25_archived_cat', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s26_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s26_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[192, 32, 8], strings=['static_launch'])
    session = session.lower('s26_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s26_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s26_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[192, 32])
    session = session.lower('s26_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 192])
    session = session.lower('s27_archived_bn_apply', 'loop.parallelize', at=[5], integers=[23520, 1024])
    session = session.lower('s27_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s29_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[108, 512])
    session = session.lower('s29_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s29_archived_conv_winograd_2', 'loop.parallelize', at=[6], integers=[31360, 512])
    session = session.lower('s30_archived_cat', 'loop.parallelize', at=[12], integers=[65535, 256])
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
