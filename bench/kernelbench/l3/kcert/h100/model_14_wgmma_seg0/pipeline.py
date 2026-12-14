"""KCert pass schedule for l3_model_14 (h100@v0, model_14_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 512])
    session = session.lower('s1_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[32, 32, 32], strings=['static_launch'])
    session = session.lower('s1_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s1_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[32, 32])
    session = session.lower('s1_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 32])
    session = session.lower('s2_archived_bn_apply', 'loop.parallelize', at=[5], integers=[3456, 512])
    session = session.lower('s2_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s4_nhwc_conv_wgmma_0', 'contraction.ordered_fp32_conv', at=[], integers=[128, 3920])
    session = session.lower(['s4_nhwc_conv_wgmma_1'], 'cta.norm', names=['s4_nhwc_conv_wgmma_1'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 32, 'taps': 9})
    session = session.lower('s4_nhwc_conv_wgmma_2', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s5_nhwc_cat_0', 'contraction.ordered_fp32_conv', at=[], integers=[128, 3920])
    session = session.lower('s5_nhwc_cat_1', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s6_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s6_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[1024, 64])
    session = session.lower('s6_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s6_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[64, 32])
    session = session.lower('s6_nhwc_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s7_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[62720, 128])
    session = session.lower('s7_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s9_nhwc_conv_wgmma_0'], 'cta.norm', names=['s9_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 64, 'taps': 9})
    session = session.lower('s9_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s10_nhwc_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s11_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s11_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[1024, 96])
    session = session.lower('s11_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s11_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[96, 32])
    session = session.lower('s11_nhwc_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 96])
    session = session.lower('s12_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[47040, 256])
    session = session.lower('s12_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s14_nhwc_conv_wgmma_0'], 'cta.norm', names=['s14_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 96, 'taps': 9})
    session = session.lower('s14_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s15_nhwc_cat', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s16_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s16_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[512, 128])
    session = session.lower('s16_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s16_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[128, 32])
    session = session.lower('s16_nhwc_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s17_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[62720, 256])
    session = session.lower('s17_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s19_nhwc_conv_wgmma_0'], 'cta.norm', names=['s19_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 128, 'taps': 9})
    session = session.lower('s19_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s20_nhwc_cat', 'loop.parallelize', at=[9], integers=[65535, 256])
    session = session.lower('s21_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s21_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[1024, 160])
    session = session.lower('s21_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s21_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[160, 32])
    session = session.lower('s21_nhwc_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 160])
    session = session.lower('s22_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s22_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s24_nhwc_conv_wgmma_0'], 'cta.norm', names=['s24_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 160, 'taps': 9})
    session = session.lower('s24_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s25_nhwc_cat', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s26_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s26_nhwc_bn_stats_0', 'loop.unroll_hint', at=[9, 2, 1], integers=[16])
    session = session.lower('s26_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[512, 192])
    session = session.lower('s26_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s26_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[192, 32])
    session = session.lower('s26_nhwc_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 192])
    session = session.lower('s27_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s27_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s29_nhwc_conv_wgmma_0'], 'cta.norm', names=['s29_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 32, 'ic': 192, 'taps': 9})
    session = session.lower('s29_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s30_archived_cat_0', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_1', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_2', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_3', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_4', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_5', 'loop.parallelize', at=[4], integers=[62720, 256])
    session = session.lower('s30_archived_cat_6', 'loop.parallelize', at=[12], integers=[6912, 256])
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
