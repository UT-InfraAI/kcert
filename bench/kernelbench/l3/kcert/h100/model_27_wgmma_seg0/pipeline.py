"""KCert pass schedule for l3_model_27 (h100@v0, model_27_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_tf32_1', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 256])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 512, 2], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[50176, 128])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_nhwc_conv_wgmma_0', 'contraction.ordered_fp32_conv', at=[], integers=[128, 3136])
    session = session.lower(['s5_nhwc_conv_wgmma_1'], 'cta.norm', names=['s5_nhwc_conv_wgmma_1'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 64, 'ic': 64, 'taps': 9})
    session = session.lower('s5_nhwc_conv_wgmma_2', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s6_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s6_nhwc_bn_stats_0', 'loop.unroll_hint', at=[9, 2, 1], integers=[8])
    session = session.lower('s6_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[1024, 64])
    session = session.lower('s6_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s6_nhwc_bn_stats_1', 'loop.unroll_hint', at=[12, 1, 1], integers=[16])
    session = session.lower('s6_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[64, 32])
    session = session.lower('s7_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[50176, 128])
    session = session.lower('s7_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s9_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[25088, 256])
    session = session.lower(['s10_nhwc_conv_wgmma_0'], 'cta.norm', names=['s10_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 64, 'taps': 9})
    session = session.lower('s10_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s11_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s11_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[256, 128])
    session = session.lower('s11_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s11_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[128, 32])
    session = session.lower('s12_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[6272, 512])
    session = session.lower('s12_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s14_nhwc_conv_wgmma_0'], 'cta.norm', names=['s14_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 128, 'taps': 9})
    session = session.lower('s14_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s15_nhwc_bn_stats_0', 'index.narrow_readonly', at=[9, 2, 1], integers=[32])
    session = session.lower('s15_nhwc_bn_stats_0', 'loop.map_output_folds', at=[9], integers=[256, 128])
    session = session.lower('s15_nhwc_bn_stats_1', 'index.narrow_readonly', at=[12, 1, 1], integers=[32])
    session = session.lower('s15_nhwc_bn_stats_1', 'loop.map_output_folds', at=[12], integers=[128, 32])
    session = session.lower('s16_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[6272, 512])
    session = session.lower('s16_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s18_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[12544, 256])
    session = session.lower(['s19_nhwc_conv_wgmma_0'], 'cta.norm', names=['s19_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 128, 'taps': 9})
    session = session.lower(['s19_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s19_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s19_nhwc_conv_wgmma_2', 'loop.parallelize', at=[3], integers=[25088, 256])
    session = session.lower(['s20_nhwc_bn_stats_cta'], 'cta.norm', names=['s20_nhwc_bn_stats_cta'], policy='exact', version=1, **{'variant': 'nhwc_bn_stats', 'd': 25088, 'c': 256, 'block': 256, 'inv_d_hex': '0x38272F05', 'eps_hex': '0x3727C5AC', 'mom_hex': '0x3DCCCCCD', 'omm_hex': '0x3F666666', 'bessel_hex': '0x3F80014E'})
    session = session.lower('s21_nhwc_bn_apply', 'loop.parallelize', at=[10], integers=[864, 512])
    session = session.lower('s21_nhwc_bn_apply', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower(['s23_nhwc_conv_wgmma_0'], 'cta.norm', names=['s23_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 256, 'taps': 9})
    session = session.lower(['s23_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s23_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s23_nhwc_conv_wgmma_2', 'loop.parallelize', at=[3], integers=[25088, 256])
    session = session.lower(['s24_nhwc_bn_stats_cta'], 'cta.norm', names=['s24_nhwc_bn_stats_cta'], policy='exact', version=1, **{'variant': 'nhwc_bn_stats', 'd': 25088, 'c': 256, 'block': 256, 'inv_d_hex': '0x38272F05', 'eps_hex': '0x3727C5AC', 'mom_hex': '0x3DCCCCCD', 'omm_hex': '0x3F666666', 'bessel_hex': '0x3F80014E'})
    session = session.lower('s25_nhwc_bn_apply', 'loop.parallelize', at=[5], integers=[864, 512])
    session = session.lower('s25_nhwc_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s27_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[6272, 256])
    session = session.lower('s28_archived_pool_0', 'loop.parallelize', at=[4], integers=[6272, 256])
    session = session.lower('s28_archived_pool_1', 'loop.map_output_folds_tiled', at=[8], integers=[2048, 256, 1], strings=['static_launch'])
    session = session.lower('s28_archived_pool_2', 'loop.map_output_folds_tiled', at=[9], integers=[1, 512, 4], strings=['static_launch'])
    session = session.lower('s29_addmm_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s29_addmm_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s29_addmm_1', 'loop.map_output_folds', at=[7], integers=[1, 256])
    session = session.lower('s29_addmm_0', 'loop.map_output_folds', at=[14], integers=[128, 128])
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
