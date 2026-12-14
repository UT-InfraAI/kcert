"""KCert pass schedule for l3_model_12 (h100@v0, model_12_wgmma_seg0)."""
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
    session = session.lower('s0_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 128])
    session = session.lower('s2_nhwc_conv_wgmma_0', 'contraction.ordered_fp32_conv', at=[], integers=[128, 3920])
    session = session.lower(['s2_nhwc_conv_wgmma_1'], 'cta.norm', names=['s2_nhwc_conv_wgmma_1'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 64, 'ic': 64, 'taps': 9})
    session = session.lower('s2_nhwc_conv_wgmma_2', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s4_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[31360, 256])
    session = session.lower(['s5_nhwc_conv_wgmma_0'], 'cta.norm', names=['s5_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 64, 'taps': 9})
    session = session.lower('s5_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower(['s7_nhwc_conv_wgmma_0'], 'cta.norm', names=['s7_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 128, 'taps': 9})
    session = session.lower('s7_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s9_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[15680, 256])
    session = session.lower(['s10_nhwc_conv_wgmma_0'], 'cta.norm', names=['s10_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 128, 'taps': 9})
    session = session.lower(['s10_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s10_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s10_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower(['s12_nhwc_conv_wgmma_0'], 'cta.norm', names=['s12_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 256, 'taps': 9})
    session = session.lower(['s12_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s12_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s12_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower(['s14_nhwc_conv_wgmma_0'], 'cta.norm', names=['s14_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 256, 'taps': 9})
    session = session.lower(['s14_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s14_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s14_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower(['s16_nhwc_conv_wgmma_0'], 'cta.norm', names=['s16_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 256, 'taps': 9})
    session = session.lower(['s16_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s16_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s16_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s18_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[7840, 256])
    session = session.lower(['s19_nhwc_conv_wgmma_0'], 'cta.norm', names=['s19_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 256, 'taps': 9})
    session = session.lower(['s19_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s19_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s19_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[15680, 256])
    session = session.lower(['s21_nhwc_conv_wgmma_0'], 'cta.norm', names=['s21_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s21_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s21_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s21_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[15680, 256])
    session = session.lower(['s23_nhwc_conv_wgmma_0'], 'cta.norm', names=['s23_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s23_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s23_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s23_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[15680, 256])
    session = session.lower(['s25_nhwc_conv_wgmma_0'], 'cta.norm', names=['s25_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s25_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s25_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s25_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[15680, 256])
    session = session.lower('s27_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[3920, 256])
    session = session.lower(['s28_nhwc_conv_wgmma_0'], 'cta.norm', names=['s28_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s28_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s28_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 64, 'tile_oc': 128})
    session = session.lower('s28_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[3920, 256])
    session = session.lower(['s30_nhwc_conv_wgmma_0'], 'cta.norm', names=['s30_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s30_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s30_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 64, 'tile_oc': 128})
    session = session.lower('s30_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[3920, 256])
    session = session.lower(['s32_nhwc_conv_wgmma_0'], 'cta.norm', names=['s32_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s32_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s32_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 64, 'tile_oc': 128})
    session = session.lower('s32_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[3920, 256])
    session = session.lower(['s34_nhwc_conv_wgmma_0'], 'cta.norm', names=['s34_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 512, 'ic': 512, 'taps': 9})
    session = session.lower(['s34_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s34_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 124, 'split_k': 1, 'tile_m': 64, 'tile_oc': 128})
    session = session.lower('s34_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[3920, 256])
    session = session.lower('s36_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[980, 256])
    session = session.lower('s37_archived_gemm_splitk_t_0', 'loop.parallelize', at=[4], integers=[980, 256])
    session = session.lower('s37_archived_gemm_splitk_t_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s37_archived_gemm_splitk_t_2', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s39_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s39_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s41_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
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
