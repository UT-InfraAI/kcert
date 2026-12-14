"""KCert pass schedule for l3_model_18 (h100@v0, model_18_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower(['s0_nhwc_stem_conv_wgmma_0'], 'cta.norm', names=['s0_nhwc_stem_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'stem_im2col', 'b': 64, 'ic': 3, 'h': 512, 'w': 512, 'oh': 253, 'ow': 253, 'kh': 7, 'kw': 7, 'sh': 2, 'sw': 2, 'ph': 0, 'pw': 0, 'kpad': 160})
    session = session.lower('s0_nhwc_stem_conv_wgmma_1', 'loop.parallelize', at=[6], integers=[80, 256])
    session = session.lower(['s0_nhwc_stem_conv_wgmma_2'], 'contraction.strided_leaf', names=['s0_nhwc_stem_conv_wgmma_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1})
    session = session.lower('s0_nhwc_stem_conv_wgmma_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s2_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s3_nhwc_conv_wgmma_0', 'loop.parallelize', at=[6], integers=[12, 256])
    session = session.lower(['s3_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s3_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 32})
    session = session.lower('s3_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s5_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s5_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[6], integers=[8, 256])
    session = session.lower(['s5_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s5_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s5_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s7_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s7_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[7], integers=[40, 256])
    session = session.lower(['s7_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s7_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s7_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s9_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s10_nhwc_conv_wgmma_0', 'loop.parallelize', at=[6], integers=[16, 256])
    session = session.lower(['s10_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s10_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 32})
    session = session.lower('s10_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s12_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s12_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[6], integers=[8, 256])
    session = session.lower(['s12_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s12_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s12_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s14_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s14_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[7], integers=[40, 256])
    session = session.lower(['s14_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s14_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s14_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s16_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s17_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s19_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower(['s21_nhwc_conv_wgmma_0'], 'cta.norm', names=['s21_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 32, 'taps': 9})
    session = session.lower('s21_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s23_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s24_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s25_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s27_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower(['s29_nhwc_conv_wgmma_0'], 'cta.norm', names=['s29_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 128, 'ic': 32, 'taps': 9})
    session = session.lower('s29_nhwc_conv_wgmma_1', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower('s31_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s32_nhwc_conv_wgmma_0', 'loop.parallelize', at=[6], integers=[64, 256])
    session = session.lower(['s32_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s32_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s32_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[47628, 256])
    session = session.lower('s34_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s34_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[7], integers=[64, 256])
    session = session.lower(['s34_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s34_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s34_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s36_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s36_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[8], integers=[448, 256])
    session = session.lower(['s36_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s36_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s36_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s38_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s39_nhwc_conv_wgmma_0', 'loop.parallelize', at=[6], integers=[96, 256])
    session = session.lower(['s39_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s39_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 64})
    session = session.lower('s39_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[47628, 256])
    session = session.lower('s41_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s41_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[7], integers=[64, 256])
    session = session.lower(['s41_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s41_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s41_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s43_nhwc_conv_wgmma_gemm_0', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s43_nhwc_conv_wgmma_gemm_1', 'loop.parallelize', at=[8], integers=[448, 256])
    session = session.lower(['s43_nhwc_conv_wgmma_gemm_2'], 'contraction.strided_leaf', names=['s43_nhwc_conv_wgmma_gemm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s43_nhwc_conv_wgmma_gemm_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s45_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s46_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower(['s48_nhwc_conv_wgmma_0'], 'contraction.strided_leaf', names=['s48_nhwc_conv_wgmma_0'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s48_nhwc_conv_wgmma_1', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower(['s50_nhwc_conv_wgmma_0'], 'cta.norm', names=['s50_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 64, 'taps': 9})
    session = session.lower(['s50_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s50_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s50_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s52_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s53_nhwc_max_pool', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s54_nhwc_conv_wgmma', 'contraction.tf32_wgmma', at=[], integers=[132], strings=['conv-premised'], policy='a100-tf32-mma/v1')
    session = session.lower(['s56_nhwc_conv_wgmma_0'], 'contraction.strided_leaf', names=['s56_nhwc_conv_wgmma_0'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s56_nhwc_conv_wgmma_1', 'loop.parallelize', at=[4], integers=[61504, 256])
    session = session.lower(['s58_nhwc_conv_wgmma_0'], 'cta.norm', names=['s58_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 64, 'taps': 9})
    session = session.lower(['s58_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s58_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s58_nhwc_conv_wgmma_2', 'loop.parallelize', at=[4], integers=[61504, 256])
    session = session.lower('s60_nhwc_cat', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s61_nhwc_conv_wgmma_0', 'loop.parallelize', at=[6], integers=[2048, 256])
    session = session.lower(['s61_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s61_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s61_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s63_archived_pool_0', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s63_archived_pool_1', 'index.narrow_readonly', at=[11, 2, 0], integers=[32])
    session = session.lower('s63_archived_pool_1', 'loop.unroll_hint', at=[11, 2, 0], integers=[16])
    session = session.lower('s63_archived_pool_1', 'loop.unroll_hint', at=[11, 2], integers=[2])
    session = session.lower('s63_archived_pool_1', 'loop.map_output_folds_tiled', at=[11], integers=[8, 32, 32])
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
