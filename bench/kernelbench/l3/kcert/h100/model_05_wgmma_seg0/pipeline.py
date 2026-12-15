"""KCert pass schedule for l3_model_05 (h100@v0, model_05_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_s2d_0', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s0_archived_conv_s2d_1', 'loop.parallelize', at=[7], integers=[162, 256])
    session = session.lower('s0_archived_conv_s2d_2', 'contraction.ordered_fp32_conv', at=[], integers=[96, 64, 8, 48, 32, 4, 1])
    session = session.lower('s0_archived_conv_s2d_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s0_archived_conv_s2d_3', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s2_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[32767, 128, 2])
    session = session.lower('s3_nhwc_conv_wgmma_0', 'loop.map_output_folds', at=[12], integers=[65535, 256])
    session = session.lower('s3_nhwc_conv_wgmma_1', 'loop.parallelize', at=[5], integers=[2400, 256])
    session = session.lower(['s3_nhwc_conv_wgmma_2'], 'contraction.strided_leaf', names=['s3_nhwc_conv_wgmma_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s3_nhwc_conv_wgmma_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s3_nhwc_conv_wgmma_3', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[43264, 256])
    session = session.lower('s5_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower(['s6_nhwc_conv_wgmma_0'], 'cta.norm', names=['s6_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 384, 'ic': 256, 'taps': 9})
    session = session.lower(['s6_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s6_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s6_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[64896, 256])
    session = session.lower('s6_nhwc_conv_wgmma_2', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s8_nhwc_conv_wgmma_0'], 'cta.norm', names=['s8_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 384, 'ic': 384, 'taps': 9})
    session = session.lower(['s8_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s8_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s8_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[64896, 256])
    session = session.lower('s8_nhwc_conv_wgmma_2', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower(['s10_nhwc_conv_wgmma_0'], 'cta.norm', names=['s10_nhwc_conv_wgmma_0'], policy='exact', version=1, **{'variant': 'krsc_pack', 'oc': 256, 'ic': 384, 'taps': 9})
    session = session.lower(['s10_nhwc_conv_wgmma_1'], 'contraction.strided_leaf', names=['s10_nhwc_conv_wgmma_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'conv_nhwc_splitk', 'grid': 132, 'split_k': 1, 'tile_m': 256, 'tile_oc': 128})
    session = session.lower('s10_nhwc_conv_wgmma_2', 'loop.parallelize', at=[5], integers=[43264, 256])
    session = session.lower('s10_nhwc_conv_wgmma_2', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s12_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[9216, 256])
    session = session.lower('s12_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s13_addmm_0', 'loop.parallelize', at=[4], integers=[36864, 256])
    session = session.lower('s13_addmm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s13_addmm_1'], 'contraction.strided_leaf', names=['s13_addmm_1'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first'})
    session = session.lower('s13_addmm_2', 'loop.parallelize', at=[4], integers=[4096, 256])
    session = session.lower('s13_addmm_2', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s14_relu', 'loop.parallelize', at=[3], integers=[16384, 256])
    session = session.lower('s15_addmm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s15_addmm_0'], 'contraction.strided_leaf', names=['s15_addmm_0'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'grid': 128, 'k_unroll': 4, 'raster': 'column-first'})
    session = session.lower('s15_addmm_1', 'loop.parallelize', at=[4], integers=[4096, 256])
    session = session.lower('s15_addmm_1', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s16_relu', 'loop.parallelize', at=[3], integers=[16384, 256])
    session = session.lower('s17_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[256], policy='a100-tf32-mma/v1')
    session = session.lower('s17_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[4000, 256])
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
