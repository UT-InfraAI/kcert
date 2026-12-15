"""KCert pass schedule for l3_model_11 (a100@v0, model_11_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[31360, 256])
    session = session.lower('s0_archived_conv_tf32_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s2_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s2_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[31360, 256])
    session = session.lower('s2_archived_conv_tf32_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s4_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s4_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s4_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s4_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[511, 256, 16], strings=['static_launch'])
    session = session.lower('s5_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[15680, 256])
    session = session.lower('s5_archived_conv_tf32_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s7_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s7_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[15680, 256])
    session = session.lower('s7_archived_conv_tf32_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s9_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s9_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[630, 256, 13])
    session = session.lower('s10_archived_conv_tf32_0', 'loop.parallelize', at=[267], integers=[62, 256])
    session = session.lower('s10_archived_conv_tf32_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s10_archived_conv_tf32_2', 'loop.parallelize', at=[68], integers=[1, 256])
    session = session.lower('s10_archived_conv_tf32_3', 'loop.parallelize', at=[9], integers=[15681, 256])
    session = session.lower('s10_archived_conv_tf32_4', 'loop.parallelize', at=[267], integers=[5, 256])
    session = session.lower('s10_archived_conv_tf32_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s10_archived_conv_tf32_6', 'loop.parallelize', at=[11], integers=[1, 256])
    session = session.lower('s10_archived_conv_tf32_7', 'loop.parallelize', at=[9], integers=[1153, 256])
    session = session.lower('s10_archived_conv_tf32_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s10_archived_conv_tf32_9', 'loop.parallelize', at=[5], integers=[7840, 256])
    session = session.lower('s10_archived_conv_tf32_9', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s12_nhwc_conv_0', 'contraction.ordered_fp32_conv', at=[], integers=[32, 980])
    session = session.lower('s12_nhwc_conv_1', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s12_nhwc_conv_1', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s12_nhwc_conv_2', 'loop.parallelize', at=[6], integers=[576, 256])
    session = session.lower('s12_nhwc_conv_2', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s12_nhwc_conv_3', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s14_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s14_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s14_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[576, 256])
    session = session.lower('s14_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s14_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s16_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[1960, 256])
    session = session.lower('s16_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s17_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[17640, 256])
    session = session.lower('s17_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s17_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[1152, 256])
    session = session.lower('s17_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s17_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[248], policy='a100-tf32-mma/v1')
    session = session.lower('s19_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[35280, 256])
    session = session.lower('s19_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s19_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[2304, 256])
    session = session.lower('s19_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s19_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[248], policy='a100-tf32-mma/v1')
    session = session.lower('s21_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[35280, 256])
    session = session.lower('s21_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s21_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[2304, 256])
    session = session.lower('s21_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s21_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[248], policy='a100-tf32-mma/v1')
    session = session.lower('s23_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[980, 256])
    session = session.lower('s23_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s24_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[9216, 256])
    session = session.lower('s24_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s24_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[2304, 256])
    session = session.lower('s24_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s24_nhwc_conv_2', 'contraction.tf32_mma_gemm', at=[], integers=[384], policy='a100-tf32-mma/v1')
    session = session.lower('s24_nhwc_conv_3', 'loop.parallelize', at=[10], integers=[980, 256])
    session = session.lower('s24_nhwc_conv_3', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s26_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[9216, 256])
    session = session.lower('s26_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s26_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[2304, 256])
    session = session.lower('s26_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s26_nhwc_conv_2', 'contraction.tf32_mma_gemm', at=[], integers=[384], policy='a100-tf32-mma/v1')
    session = session.lower('s26_nhwc_conv_3', 'loop.parallelize', at=[10], integers=[980, 256])
    session = session.lower('s26_nhwc_conv_3', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s28_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[9216, 256])
    session = session.lower('s28_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s28_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[2304, 256])
    session = session.lower('s28_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s28_nhwc_conv_2', 'contraction.tf32_mma_gemm', at=[], integers=[384], policy='a100-tf32-mma/v1')
    session = session.lower('s28_nhwc_conv_3', 'loop.parallelize', at=[10], integers=[980, 256])
    session = session.lower('s28_nhwc_conv_3', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s30_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[245, 256])
    session = session.lower('s30_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s31_archived_gemm_pad16_bmm_0', 'loop.parallelize', at=[4], integers=[980, 256])
    session = session.lower('s31_archived_gemm_pad16_bmm_1', 'loop.parallelize', at=[7], integers=[392, 256])
    session = session.lower('s31_archived_gemm_pad16_bmm_1', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower(['s31_archived_gemm_pad16_bmm_2'], 'contraction.tf32_mma_bmm', names=['s31_archived_gemm_pad16_bmm_2'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s31_archived_gemm_pad16_bmm_3', 'loop.parallelize', at=[5], integers=[40, 256])
    session = session.lower('s31_archived_gemm_pad16_bmm_3', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s33_archived_gemm_pad16_bmm_0', 'loop.parallelize', at=[7], integers=[64, 256])
    session = session.lower('s33_archived_gemm_pad16_bmm_0', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower(['s33_archived_gemm_pad16_bmm_1'], 'contraction.tf32_mma_bmm', names=['s33_archived_gemm_pad16_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s33_archived_gemm_pad16_bmm_2', 'loop.parallelize', at=[5], integers=[40, 256])
    session = session.lower('s33_archived_gemm_pad16_bmm_2', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s35_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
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
