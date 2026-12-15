"""KCert pass schedule for l3_model_05 (a100@v0, model_05_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_nchw_conv_0', 'contraction.tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_nchw_conv_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s0_nchw_conv_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s2_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s2_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s2_archived_pool', 'loop.map_output_folds', at=[16], integers=[65535, 512])
    session = session.lower('s3_nchw_conv_0', 'contraction.tf32_window_narrow', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s3_nchw_conv_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s3_nchw_conv_1', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[65535, 256, 1], strings=['static_launch'])
    session = session.lower('s6_nhwc_conv_0', 'loop.map_output_folds', at=[12], integers=[65535, 256])
    session = session.lower('s6_nhwc_conv_1', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s6_nhwc_conv_1', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s6_nhwc_conv_2', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s6_nhwc_conv_2', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s6_nhwc_conv_3', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s8_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s8_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s8_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[1296, 256])
    session = session.lower('s8_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s8_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s10_nhwc_conv_0', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s10_nhwc_conv_0', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s10_nhwc_conv_1', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s10_nhwc_conv_1', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s10_nhwc_conv_2', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s12_nhwc_max_pool', 'loop.parallelize', at=[10], integers=[9216, 256])
    session = session.lower('s12_nhwc_max_pool', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s13_archived_gemm_splitk_0', 'loop.parallelize', at=[4], integers=[36864, 256])
    session = session.lower('s13_archived_gemm_splitk_1', 'contraction.tf32_mma_gemm', at=[], integers=[512], policy='a100-tf32-mma/v1')
    session = session.lower('s13_archived_gemm_splitk_2', 'loop.map_output_folds', at=[7], integers=[16384, 256])
    session = session.lower('s15_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[512], policy='a100-tf32-mma/v1')
    session = session.lower('s15_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[16384, 256])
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
