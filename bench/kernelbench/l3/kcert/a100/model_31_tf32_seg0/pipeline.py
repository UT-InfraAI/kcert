"""KCert pass schedule for l3_model_31 (a100@v0, model_31_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_elementwise', 'loop.parallelize', at=[8], integers=[432, 512])
    session = session.lower('s1_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s2_archived_elementwise', 'loop.parallelize', at=[4], integers=[24576, 512])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[11], integers=[49152, 256])
    session = session.lower('s4_archived_elementwise', 'loop.parallelize', at=[3], integers=[8192, 512])
    session = session.lower('s5_archived_bmm_single_0', 'loop.parallelize', at=[8], integers=[16384, 256])
    session = session.lower('s5_archived_bmm_single_1', 'loop.parallelize', at=[8], integers=[16384, 256])
    session = session.lower('s5_archived_bmm_single_2', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_3', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_4', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_5', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_6', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_7', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_8', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s5_archived_bmm_single_9', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s6_archived_softmax_online_0', 'index.narrow_readonly', at=[25, 2, 1], integers=[32])
    session = session.lower('s6_archived_softmax_online_0', 'loop.unroll_hint', at=[25, 2, 1], integers=[8])
    session = session.lower('s6_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[25], integers=[65535, 1, 1, 128])
    session = session.lower('s6_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s6_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[16])
    session = session.lower('s6_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[16])
    session = session.lower('s6_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[512, 1, 128, 1])
    session = session.lower('s6_archived_softmax_online_2', 'index.narrow_readonly', at=[25, 2, 1], integers=[32])
    session = session.lower('s6_archived_softmax_online_2', 'loop.unroll_hint', at=[25, 2, 1], integers=[8])
    session = session.lower('s6_archived_softmax_online_2', 'loop.map_output_folds_lanes', at=[25], integers=[65535, 1, 1, 128])
    session = session.lower('s6_archived_softmax_online_3', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s6_archived_softmax_online_3', 'loop.unroll_hint', at=[6, 1, 0], integers=[16])
    session = session.lower('s6_archived_softmax_online_3', 'loop.unroll_hint', at=[6, 1, 5], integers=[16])
    session = session.lower('s6_archived_softmax_online_3', 'loop.map_output_folds_lanes', at=[6], integers=[512, 1, 128, 1])
    session = session.lower('s7_archived_softmax_apply_0', 'loop.parallelize', at=[4], integers=[65535, 1024])
    session = session.lower('s7_archived_softmax_apply_0', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s7_archived_softmax_apply_1', 'loop.parallelize', at=[4], integers=[65535, 1024])
    session = session.lower('s7_archived_softmax_apply_1', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s8_archived_bmm_tn_single_0', 'loop.parallelize', at=[8], integers=[32768, 256])
    session = session.lower('s8_archived_bmm_tn_single_1', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_2', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_3', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_4', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_5', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_6', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_7', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_8', 'contraction.tf32_mma_gemm', at=[], integers=[256], strings=['small-64x64w2'], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_bmm_tn_single_9', 'loop.parallelize', at=[8], integers=[16384, 256])
    session = session.lower('s9_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 512])
    session = session.lower('s10_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[256], policy='a100-tf32-mma/v1')
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 512])
    session = session.lower('s12_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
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
