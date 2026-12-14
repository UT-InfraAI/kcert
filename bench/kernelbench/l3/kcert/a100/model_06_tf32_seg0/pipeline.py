"""KCert pass schedule for l3_model_06 (a100@v0, model_06_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_cat_slots_0', 'contraction.tf32_mma_gemm', at=[], integers=[7840], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_1', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s0_archived_cat_slots_2', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_3', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_4', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_5', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_6', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_7', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_8', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_9', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_10', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_11', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s0_archived_cat_slots_12', 'loop.parallelize', at=[2], integers=[30, 512])
    session = session.lower('s0_archived_cat_slots_13', 'loop.parallelize', at=[2], integers=[90, 512])
    session = session.lower('s0_archived_cat_slots_14', 'contraction.tf32_mma_gemm', at=[], integers=[3920], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_15', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_16', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_17', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_18', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_19', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_20', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_21', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_22', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_23', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_24', 'loop.parallelize', at=[3], integers=[9408, 512])
    session = session.lower('s0_archived_cat_slots_25', 'loop.parallelize', at=[267], integers=[735, 256])
    session = session.lower('s0_archived_cat_slots_26', 'loop.parallelize', at=[262], integers=[3, 256])
    session = session.lower('s0_archived_cat_slots_27', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_28', 'loop.parallelize', at=[9], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_29', 'loop.parallelize', at=[9], integers=[65535, 256])
    session = session.lower('s0_archived_cat_slots_30', 'loop.parallelize', at=[267], integers=[3, 256])
    session = session.lower('s0_archived_cat_slots_31', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_32', 'loop.parallelize', at=[9], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_33', 'loop.parallelize', at=[9], integers=[649, 256])
    session = session.lower('s0_archived_cat_slots_34', 'loop.parallelize', at=[267], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_35', 'loop.parallelize', at=[60], integers=[1, 256])
    session = session.lower('s0_archived_cat_slots_36', 'loop.parallelize', at=[9], integers=[55, 256])
    session = session.lower('s0_archived_cat_slots_37', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_38', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_39', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_40', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_41', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_42', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_43', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_44', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_45', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_46', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_47', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_48', 'loop.parallelize', at=[3], integers=[37632, 256])
    session = session.lower('s0_archived_cat_slots_49', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_50', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_51', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_52', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_53', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_54', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_55', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_56', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_57', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_58', 'loop.parallelize', at=[3], integers=[3136, 256])
    session = session.lower('s0_archived_cat_slots_59', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_60', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s0_archived_cat_slots_61', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_62', 'loop.parallelize', at=[4], integers=[65535, 128])
    session = session.lower('s0_archived_cat_slots_63', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_64', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_65', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_66', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_67', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_68', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_69', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_70', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_71', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_72', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s0_archived_cat_slots_73', 'index.narrow_readonly', at=[20, 2, 0], integers=[32])
    session = session.lower('s0_archived_cat_slots_73', 'floating.ordered_max', at=[20, 2, 0])
    session = session.lower('s0_archived_cat_slots_73', 'loop.map_output_folds_tiled', at=[20], integers=[2047, 256, 32], strings=['static_launch'])
    session = session.lower('s0_archived_cat_slots_74', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_cat_slots_75', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s0_archived_cat_slots_76', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_77', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_78', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_79', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_80', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_81', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_82', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_83', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_84', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s0_archived_cat_slots_85', 'loop.parallelize', at=[2], integers=[6272, 512])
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
