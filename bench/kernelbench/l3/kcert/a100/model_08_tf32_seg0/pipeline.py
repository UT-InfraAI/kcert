"""KCert pass schedule for l3_model_08 (a100@v0, model_08_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')

CANDIDATES: dict[str, str] = {
    '759f2d4ed946671fb8cede97c8b3f42e2cc1c3dbca6faeb7738c1a739067de71': """\
module {
  func.func @s10_archived_bn_apply_in9(%v0: memref<32112640xf32>, %v1: memref<64xf32>, %v2: memref<64xf32>, %v3: memref<64xf32>, %v4: memref<64xf32>, %v5: memref<32112640xf32>, %v6: index, %v7: memref<32112640xf32>, %v8: memref<64xf32>, %v9: memref<64xf32>, %v10: memref<64xf32>, %v11: memref<64xf32>, %v12: memref<32112640xf32>, %v13: memref<32112640xf32>, %v14: index) {
    %v15 = arith.constant 0 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 50176 : index
    %v18 = arith.constant 64 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 50176 : index
    %v22 = arith.constant 64 : index
    %v23 = arith.constant 0x00000000 : f32
    scf.for %v24 = %v19 to %v14 step %v20 {
      %v25 = arith.divui %v24, %v21 : index
      %v26 = arith.remui %v25, %v22 : index
      %v27 = memref.load %v7[%v24] : memref<32112640xf32>
      %v28 = memref.load %v8[%v26] : memref<64xf32>
      %v29 = arith.subf %v27, %v28 : f32
      %v30 = memref.load %v9[%v26] : memref<64xf32>
      %v31 = arith.mulf %v29, %v30 : f32
      %v32 = memref.load %v10[%v26] : memref<64xf32>
      %v33 = arith.mulf %v31, %v32 : f32
      %v34 = memref.load %v11[%v26] : memref<64xf32>
      %v35 = arith.addf %v33, %v34 : f32
      %v36 = arith.divui %v24, %v17 : index
      %v37 = arith.remui %v36, %v18 : index
      %v38 = memref.load %v0[%v24] : memref<32112640xf32>
      %v39 = memref.load %v1[%v37] : memref<64xf32>
      %v40 = arith.subf %v38, %v39 : f32
      %v41 = memref.load %v2[%v37] : memref<64xf32>
      %v42 = arith.mulf %v40, %v41 : f32
      %v43 = memref.load %v3[%v37] : memref<64xf32>
      %v44 = arith.mulf %v42, %v43 : f32
      %v45 = memref.load %v4[%v37] : memref<64xf32>
      %v46 = arith.addf %v44, %v45 : f32
      %v47 = arith.addf %v35, %v46 : f32
      %v48 = arith.cmpf ole, %v47, %v23 : f32
      %v49 = arith.select %v48, %v23, %v47 : f32
      memref.store %v49, %v13[%v24] : memref<32112640xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s9_archived_bn_apply', 's10_archived_bn_apply'], via='same_index', name='s10_archived_bn_apply_in9', mode='drop', candidate=CANDIDATES['759f2d4ed946671fb8cede97c8b3f42e2cc1c3dbca6faeb7738c1a739067de71'])
    session = session.lower('s10_archived_bn_apply_in9', 'loop.parallelize', at=[9], integers=[15680, 512])
    session = session.lower('s10_archived_bn_apply_in9', 'loop.vectorize', at=[16], integers=[4])
    session = session.lower('s0_archived_conv_tf32', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 128])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[12, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 2, 2], integers=[4])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[12], integers=[64, 32, 16], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[3456, 1024])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_tf32', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[12, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 2, 2], integers=[4])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[12], integers=[64, 32, 16], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s7_archived_conv_direct', 'contraction.ordered_fp32_conv', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s8_archived_bn_stats_0', 'index.narrow_readonly', at=[12, 2, 2], integers=[32])
    session = session.lower('s8_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 2, 2], integers=[4])
    session = session.lower('s8_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[12], integers=[64, 32, 16], strings=['static_launch'])
    session = session.lower('s8_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s8_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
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
