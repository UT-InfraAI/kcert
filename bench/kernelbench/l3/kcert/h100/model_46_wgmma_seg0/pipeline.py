"""KCert pass schedule for l3_model_46 (h100@v0, model_46_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    '61aa18491aef82ddcc4be1942a7c0aea2ea09341995c06114ad480efbe0e924b': """\
module {
  func.func @s9_archived_elementwise_in7(%v0: memref<65536xf32>, %v1: memref<16384xf32>, %v2: memref<33554432xf32>, %v3: index, %v4: memref<33554432xf32>, %v5: memref<33554432xf32>, %v6: memref<33554432xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 512 : index
    %v13 = arith.constant 2048 : index
    %v14 = arith.constant 16384 : index
    %v15 = arith.constant 0 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 32 : index
    %v19 = arith.constant 512 : index
    %v20 = arith.constant 2048 : index
    %v21 = arith.constant 16384 : index
    scf.for %v22 = %v15 to %v7 step %v16 {
      %v23 = memref.load %v4[%v22] : memref<33554432xf32>
      %v24 = arith.addi %v22, %v15 : index
      %v25 = arith.remui %v24, %v19 : index
      %v26 = arith.muli %v25, %v18 : index
      %v27 = arith.divui %v22, %v19 : index
      %v28 = arith.remui %v27, %v18 : index
      %v29 = arith.muli %v28, %v17 : index
      %v30 = arith.divui %v22, %v21 : index
      %v31 = arith.remui %v30, %v20 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.addi %v26, %v29 : index
      %v34 = arith.addi %v33, %v32 : index
      %v35 = arith.addi %v34, %v8 : index
      %v36 = arith.remui %v35, %v11 : index
      %v37 = arith.muli %v36, %v10 : index
      %v38 = arith.divui %v34, %v14 : index
      %v39 = arith.remui %v38, %v13 : index
      %v40 = arith.muli %v39, %v11 : index
      %v41 = arith.addi %v37, %v40 : index
      %v42 = memref.load %v0[%v41] : memref<65536xf32>
      %v43 = arith.addi %v34, %v8 : index
      %v44 = arith.remui %v43, %v11 : index
      %v45 = arith.muli %v44, %v10 : index
      %v46 = arith.divui %v34, %v11 : index
      %v47 = arith.remui %v46, %v12 : index
      %v48 = arith.muli %v47, %v11 : index
      %v49 = arith.addi %v45, %v48 : index
      %v50 = memref.load %v1[%v49] : memref<16384xf32>
      %v51 = arith.mulf %v42, %v50 : f32
      %v52 = arith.subf %v23, %v51 : f32
      memref.store %v52, %v6[%v22] : memref<33554432xf32>
    }
    return
  }
}
""",
    '7570e8db782b0d95c260b1ce8fe09172670f57698076b0bc09832d4ab74acfe1': """\
module {
  func.func @s12_archived_elementwise_in11(%v0: memref<65536xf32>, %v1: memref<65536xf32>, %v2: index, %v3: memref<33554432xf32>, %v4: memref<65536xf32>, %v5: memref<33554432xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 512 : index
    %v15 = arith.constant 2048 : index
    %v16 = arith.constant 16384 : index
    scf.for %v17 = %v10 to %v6 step %v11 {
      %v18 = memref.load %v3[%v17] : memref<33554432xf32>
      %v19 = arith.divui %v17, %v14 : index
      %v20 = arith.remui %v19, %v13 : index
      %v21 = arith.muli %v20, %v12 : index
      %v22 = arith.divui %v17, %v16 : index
      %v23 = arith.remui %v22, %v15 : index
      %v24 = arith.muli %v23, %v13 : index
      %v25 = arith.addi %v21, %v24 : index
      %v26 = memref.load %v0[%v25] : memref<65536xf32>
      %v27 = arith.cmpf ole, %v26, %v9 : f32
      %v28 = arith.select %v27, %v9, %v26 : f32
      %v29 = arith.divf %v18, %v28 : f32
      memref.store %v29, %v5[%v17] : memref<33554432xf32>
    }
    return
  }
}
""",
    '685554d4f7b127f71eb8f203c6b0a7e7135c018b0e55c5f328f0f2be5290d09d': """\
module {
  func.func @s13_archived_elementwise_in12(%v0: memref<65536xf32>, %v1: memref<65536xf32>, %v2: index, %v3: memref<33554432xf32>, %v4: memref<65536xf32>, %v5: memref<33554432xf32>, %v6: index, %v7: memref<33554432xf32>, %v8: memref<33554432xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 32 : index
    %v17 = arith.constant 512 : index
    %v18 = arith.constant 2048 : index
    %v19 = arith.constant 16384 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 512 : index
    %v25 = arith.constant 2048 : index
    %v26 = arith.constant 16384 : index
    scf.for %v27 = %v20 to %v9 step %v21 {
      %v28 = arith.addi %v27, %v20 : index
      %v29 = arith.remui %v28, %v23 : index
      %v30 = arith.muli %v29, %v24 : index
      %v31 = arith.divui %v27, %v23 : index
      %v32 = arith.remui %v31, %v24 : index
      %v33 = arith.muli %v32, %v22 : index
      %v34 = arith.divui %v27, %v26 : index
      %v35 = arith.remui %v34, %v25 : index
      %v36 = arith.muli %v35, %v26 : index
      %v37 = arith.addi %v30, %v33 : index
      %v38 = arith.addi %v37, %v36 : index
      %v39 = memref.load %v3[%v38] : memref<33554432xf32>
      %v40 = arith.divui %v38, %v17 : index
      %v41 = arith.remui %v40, %v16 : index
      %v42 = arith.muli %v41, %v15 : index
      %v43 = arith.divui %v38, %v19 : index
      %v44 = arith.remui %v43, %v18 : index
      %v45 = arith.muli %v44, %v16 : index
      %v46 = arith.addi %v42, %v45 : index
      %v47 = memref.load %v0[%v46] : memref<65536xf32>
      %v48 = arith.cmpf ole, %v47, %v12 : f32
      %v49 = arith.select %v48, %v12, %v47 : f32
      %v50 = arith.divf %v39, %v49 : f32
      memref.store %v50, %v8[%v27] : memref<33554432xf32>
    }
    return
  }
}
""",
    '15df45bbbcd5550d3d6435f3126cd6887953ee3c916806f32228b045f2c45b6b': """\
module {
  func.func @s16_archived_elementwise_in15(%v0: memref<2048xf32>, %v1: memref<2048xf32>, %v2: index, %v3: memref<33554432xf32>, %v4: memref<2048xf32>, %v5: memref<33554432xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 2048 : index
    %v14 = arith.constant 16384 : index
    scf.for %v15 = %v10 to %v6 step %v11 {
      %v16 = memref.load %v3[%v15] : memref<33554432xf32>
      %v17 = arith.divui %v15, %v14 : index
      %v18 = arith.remui %v17, %v13 : index
      %v19 = arith.muli %v18, %v12 : index
      %v20 = memref.load %v0[%v19] : memref<2048xf32>
      %v21 = arith.cmpf ole, %v20, %v9 : f32
      %v22 = arith.select %v21, %v9, %v20 : f32
      %v23 = arith.divf %v16, %v22 : f32
      memref.store %v23, %v5[%v15] : memref<33554432xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.reorder('s7_archived_elementwise', 's8_archived_bmm_tf32_sub_0')
    session = session.reorder('s7_archived_elementwise', 's8_archived_bmm_tf32_sub_1')
    session = session.fuse(['s7_archived_elementwise', 's9_archived_elementwise'], via='same_index', name='s9_archived_elementwise_in7', mode='drop', candidate=CANDIDATES['61aa18491aef82ddcc4be1942a7c0aea2ea09341995c06114ad480efbe0e924b'])
    session = session.fuse(['s11_archived_elementwise', 's12_archived_elementwise'], via='same_index', name='s12_archived_elementwise_in11', mode='drop', candidate=CANDIDATES['7570e8db782b0d95c260b1ce8fe09172670f57698076b0bc09832d4ab74acfe1'])
    session = session.fuse(['s12_archived_elementwise_in11', 's13_archived_elementwise'], via='same_index', name='s13_archived_elementwise_in12', mode='drop', candidate=CANDIDATES['685554d4f7b127f71eb8f203c6b0a7e7135c018b0e55c5f328f0f2be5290d09d'])
    session = session.lower('s9_archived_elementwise_in7', 'loop.parallelize', at=[14], integers=[1728, 1024])
    session = session.lower('s9_archived_elementwise_in7', 'loop.vectorize', at=[21], integers=[4])
    session = session.lower('s13_archived_elementwise_in12', 'loop.parallelize', at=[17], integers=[65535, 256])
    session = session.lower('s13_archived_elementwise_in12', 'loop.vectorize', at=[24], integers=[4])
    session = session.fuse(['s15_archived_elementwise', 's16_archived_elementwise'], via='same_index', name='s16_archived_elementwise_in15', mode='drop', candidate=CANDIDATES['15df45bbbcd5550d3d6435f3126cd6887953ee3c916806f32228b045f2c45b6b'])
    session = session.lower('s16_archived_elementwise_in15', 'loop.parallelize', at=[8], integers=[1728, 1024])
    session = session.lower('s16_archived_elementwise_in15', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s0_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s0_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[48, 256, 2], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[48, 32])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[4], integers=[3456, 256])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s4_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[8, 4], strings=['single'])
    session = session.lower('s6_archived_reduce', 'loop.map_output_folds_tiled', at=[8], integers=[2048, 128, 1], strings=['static_launch'])
    session = session.lower('s8_archived_bmm_tf32_sub_0', 'loop.parallelize', at=[9], integers=[25600, 256])
    session = session.lower(['s8_archived_bmm_tf32_sub_1'], 'contraction.tf32_mma_bmm', names=['s8_archived_bmm_tf32_sub_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s10_archived_reduce_0', 'loop.map_output_folds_tiled', at=[10], integers=[2048, 128, 2], strings=['static_launch'])
    session = session.lower('s10_archived_reduce_1', 'loop.map_output_folds_tiled', at=[8], integers=[2048, 32, 1], strings=['static_launch'])
    session = session.lower('s14_archived_reduce_0', 'loop.map_output_folds_tiled', at=[8], integers=[2048, 128, 1], strings=['static_launch'])
    session = session.lower('s14_archived_reduce_1', 'loop.map_output_folds_tiled', at=[7], integers=[1, 512, 4], strings=['static_launch'])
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
