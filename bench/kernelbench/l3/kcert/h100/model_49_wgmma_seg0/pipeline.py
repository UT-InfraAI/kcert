"""KCert pass schedule for l3_model_49 (h100@v0, model_49_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    '34185012fca3dee0bb9592bb1c6dfcb8c1b40e50a3a7df12b7d45678d71aff0b': """\
module {
  func.func @s3_archived_elementwise_in2(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<2097152xf32>, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 8 : index
    %v14 = arith.constant 64 : index
    %v15 = arith.constant 128 : index
    %v16 = arith.constant 512 : index
    %v17 = arith.constant 1024 : index
    %v18 = arith.constant 2048 : index
    %v19 = arith.constant 4096 : index
    %v20 = arith.constant 8192 : index
    %v21 = arith.constant 32768 : index
    %v22 = arith.constant 65536 : index
    scf.for %v23 = %v9 to %v6 step %v10 {
      %v24 = arith.divui %v23, %v14 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v11 : index
      %v27 = arith.divui %v23, %v19 : index
      %v28 = arith.remui %v27, %v12 : index
      %v29 = arith.muli %v28, %v14 : index
      %v30 = arith.divui %v23, %v20 : index
      %v31 = arith.remui %v30, %v13 : index
      %v32 = arith.muli %v31, %v15 : index
      %v33 = arith.divui %v23, %v22 : index
      %v34 = arith.remui %v33, %v18 : index
      %v35 = arith.muli %v34, %v17 : index
      %v36 = arith.addi %v26, %v29 : index
      %v37 = arith.addi %v36, %v32 : index
      %v38 = arith.addi %v37, %v35 : index
      %v39 = memref.load %v0[%v38] : memref<2097152xf32>
      %v40 = math.exp %v39 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v41 = arith.addi %v23, %v9 : index
      %v42 = arith.remui %v41, %v14 : index
      %v43 = arith.muli %v42, %v11 : index
      %v44 = arith.divui %v23, %v14 : index
      %v45 = arith.remui %v44, %v14 : index
      %v46 = arith.muli %v45, %v16 : index
      %v47 = arith.divui %v23, %v19 : index
      %v48 = arith.remui %v47, %v12 : index
      %v49 = arith.muli %v48, %v21 : index
      %v50 = arith.divui %v23, %v20 : index
      %v51 = arith.remui %v50, %v13 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v23, %v22 : index
      %v54 = arith.remui %v53, %v18 : index
      %v55 = arith.muli %v54, %v22 : index
      %v56 = arith.addi %v43, %v46 : index
      %v57 = arith.addi %v56, %v49 : index
      %v58 = arith.addi %v57, %v52 : index
      %v59 = arith.addi %v58, %v55 : index
      %v60 = memref.load %v4[%v59] : memref<134217728xf32>
      %v61 = arith.mulf %v40, %v60 : f32
      memref.store %v61, %v5[%v23] : memref<134217728xf32>
    }
    return
  }
}
""",
    '1987979344f31643088ec7947a20c81e051ab44d64956783a7c528a063d2e30c': """\
module {
  func.func @s4_archived_elementwise_in3(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<2097152xf32>, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index, %v7: memref<134217728xf32>, %v8: memref<134217728xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 2 : index
    %v16 = arith.constant 8 : index
    %v17 = arith.constant 64 : index
    %v18 = arith.constant 128 : index
    %v19 = arith.constant 512 : index
    %v20 = arith.constant 1024 : index
    %v21 = arith.constant 2048 : index
    %v22 = arith.constant 4096 : index
    %v23 = arith.constant 8192 : index
    %v24 = arith.constant 32768 : index
    %v25 = arith.constant 65536 : index
    %v26 = arith.constant 0 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 1 : index
    %v29 = arith.constant 2 : index
    %v30 = arith.constant 8 : index
    %v31 = arith.constant 64 : index
    %v32 = arith.constant 2048 : index
    %v33 = arith.constant 4096 : index
    %v34 = arith.constant 8192 : index
    %v35 = arith.constant 32768 : index
    %v36 = arith.constant 65536 : index
    scf.for %v37 = %v26 to %v9 step %v27 {
      %v38 = arith.addi %v37, %v26 : index
      %v39 = arith.remui %v38, %v31 : index
      %v40 = arith.muli %v39, %v31 : index
      %v41 = arith.divui %v37, %v31 : index
      %v42 = arith.remui %v41, %v31 : index
      %v43 = arith.muli %v42, %v28 : index
      %v44 = arith.divui %v37, %v33 : index
      %v45 = arith.remui %v44, %v30 : index
      %v46 = arith.muli %v45, %v34 : index
      %v47 = arith.divui %v37, %v35 : index
      %v48 = arith.remui %v47, %v29 : index
      %v49 = arith.muli %v48, %v33 : index
      %v50 = arith.divui %v37, %v36 : index
      %v51 = arith.remui %v50, %v32 : index
      %v52 = arith.muli %v51, %v36 : index
      %v53 = arith.addi %v40, %v43 : index
      %v54 = arith.addi %v53, %v46 : index
      %v55 = arith.addi %v54, %v49 : index
      %v56 = arith.addi %v55, %v52 : index
      %v57 = arith.divui %v56, %v17 : index
      %v58 = arith.remui %v57, %v17 : index
      %v59 = arith.muli %v58, %v14 : index
      %v60 = arith.divui %v56, %v22 : index
      %v61 = arith.remui %v60, %v15 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.divui %v56, %v23 : index
      %v64 = arith.remui %v63, %v16 : index
      %v65 = arith.muli %v64, %v18 : index
      %v66 = arith.divui %v56, %v25 : index
      %v67 = arith.remui %v66, %v21 : index
      %v68 = arith.muli %v67, %v20 : index
      %v69 = arith.addi %v59, %v62 : index
      %v70 = arith.addi %v69, %v65 : index
      %v71 = arith.addi %v70, %v68 : index
      %v72 = memref.load %v0[%v71] : memref<2097152xf32>
      %v73 = math.exp %v72 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v74 = arith.addi %v56, %v12 : index
      %v75 = arith.remui %v74, %v17 : index
      %v76 = arith.muli %v75, %v14 : index
      %v77 = arith.divui %v56, %v17 : index
      %v78 = arith.remui %v77, %v17 : index
      %v79 = arith.muli %v78, %v19 : index
      %v80 = arith.divui %v56, %v22 : index
      %v81 = arith.remui %v80, %v15 : index
      %v82 = arith.muli %v81, %v24 : index
      %v83 = arith.divui %v56, %v23 : index
      %v84 = arith.remui %v83, %v16 : index
      %v85 = arith.muli %v84, %v17 : index
      %v86 = arith.divui %v56, %v25 : index
      %v87 = arith.remui %v86, %v21 : index
      %v88 = arith.muli %v87, %v25 : index
      %v89 = arith.addi %v76, %v79 : index
      %v90 = arith.addi %v89, %v82 : index
      %v91 = arith.addi %v90, %v85 : index
      %v92 = arith.addi %v91, %v88 : index
      %v93 = memref.load %v4[%v92] : memref<134217728xf32>
      %v94 = arith.mulf %v73, %v93 : f32
      memref.store %v94, %v8[%v37] : memref<134217728xf32>
    }
    return
  }
}
""",
    'd82c8a72281b9ee5d13cf785e4f3c8d763d691019b940158e48d748426c321c3': """\
module {
  func.func @s15_archived_elementwise_in11(%v0: memref<49152xf32>, %v1: memref<49152xf32>, %v2: memref<147456xf32>, %v3: index, %v4: memref<147456xf32>, %v5: memref<9xi8>, %v6: memref<147456xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 3 : index
    %v12 = arith.constant 8 : index
    %v13 = arith.constant 9 : index
    %v14 = arith.constant 24 : index
    %v15 = arith.constant 72 : index
    %v16 = arith.constant 2048 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 3 : index
    %v21 = arith.constant 0xFF800000 : f32
    %v22 = arith.constant 0 : i8
    scf.for %v23 = %v17 to %v7 step %v18 {
      %v24 = arith.divui %v23, %v11 : index
      %v25 = arith.remui %v24, %v11 : index
      %v26 = arith.muli %v25, %v10 : index
      %v27 = arith.divui %v23, %v13 : index
      %v28 = arith.remui %v27, %v12 : index
      %v29 = arith.muli %v28, %v11 : index
      %v30 = arith.divui %v23, %v15 : index
      %v31 = arith.remui %v30, %v16 : index
      %v32 = arith.muli %v31, %v14 : index
      %v33 = arith.addi %v26, %v29 : index
      %v34 = arith.addi %v33, %v32 : index
      %v35 = memref.load %v0[%v34] : memref<49152xf32>
      %v36 = arith.addi %v23, %v8 : index
      %v37 = arith.remui %v36, %v11 : index
      %v38 = arith.muli %v37, %v10 : index
      %v39 = arith.divui %v23, %v13 : index
      %v40 = arith.remui %v39, %v12 : index
      %v41 = arith.muli %v40, %v11 : index
      %v42 = arith.divui %v23, %v15 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v14 : index
      %v45 = arith.addi %v38, %v41 : index
      %v46 = arith.addi %v45, %v44 : index
      %v47 = memref.load %v1[%v46] : memref<49152xf32>
      %v48 = arith.subf %v35, %v47 : f32
      %v49 = arith.addi %v23, %v17 : index
      %v50 = arith.remui %v49, %v20 : index
      %v51 = arith.muli %v50, %v19 : index
      %v52 = arith.divui %v23, %v20 : index
      %v53 = arith.remui %v52, %v20 : index
      %v54 = arith.muli %v53, %v20 : index
      %v55 = arith.addi %v51, %v54 : index
      %v56 = memref.load %v5[%v55] : memref<9xi8>
      %v57 = arith.cmpi ne, %v56, %v22 : i8
      %v58 = arith.select %v57, %v21, %v48 : f32
      memref.store %v58, %v6[%v23] : memref<147456xf32>
    }
    return
  }
}
""",
    '68ca845251eb604b0ffccd79a555798f20c9a4e6a011101934435a9395f82c5c': """\
module {
  func.func @s16_archived_elementwise_in15(%v0: memref<49152xf32>, %v1: memref<49152xf32>, %v2: memref<147456xf32>, %v3: index, %v4: memref<147456xf32>, %v5: memref<9xi8>, %v6: memref<147456xf32>, %v7: index, %v8: memref<147456xf32>, %v9: memref<147456xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 3 : index
    %v15 = arith.constant 8 : index
    %v16 = arith.constant 9 : index
    %v17 = arith.constant 24 : index
    %v18 = arith.constant 72 : index
    %v19 = arith.constant 2048 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 3 : index
    %v24 = arith.constant 0xFF800000 : f32
    %v25 = arith.constant 0 : i8
    %v26 = arith.constant 0 : index
    %v27 = arith.constant 1 : index
    scf.for %v28 = %v26 to %v10 step %v27 {
      %v29 = arith.divui %v28, %v14 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v13 : index
      %v32 = arith.divui %v28, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = arith.divui %v28, %v18 : index
      %v36 = arith.remui %v35, %v19 : index
      %v37 = arith.muli %v36, %v17 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<49152xf32>
      %v41 = arith.addi %v28, %v11 : index
      %v42 = arith.remui %v41, %v14 : index
      %v43 = arith.muli %v42, %v13 : index
      %v44 = arith.divui %v28, %v16 : index
      %v45 = arith.remui %v44, %v15 : index
      %v46 = arith.muli %v45, %v14 : index
      %v47 = arith.divui %v28, %v18 : index
      %v48 = arith.remui %v47, %v19 : index
      %v49 = arith.muli %v48, %v17 : index
      %v50 = arith.addi %v43, %v46 : index
      %v51 = arith.addi %v50, %v49 : index
      %v52 = memref.load %v1[%v51] : memref<49152xf32>
      %v53 = arith.subf %v40, %v52 : f32
      %v54 = arith.addi %v28, %v20 : index
      %v55 = arith.remui %v54, %v23 : index
      %v56 = arith.muli %v55, %v22 : index
      %v57 = arith.divui %v28, %v23 : index
      %v58 = arith.remui %v57, %v23 : index
      %v59 = arith.muli %v58, %v23 : index
      %v60 = arith.addi %v56, %v59 : index
      %v61 = memref.load %v5[%v60] : memref<9xi8>
      %v62 = arith.cmpi ne, %v61, %v25 : i8
      %v63 = arith.select %v62, %v24, %v53 : f32
      %v64 = math.exp %v63 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v64, %v9[%v28] : memref<147456xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s2_archived_elementwise', 's3_archived_elementwise'], via='same_index', name='s3_archived_elementwise_in2', mode='drop', candidate=CANDIDATES['34185012fca3dee0bb9592bb1c6dfcb8c1b40e50a3a7df12b7d45678d71aff0b'])
    session = session.fuse(['s3_archived_elementwise_in2', 's4_archived_elementwise'], via='same_index', name='s4_archived_elementwise_in3', mode='drop', candidate=CANDIDATES['1987979344f31643088ec7947a20c81e051ab44d64956783a7c528a063d2e30c'])
    session = session.lower('s4_archived_elementwise_in3', 'loop.parallelize', at=[27], integers=[65535, 256])
    session = session.lower('s4_archived_elementwise_in3', 'loop.vectorize', at=[34], integers=[4])
    session = session.reorder('s11_archived_elementwise', 's12_archived_misc')
    session = session.reorder('s11_archived_elementwise', 's13_archived_misc')
    session = session.reorder('s11_archived_elementwise', 's14_archived_misc')
    session = session.fuse(['s11_archived_elementwise', 's15_archived_elementwise'], via='same_index', name='s15_archived_elementwise_in11', mode='drop', candidate=CANDIDATES['d82c8a72281b9ee5d13cf785e4f3c8d763d691019b940158e48d748426c321c3'])
    session = session.fuse(['s15_archived_elementwise_in11', 's16_archived_elementwise'], via='same_index', name='s16_archived_elementwise_in15', mode='drop', candidate=CANDIDATES['68ca845251eb604b0ffccd79a555798f20c9a4e6a011101934435a9395f82c5c'])
    session = session.lower('s16_archived_elementwise_in15', 'loop.parallelize', at=[17], integers=[576, 256])
    session = session.lower('s0_archived_scan_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s0_archived_scan_1', 'loop.stage_row_scans', at=[4], integers=[8, 2])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 256])
    session = session.lower('s1_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s5_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s5_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower(['s6_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s6_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s7_archived_misc', 'loop.parallelize', at=[8], integers=[32768, 512])
    session = session.lower('s8_archived_cat', 'loop.parallelize', at=[8], integers=[6912, 256])
    session = session.lower('s9_archived_misc', 'loop.parallelize', at=[10], integers=[192, 256])
    session = session.lower('s10_archived_misc', 'loop.parallelize', at=[5], integers=[96, 512])
    session = session.lower('s12_archived_misc', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s13_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s14_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s17_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s17_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s18_archived_bmm_folds', 'loop.map_output_folds', at=[7], integers=[65535, 64])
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
