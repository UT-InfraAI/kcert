"""KCert pass schedule for l3_model_30 (a100@v0, model_30_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')

CANDIDATES: dict[str, str] = {
    '1b4bf3309e2773e5f8243a6035fc8524732dcc4c7891a1ca5b6b2941775fec35': """\
module {
  func.func @s13_archived_elementwise_in9(%v0: memref<9031488xf32>, %v1: memref<94080xf32>, %v2: memref<3010560xf32>, %v3: index, %v4: memref<3010560xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 3 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 96 : index
    %v14 = arith.constant 147 : index
    %v15 = arith.constant 288 : index
    %v16 = arith.constant 640 : index
    %v17 = arith.constant 4704 : index
    %v18 = arith.constant 14112 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 96 : index
    %v26 = arith.constant 640 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 4704 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v25 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v26 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<9031488xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v13 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v14 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<94080xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<3010560xf32>
    }
    return
  }
}
""",
    '675d075fe7d0feb1cb74e49beaf58e8766f38b641d22ca66a4a95b20bb5aac73': """\
module {
  func.func @s14_archived_elementwise_in12(%v0: memref<9031488xf32>, %v1: memref<94080xf32>, %v2: memref<3010560xf32>, %v3: index, %v4: memref<3010560xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 3 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 96 : index
    %v14 = arith.constant 147 : index
    %v15 = arith.constant 288 : index
    %v16 = arith.constant 640 : index
    %v17 = arith.constant 4704 : index
    %v18 = arith.constant 14112 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 96 : index
    %v26 = arith.constant 640 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 4704 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v25 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v26 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<9031488xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v13 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v14 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<94080xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<3010560xf32>
    }
    return
  }
}
""",
    'c311d0aa5bb3907e432a53ff52dace107b0f6e02e901659b628710a6bfb2bd1f': """\
module {
  func.func @s27_archived_elementwise_in19(%v0: memref<4609920xf32>, %v1: memref<3xf32>, %v2: memref<4609920xf32>, %v3: index, %v4: memref<4609920xf32>, %v5: memref<7203xf32>, %v6: memref<4609920xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 3 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 3 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<4609920xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<3xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<7203xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<4609920xf32>
    }
    return
  }
}
""",
    '270394f8d10e7f0efaca938f87f13bb57f67d13148e3f2aebdf4643807039450': """\
module {
  func.func @s55_archived_elementwise_in51(%v0: memref<9031488xf32>, %v1: memref<94080xf32>, %v2: memref<3010560xf32>, %v3: index, %v4: memref<3010560xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 3 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 96 : index
    %v14 = arith.constant 147 : index
    %v15 = arith.constant 288 : index
    %v16 = arith.constant 640 : index
    %v17 = arith.constant 4704 : index
    %v18 = arith.constant 14112 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 96 : index
    %v26 = arith.constant 640 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 4704 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v25 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v26 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<9031488xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v13 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v14 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<94080xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<3010560xf32>
    }
    return
  }
}
""",
    '24165e54dd7fc0cf1fc9fa6bb7e13487e66a544760f585df7d418b2a0256ef6c': """\
module {
  func.func @s56_archived_elementwise_in54(%v0: memref<9031488xf32>, %v1: memref<94080xf32>, %v2: memref<3010560xf32>, %v3: index, %v4: memref<3010560xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 3 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 96 : index
    %v14 = arith.constant 147 : index
    %v15 = arith.constant 288 : index
    %v16 = arith.constant 640 : index
    %v17 = arith.constant 4704 : index
    %v18 = arith.constant 14112 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 96 : index
    %v26 = arith.constant 640 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 4704 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v25 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v26 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<9031488xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v13 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v14 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<94080xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<3010560xf32>
    }
    return
  }
}
""",
    'd881fba2483b9e8a4d7cdbaf5a5c9b0d7f45a6285bf52cf1bd2a82e72325b15f': """\
module {
  func.func @s69_archived_elementwise_in61(%v0: memref<4609920xf32>, %v1: memref<3xf32>, %v2: memref<4609920xf32>, %v3: index, %v4: memref<4609920xf32>, %v5: memref<7203xf32>, %v6: memref<4609920xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 3 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 3 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<4609920xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<3xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<7203xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<4609920xf32>
    }
    return
  }
}
""",
    '2c297f34be3f56d082054e336641ccdd2a195d905aa291ee3ec47d15207cb461': """\
module {
  func.func @s70_archived_elementwise_in69(%v0: memref<4609920xf32>, %v1: memref<3xf32>, %v2: memref<4609920xf32>, %v3: index, %v4: memref<4609920xf32>, %v5: memref<7203xf32>, %v6: memref<4609920xf32>, %v7: index, %v8: memref<4609920xf32>, %v9: memref<153664xf32>, %v10: memref<4609920xf32>, %v11: index) {
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 2401 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 3 : index
    %v21 = arith.constant 49 : index
    %v22 = arith.constant 2401 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 49 : index
    %v27 = arith.constant 64 : index
    %v28 = arith.constant 2401 : index
    %v29 = arith.constant 7203 : index
    scf.for %v30 = %v23 to %v11 step %v24 {
      %v31 = memref.load %v0[%v30] : memref<4609920xf32>
      %v32 = arith.divui %v30, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = memref.load %v1[%v34] : memref<3xf32>
      %v36 = arith.mulf %v31, %v35 : f32
      %v37 = arith.addi %v30, %v17 : index
      %v38 = arith.remui %v37, %v21 : index
      %v39 = arith.muli %v38, %v19 : index
      %v40 = arith.divui %v30, %v21 : index
      %v41 = arith.remui %v40, %v21 : index
      %v42 = arith.muli %v41, %v21 : index
      %v43 = arith.divui %v30, %v22 : index
      %v44 = arith.remui %v43, %v20 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.addi %v39, %v42 : index
      %v47 = arith.addi %v46, %v45 : index
      %v48 = memref.load %v5[%v47] : memref<7203xf32>
      %v49 = arith.addf %v36, %v48 : f32
      %v50 = arith.addi %v30, %v23 : index
      %v51 = arith.remui %v50, %v26 : index
      %v52 = arith.muli %v51, %v25 : index
      %v53 = arith.divui %v30, %v26 : index
      %v54 = arith.remui %v53, %v26 : index
      %v55 = arith.muli %v54, %v26 : index
      %v56 = arith.divui %v30, %v29 : index
      %v57 = arith.remui %v56, %v27 : index
      %v58 = arith.muli %v57, %v28 : index
      %v59 = arith.addi %v52, %v55 : index
      %v60 = arith.addi %v59, %v58 : index
      %v61 = memref.load %v9[%v60] : memref<153664xf32>
      %v62 = arith.addf %v49, %v61 : f32
      memref.store %v62, %v10[%v30] : memref<4609920xf32>
    }
    return
  }
}
""",
    'c0da005ceb4fccdf0d5bb6a9a7855b81a905a10d2c0a413520a4b0d4cc74eedf': """\
module {
  func.func @s78_archived_misc_in77(%v0: memref<3010560xf32>, %v1: memref<3010560xf32>, %v2: index, %v3: memref<3010560xf32>, %v4: memref<3010560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 7 : index
    %v10 = arith.constant 8 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 96 : index
    %v13 = arith.constant 672 : index
    %v14 = arith.constant 4704 : index
    %v15 = arith.constant 5376 : index
    %v16 = arith.constant 37632 : index
    %v17 = arith.constant 301056 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 96 : index
    %v21 = arith.constant 56 : index
    %v22 = arith.constant 5376 : index
    %v23 = arith.constant 301056 : index
    %v24 = arith.constant 53 : index
    %v25 = arith.constant 1 : index
    scf.for %v26 = %v18 to %v5 step %v19 {
      %v27 = arith.remui %v26, %v20 : index
      %v28 = arith.divui %v26, %v20 : index
      %v29 = arith.remui %v28, %v21 : index
      %v30 = arith.divui %v26, %v22 : index
      %v31 = arith.remui %v30, %v21 : index
      %v32 = arith.divui %v26, %v23 : index
      %v33 = arith.addi %v32, %v18 : index
      %v34 = arith.muli %v33, %v23 : index
      %v35 = arith.addi %v31, %v24 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.addi %v34, %v37 : index
      %v39 = arith.addi %v29, %v24 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v20 : index
      %v42 = arith.addi %v38, %v41 : index
      %v43 = arith.muli %v27, %v25 : index
      %v44 = arith.addi %v42, %v43 : index
      %v45 = arith.addi %v44, %v6 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v8 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v9 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v10 : index
      %v53 = arith.muli %v52, %v14 : index
      %v54 = arith.divui %v44, %v15 : index
      %v55 = arith.remui %v54, %v9 : index
      %v56 = arith.muli %v55, %v13 : index
      %v57 = arith.divui %v44, %v16 : index
      %v58 = arith.remui %v57, %v10 : index
      %v59 = arith.muli %v58, %v16 : index
      %v60 = arith.divui %v44, %v17 : index
      %v61 = arith.remui %v60, %v11 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.addi %v47, %v50 : index
      %v64 = arith.addi %v63, %v53 : index
      %v65 = arith.addi %v64, %v56 : index
      %v66 = arith.addi %v65, %v59 : index
      %v67 = arith.addi %v66, %v62 : index
      %v68 = memref.load %v0[%v67] : memref<3010560xf32>
      memref.store %v68, %v4[%v26] : memref<3010560xf32>
    }
    return
  }
}
""",
    '3cca5e868f87c099d07e650c73c1ef733772e9ece515ae2a7a710b39087df3b8': """\
module {
  func.func @s102_archived_elementwise_in98(%v0: memref<4515456xf32>, %v1: memref<47040xf32>, %v2: memref<1505280xf32>, %v3: index, %v4: memref<1505280xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 6 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 160 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 294 : index
    %v16 = arith.constant 576 : index
    %v17 = arith.constant 9408 : index
    %v18 = arith.constant 28224 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 6 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 160 : index
    %v26 = arith.constant 192 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 9408 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v25 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v13 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<4515456xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v13 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<47040xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<1505280xf32>
    }
    return
  }
}
""",
    'a3eb8bff1c74c1534eedac359e6f50e9135135d6526d9f3cf755a82e7616fbd6': """\
module {
  func.func @s103_archived_elementwise_in101(%v0: memref<4515456xf32>, %v1: memref<47040xf32>, %v2: memref<1505280xf32>, %v3: index, %v4: memref<1505280xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 6 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 160 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 294 : index
    %v16 = arith.constant 576 : index
    %v17 = arith.constant 9408 : index
    %v18 = arith.constant 28224 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 6 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 160 : index
    %v26 = arith.constant 192 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 9408 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v25 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v13 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<4515456xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v13 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<47040xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<1505280xf32>
    }
    return
  }
}
""",
    '5beed079d417e096598d33565d81cebc5bdfd1f9bfa4e45a64a065f2f9fee003': """\
module {
  func.func @s116_archived_elementwise_in108(%v0: memref<2304960xf32>, %v1: memref<6xf32>, %v2: memref<2304960xf32>, %v3: index, %v4: memref<2304960xf32>, %v5: memref<14406xf32>, %v6: memref<2304960xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 6 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 6 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<2304960xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<6xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<14406xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<2304960xf32>
    }
    return
  }
}
""",
    'a6bf8e17f9c9082363a4300b5b2c52e012e393e3d758bcde6f9652747f724cc6': """\
module {
  func.func @s144_archived_elementwise_in140(%v0: memref<4515456xf32>, %v1: memref<47040xf32>, %v2: memref<1505280xf32>, %v3: index, %v4: memref<1505280xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 6 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 160 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 294 : index
    %v16 = arith.constant 576 : index
    %v17 = arith.constant 9408 : index
    %v18 = arith.constant 28224 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 6 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 160 : index
    %v26 = arith.constant 192 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 9408 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v25 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v13 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<4515456xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v13 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<47040xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<1505280xf32>
    }
    return
  }
}
""",
    '7d87fafa651fe7bc86ef9df45a853d1d0362c5b19cc5f4ffe7ef3a443db5770e': """\
module {
  func.func @s145_archived_elementwise_in143(%v0: memref<4515456xf32>, %v1: memref<47040xf32>, %v2: memref<1505280xf32>, %v3: index, %v4: memref<1505280xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 6 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 160 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 294 : index
    %v16 = arith.constant 576 : index
    %v17 = arith.constant 9408 : index
    %v18 = arith.constant 28224 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 6 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 160 : index
    %v26 = arith.constant 192 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 9408 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v25 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v12 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v13 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<4515456xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v12 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v12 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v13 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<47040xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<1505280xf32>
    }
    return
  }
}
""",
    'ab718e49a30e40fe0bcbd4f58d248e1b2345e44adb61efd19a79692db0e07510': """\
module {
  func.func @s158_archived_elementwise_in150(%v0: memref<2304960xf32>, %v1: memref<6xf32>, %v2: memref<2304960xf32>, %v3: index, %v4: memref<2304960xf32>, %v5: memref<14406xf32>, %v6: memref<2304960xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 6 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 6 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<2304960xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<6xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<14406xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<2304960xf32>
    }
    return
  }
}
""",
    '141439df4a9061819067341bba9dc24319db3a68b8ea68ce88a72c8f677c8821': """\
module {
  func.func @s159_archived_elementwise_in158(%v0: memref<2304960xf32>, %v1: memref<6xf32>, %v2: memref<2304960xf32>, %v3: index, %v4: memref<2304960xf32>, %v5: memref<14406xf32>, %v6: memref<2304960xf32>, %v7: index, %v8: memref<2304960xf32>, %v9: memref<38416xf32>, %v10: memref<2304960xf32>, %v11: index) {
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 6 : index
    %v16 = arith.constant 2401 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 6 : index
    %v21 = arith.constant 49 : index
    %v22 = arith.constant 2401 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 16 : index
    %v27 = arith.constant 49 : index
    %v28 = arith.constant 2401 : index
    %v29 = arith.constant 14406 : index
    scf.for %v30 = %v23 to %v11 step %v24 {
      %v31 = memref.load %v0[%v30] : memref<2304960xf32>
      %v32 = arith.divui %v30, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = memref.load %v1[%v34] : memref<6xf32>
      %v36 = arith.mulf %v31, %v35 : f32
      %v37 = arith.addi %v30, %v17 : index
      %v38 = arith.remui %v37, %v21 : index
      %v39 = arith.muli %v38, %v19 : index
      %v40 = arith.divui %v30, %v21 : index
      %v41 = arith.remui %v40, %v21 : index
      %v42 = arith.muli %v41, %v21 : index
      %v43 = arith.divui %v30, %v22 : index
      %v44 = arith.remui %v43, %v20 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.addi %v39, %v42 : index
      %v47 = arith.addi %v46, %v45 : index
      %v48 = memref.load %v5[%v47] : memref<14406xf32>
      %v49 = arith.addf %v36, %v48 : f32
      %v50 = arith.addi %v30, %v23 : index
      %v51 = arith.remui %v50, %v27 : index
      %v52 = arith.muli %v51, %v25 : index
      %v53 = arith.divui %v30, %v27 : index
      %v54 = arith.remui %v53, %v27 : index
      %v55 = arith.muli %v54, %v27 : index
      %v56 = arith.divui %v30, %v29 : index
      %v57 = arith.remui %v56, %v26 : index
      %v58 = arith.muli %v57, %v28 : index
      %v59 = arith.addi %v52, %v55 : index
      %v60 = arith.addi %v59, %v58 : index
      %v61 = memref.load %v9[%v60] : memref<38416xf32>
      %v62 = arith.addf %v49, %v61 : f32
      memref.store %v62, %v10[%v30] : memref<2304960xf32>
    }
    return
  }
}
""",
    '32fcc843e2c3326ac884a3dcb0b6128403649879076d639df17da46943ab430e': """\
module {
  func.func @s167_archived_misc_in166(%v0: memref<1505280xf32>, %v1: memref<1505280xf32>, %v2: index, %v3: memref<1505280xf32>, %v4: memref<1505280xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 4 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 192 : index
    %v13 = arith.constant 1344 : index
    %v14 = arith.constant 5376 : index
    %v15 = arith.constant 9408 : index
    %v16 = arith.constant 37632 : index
    %v17 = arith.constant 150528 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 192 : index
    %v21 = arith.constant 28 : index
    %v22 = arith.constant 5376 : index
    %v23 = arith.constant 150528 : index
    %v24 = arith.constant 25 : index
    %v25 = arith.constant 1 : index
    scf.for %v26 = %v18 to %v5 step %v19 {
      %v27 = arith.remui %v26, %v20 : index
      %v28 = arith.divui %v26, %v20 : index
      %v29 = arith.remui %v28, %v21 : index
      %v30 = arith.divui %v26, %v22 : index
      %v31 = arith.remui %v30, %v21 : index
      %v32 = arith.divui %v26, %v23 : index
      %v33 = arith.addi %v32, %v18 : index
      %v34 = arith.muli %v33, %v23 : index
      %v35 = arith.addi %v31, %v24 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.addi %v34, %v37 : index
      %v39 = arith.addi %v29, %v24 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v20 : index
      %v42 = arith.addi %v38, %v41 : index
      %v43 = arith.muli %v27, %v25 : index
      %v44 = arith.addi %v42, %v43 : index
      %v45 = arith.addi %v44, %v6 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v8 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v9 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v14 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v13 : index
      %v57 = arith.divui %v44, %v16 : index
      %v58 = arith.remui %v57, %v9 : index
      %v59 = arith.muli %v58, %v16 : index
      %v60 = arith.divui %v44, %v17 : index
      %v61 = arith.remui %v60, %v11 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.addi %v47, %v50 : index
      %v64 = arith.addi %v63, %v53 : index
      %v65 = arith.addi %v64, %v56 : index
      %v66 = arith.addi %v65, %v59 : index
      %v67 = arith.addi %v66, %v62 : index
      %v68 = memref.load %v0[%v67] : memref<1505280xf32>
      memref.store %v68, %v4[%v26] : memref<1505280xf32>
    }
    return
  }
}
""",
    '0a3fa65e07ea59534b2b35a9eb810afcab133170758faa4462dac6b971d704af': """\
module {
  func.func @s191_archived_elementwise_in187(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '7d27bb12324ec472995e2ee72091cdddc6b04ad7aa2c2c5b210f2e4fa0c873bf': """\
module {
  func.func @s192_archived_elementwise_in190(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    'ac4157f5953243a777210b3bad4afe625aceb910dc7de9eb5290372e8b937b1c': """\
module {
  func.func @s205_archived_elementwise_in197(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    'fcbf44a2ce501e68a7fd7174e8f882a4265ede4c94f63baf888167b8fa36f152': """\
module {
  func.func @s233_archived_elementwise_in229(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '97b91500b783ffed1943d144d5894274a2f439d04d939f358246e6af2e43c2f9': """\
module {
  func.func @s234_archived_elementwise_in232(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '21e040c4af5c82fe28dbad7ffaad703ed3cd89086cbaddcde1affad5b87fe6cf': """\
module {
  func.func @s247_archived_elementwise_in239(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    '5238a389cb1b41f923b55ec0f611f81a337e86d7658736368a5ad5dd5e7785b8': """\
module {
  func.func @s248_archived_elementwise_in247(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index, %v8: memref<1152480xf32>, %v9: memref<9604xf32>, %v10: memref<1152480xf32>, %v11: index) {
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 12 : index
    %v16 = arith.constant 2401 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 12 : index
    %v21 = arith.constant 49 : index
    %v22 = arith.constant 2401 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 4 : index
    %v27 = arith.constant 49 : index
    %v28 = arith.constant 2401 : index
    %v29 = arith.constant 28812 : index
    scf.for %v30 = %v23 to %v11 step %v24 {
      %v31 = memref.load %v0[%v30] : memref<1152480xf32>
      %v32 = arith.divui %v30, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = memref.load %v1[%v34] : memref<12xf32>
      %v36 = arith.mulf %v31, %v35 : f32
      %v37 = arith.addi %v30, %v17 : index
      %v38 = arith.remui %v37, %v21 : index
      %v39 = arith.muli %v38, %v19 : index
      %v40 = arith.divui %v30, %v21 : index
      %v41 = arith.remui %v40, %v21 : index
      %v42 = arith.muli %v41, %v21 : index
      %v43 = arith.divui %v30, %v22 : index
      %v44 = arith.remui %v43, %v20 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.addi %v39, %v42 : index
      %v47 = arith.addi %v46, %v45 : index
      %v48 = memref.load %v5[%v47] : memref<28812xf32>
      %v49 = arith.addf %v36, %v48 : f32
      %v50 = arith.addi %v30, %v23 : index
      %v51 = arith.remui %v50, %v27 : index
      %v52 = arith.muli %v51, %v25 : index
      %v53 = arith.divui %v30, %v27 : index
      %v54 = arith.remui %v53, %v27 : index
      %v55 = arith.muli %v54, %v27 : index
      %v56 = arith.divui %v30, %v29 : index
      %v57 = arith.remui %v56, %v26 : index
      %v58 = arith.muli %v57, %v28 : index
      %v59 = arith.addi %v52, %v55 : index
      %v60 = arith.addi %v59, %v58 : index
      %v61 = memref.load %v9[%v60] : memref<9604xf32>
      %v62 = arith.addf %v49, %v61 : f32
      memref.store %v62, %v10[%v30] : memref<1152480xf32>
    }
    return
  }
}
""",
    '1eccd1e42bc2c6beb34e15458f81bb74125ea88ba778c2d8370a52e0c8786b39': """\
module {
  func.func @s256_archived_misc_in255(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 2 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 5376 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 37632 : index
    %v17 = arith.constant 75264 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 14 : index
    %v22 = arith.constant 5376 : index
    %v23 = arith.constant 75264 : index
    %v24 = arith.constant 11 : index
    %v25 = arith.constant 1 : index
    scf.for %v26 = %v18 to %v5 step %v19 {
      %v27 = arith.remui %v26, %v20 : index
      %v28 = arith.divui %v26, %v20 : index
      %v29 = arith.remui %v28, %v21 : index
      %v30 = arith.divui %v26, %v22 : index
      %v31 = arith.remui %v30, %v21 : index
      %v32 = arith.divui %v26, %v23 : index
      %v33 = arith.addi %v32, %v18 : index
      %v34 = arith.muli %v33, %v23 : index
      %v35 = arith.addi %v31, %v24 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.addi %v34, %v37 : index
      %v39 = arith.addi %v29, %v24 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v20 : index
      %v42 = arith.addi %v38, %v41 : index
      %v43 = arith.muli %v27, %v25 : index
      %v44 = arith.addi %v42, %v43 : index
      %v45 = arith.addi %v44, %v6 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v8 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v9 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v14 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v13 : index
      %v57 = arith.divui %v44, %v16 : index
      %v58 = arith.remui %v57, %v9 : index
      %v59 = arith.muli %v58, %v16 : index
      %v60 = arith.divui %v44, %v17 : index
      %v61 = arith.remui %v60, %v11 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.addi %v47, %v50 : index
      %v64 = arith.addi %v63, %v53 : index
      %v65 = arith.addi %v64, %v56 : index
      %v66 = arith.addi %v65, %v59 : index
      %v67 = arith.addi %v66, %v62 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      memref.store %v68, %v4[%v26] : memref<752640xf32>
    }
    return
  }
}
""",
    'a21e2b1e4915a38300a13713ed4dde2c4594d2c77a16e2a6ebb994422724aa9e': """\
module {
  func.func @s276_archived_elementwise_in272(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '53c39481459cc50fdc063688acac6cbe33d6443157dffc66b37c87d51c6bbec1': """\
module {
  func.func @s277_archived_elementwise_in275(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '5dddb66eeebe882e28c4a4192cb30d35d4860aec8fa6a2f029e48703d69d13d1': """\
module {
  func.func @s290_archived_elementwise_in282(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    '784cc876b104db1e330da3c7a34482e35c08eab6e7ea24edd5c0b906c6778c11': """\
module {
  func.func @s318_archived_elementwise_in314(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '2b48471763cefb8eec715e46b6c9946dfe6dc7fa50631c4e7b43e044a5059119': """\
module {
  func.func @s319_archived_elementwise_in317(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    'eda86af960f6ba899c9e89202d4042508da907dced3b5c9394224414a1275491': """\
module {
  func.func @s332_archived_elementwise_in324(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    '46fec9d25980428fe86f1a75ce02ed564731824c3af2a98af8b3aff3ec359556': """\
module {
  func.func @s333_archived_elementwise_in332(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index, %v8: memref<1152480xf32>, %v9: memref<9604xf32>, %v10: memref<1152480xf32>, %v11: index) {
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 12 : index
    %v16 = arith.constant 2401 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 12 : index
    %v21 = arith.constant 49 : index
    %v22 = arith.constant 2401 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 4 : index
    %v27 = arith.constant 49 : index
    %v28 = arith.constant 2401 : index
    %v29 = arith.constant 28812 : index
    scf.for %v30 = %v23 to %v11 step %v24 {
      %v31 = memref.load %v0[%v30] : memref<1152480xf32>
      %v32 = arith.divui %v30, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = memref.load %v1[%v34] : memref<12xf32>
      %v36 = arith.mulf %v31, %v35 : f32
      %v37 = arith.addi %v30, %v17 : index
      %v38 = arith.remui %v37, %v21 : index
      %v39 = arith.muli %v38, %v19 : index
      %v40 = arith.divui %v30, %v21 : index
      %v41 = arith.remui %v40, %v21 : index
      %v42 = arith.muli %v41, %v21 : index
      %v43 = arith.divui %v30, %v22 : index
      %v44 = arith.remui %v43, %v20 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.addi %v39, %v42 : index
      %v47 = arith.addi %v46, %v45 : index
      %v48 = memref.load %v5[%v47] : memref<28812xf32>
      %v49 = arith.addf %v36, %v48 : f32
      %v50 = arith.addi %v30, %v23 : index
      %v51 = arith.remui %v50, %v27 : index
      %v52 = arith.muli %v51, %v25 : index
      %v53 = arith.divui %v30, %v27 : index
      %v54 = arith.remui %v53, %v27 : index
      %v55 = arith.muli %v54, %v27 : index
      %v56 = arith.divui %v30, %v29 : index
      %v57 = arith.remui %v56, %v26 : index
      %v58 = arith.muli %v57, %v28 : index
      %v59 = arith.addi %v52, %v55 : index
      %v60 = arith.addi %v59, %v58 : index
      %v61 = memref.load %v9[%v60] : memref<9604xf32>
      %v62 = arith.addf %v49, %v61 : f32
      memref.store %v62, %v10[%v30] : memref<1152480xf32>
    }
    return
  }
}
""",
    'ab217505fcda543dc830762bbde850319a2480a891dad4912be075a19c65d5d7': """\
module {
  func.func @s341_archived_misc_in340(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 2 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 5376 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 37632 : index
    %v17 = arith.constant 75264 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 14 : index
    %v22 = arith.constant 5376 : index
    %v23 = arith.constant 75264 : index
    %v24 = arith.constant 11 : index
    %v25 = arith.constant 1 : index
    scf.for %v26 = %v18 to %v5 step %v19 {
      %v27 = arith.remui %v26, %v20 : index
      %v28 = arith.divui %v26, %v20 : index
      %v29 = arith.remui %v28, %v21 : index
      %v30 = arith.divui %v26, %v22 : index
      %v31 = arith.remui %v30, %v21 : index
      %v32 = arith.divui %v26, %v23 : index
      %v33 = arith.addi %v32, %v18 : index
      %v34 = arith.muli %v33, %v23 : index
      %v35 = arith.addi %v31, %v24 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.addi %v34, %v37 : index
      %v39 = arith.addi %v29, %v24 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v20 : index
      %v42 = arith.addi %v38, %v41 : index
      %v43 = arith.muli %v27, %v25 : index
      %v44 = arith.addi %v42, %v43 : index
      %v45 = arith.addi %v44, %v6 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v8 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v9 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v14 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v13 : index
      %v57 = arith.divui %v44, %v16 : index
      %v58 = arith.remui %v57, %v9 : index
      %v59 = arith.muli %v58, %v16 : index
      %v60 = arith.divui %v44, %v17 : index
      %v61 = arith.remui %v60, %v11 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.addi %v47, %v50 : index
      %v64 = arith.addi %v63, %v53 : index
      %v65 = arith.addi %v64, %v56 : index
      %v66 = arith.addi %v65, %v59 : index
      %v67 = arith.addi %v66, %v62 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      memref.store %v68, %v4[%v26] : memref<752640xf32>
    }
    return
  }
}
""",
    '65203aebcc4fc1592304c4f1bb7114f7f829d9d96def1c4667cb806e36cb4baa': """\
module {
  func.func @s361_archived_elementwise_in357(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '88fab6f2181f5c1ff836b379a4116aadeb97c5067d6a8d8d5a08387d8260069f': """\
module {
  func.func @s362_archived_elementwise_in360(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '40afdc4f2248f38697d7996b5f8eae8462a5a3505e65c4254aa72f3583e03c55': """\
module {
  func.func @s375_archived_elementwise_in367(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    '31c82ab61ba804fd9efc7f058f09149163fbfeb188dfd4f1bd1773229f0f119e': """\
module {
  func.func @s403_archived_elementwise_in399(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '93c60c10ec31a181b168c16ce707685808b932d71f1b4468e10c13ef832983e7': """\
module {
  func.func @s404_archived_elementwise_in402(%v0: memref<2257152xf32>, %v1: memref<23520xf32>, %v2: memref<752640xf32>, %v3: index, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 588 : index
    %v16 = arith.constant 1152 : index
    %v17 = arith.constant 18816 : index
    %v18 = arith.constant 56448 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 12 : index
    %v23 = arith.constant 32 : index
    %v24 = arith.constant 40 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 384 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 18816 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v23 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v24 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v11 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v11 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v11 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v12 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<2257152xf32>
      %v61 = arith.divui %v44, %v11 : index
      %v62 = arith.remui %v61, %v10 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v12 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<23520xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    'b14a8aa7b2ba98b53bd0e8115e39fac8ff2bc31d89d543103d21c74a3dfbff34': """\
module {
  func.func @s417_archived_elementwise_in409(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 12 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<1152480xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<12xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<28812xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<1152480xf32>
    }
    return
  }
}
""",
    '03d5bd97cce088f0ad295b704bddac5356160290fbee7848343acfe6b8c523a8': """\
module {
  func.func @s418_archived_elementwise_in417(%v0: memref<1152480xf32>, %v1: memref<12xf32>, %v2: memref<1152480xf32>, %v3: index, %v4: memref<1152480xf32>, %v5: memref<28812xf32>, %v6: memref<1152480xf32>, %v7: index, %v8: memref<1152480xf32>, %v9: memref<9604xf32>, %v10: memref<1152480xf32>, %v11: index) {
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 12 : index
    %v16 = arith.constant 2401 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 12 : index
    %v21 = arith.constant 49 : index
    %v22 = arith.constant 2401 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 4 : index
    %v27 = arith.constant 49 : index
    %v28 = arith.constant 2401 : index
    %v29 = arith.constant 28812 : index
    scf.for %v30 = %v23 to %v11 step %v24 {
      %v31 = memref.load %v0[%v30] : memref<1152480xf32>
      %v32 = arith.divui %v30, %v16 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v14 : index
      %v35 = memref.load %v1[%v34] : memref<12xf32>
      %v36 = arith.mulf %v31, %v35 : f32
      %v37 = arith.addi %v30, %v17 : index
      %v38 = arith.remui %v37, %v21 : index
      %v39 = arith.muli %v38, %v19 : index
      %v40 = arith.divui %v30, %v21 : index
      %v41 = arith.remui %v40, %v21 : index
      %v42 = arith.muli %v41, %v21 : index
      %v43 = arith.divui %v30, %v22 : index
      %v44 = arith.remui %v43, %v20 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.addi %v39, %v42 : index
      %v47 = arith.addi %v46, %v45 : index
      %v48 = memref.load %v5[%v47] : memref<28812xf32>
      %v49 = arith.addf %v36, %v48 : f32
      %v50 = arith.addi %v30, %v23 : index
      %v51 = arith.remui %v50, %v27 : index
      %v52 = arith.muli %v51, %v25 : index
      %v53 = arith.divui %v30, %v27 : index
      %v54 = arith.remui %v53, %v27 : index
      %v55 = arith.muli %v54, %v27 : index
      %v56 = arith.divui %v30, %v29 : index
      %v57 = arith.remui %v56, %v26 : index
      %v58 = arith.muli %v57, %v28 : index
      %v59 = arith.addi %v52, %v55 : index
      %v60 = arith.addi %v59, %v58 : index
      %v61 = memref.load %v9[%v60] : memref<9604xf32>
      %v62 = arith.addf %v49, %v61 : f32
      memref.store %v62, %v10[%v30] : memref<1152480xf32>
    }
    return
  }
}
""",
    '7a72c3a441fe9ef06487edfcbbb3afd8870b0391408ea20cf79ed59c2f68d67a': """\
module {
  func.func @s426_archived_misc_in425(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 2 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 5376 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 37632 : index
    %v17 = arith.constant 75264 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 14 : index
    %v22 = arith.constant 5376 : index
    %v23 = arith.constant 75264 : index
    %v24 = arith.constant 11 : index
    %v25 = arith.constant 1 : index
    scf.for %v26 = %v18 to %v5 step %v19 {
      %v27 = arith.remui %v26, %v20 : index
      %v28 = arith.divui %v26, %v20 : index
      %v29 = arith.remui %v28, %v21 : index
      %v30 = arith.divui %v26, %v22 : index
      %v31 = arith.remui %v30, %v21 : index
      %v32 = arith.divui %v26, %v23 : index
      %v33 = arith.addi %v32, %v18 : index
      %v34 = arith.muli %v33, %v23 : index
      %v35 = arith.addi %v31, %v24 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.addi %v34, %v37 : index
      %v39 = arith.addi %v29, %v24 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v20 : index
      %v42 = arith.addi %v38, %v41 : index
      %v43 = arith.muli %v27, %v25 : index
      %v44 = arith.addi %v42, %v43 : index
      %v45 = arith.addi %v44, %v6 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v8 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v10 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v13 : index
      %v52 = arith.remui %v51, %v9 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v44, %v14 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v13 : index
      %v57 = arith.divui %v44, %v16 : index
      %v58 = arith.remui %v57, %v9 : index
      %v59 = arith.muli %v58, %v16 : index
      %v60 = arith.divui %v44, %v17 : index
      %v61 = arith.remui %v60, %v11 : index
      %v62 = arith.muli %v61, %v17 : index
      %v63 = arith.addi %v47, %v50 : index
      %v64 = arith.addi %v63, %v53 : index
      %v65 = arith.addi %v64, %v56 : index
      %v66 = arith.addi %v65, %v59 : index
      %v67 = arith.addi %v66, %v62 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      memref.store %v68, %v4[%v26] : memref<752640xf32>
    }
    return
  }
}
""",
    'ac4d220d1c35c19ef18e6247698658c7bd9a01841540da1d370b5983dad253b9': """\
module {
  func.func @s449_archived_elementwise_in445(%v0: memref<1127424xf32>, %v1: memref<11760xf32>, %v2: memref<376320xf32>, %v3: index, %v4: memref<376320xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 10 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 32 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 768 : index
    %v15 = arith.constant 1176 : index
    %v16 = arith.constant 2304 : index
    %v17 = arith.constant 37632 : index
    %v18 = arith.constant 112896 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 32 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 768 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 37632 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v23 : index
      %v38 = arith.muli %v37, %v24 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v22 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v11 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<1127424xf32>
      %v61 = arith.divui %v44, %v12 : index
      %v62 = arith.remui %v61, %v11 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v10 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<11760xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<376320xf32>
    }
    return
  }
}
""",
    'd8a946910b15d3077d796ab1295fb738ad24e42b5005a61480d0e838f16d98a5': """\
module {
  func.func @s450_archived_elementwise_in448(%v0: memref<1127424xf32>, %v1: memref<11760xf32>, %v2: memref<376320xf32>, %v3: index, %v4: memref<376320xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 10 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 32 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 768 : index
    %v15 = arith.constant 1176 : index
    %v16 = arith.constant 2304 : index
    %v17 = arith.constant 37632 : index
    %v18 = arith.constant 112896 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 32 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 768 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 37632 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v23 : index
      %v38 = arith.muli %v37, %v24 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v22 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v11 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<1127424xf32>
      %v61 = arith.divui %v44, %v12 : index
      %v62 = arith.remui %v61, %v11 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v10 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<11760xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<376320xf32>
    }
    return
  }
}
""",
    'aebb898109af067a258ce51138e6786301aadd9eac3228b480f9345664ebf4e6': """\
module {
  func.func @s463_archived_elementwise_in455(%v0: memref<576240xf32>, %v1: memref<24xf32>, %v2: memref<576240xf32>, %v3: index, %v4: memref<576240xf32>, %v5: memref<57624xf32>, %v6: memref<576240xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 24 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<576240xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<24xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<57624xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<576240xf32>
    }
    return
  }
}
""",
    '23b922a20a1fda92281f7a61c3df9f3ae60cc091df79b136229b4eee4a83549e': """\
module {
  func.func @s488_archived_elementwise_in484(%v0: memref<1127424xf32>, %v1: memref<11760xf32>, %v2: memref<376320xf32>, %v3: index, %v4: memref<376320xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 10 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 32 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 768 : index
    %v15 = arith.constant 1176 : index
    %v16 = arith.constant 2304 : index
    %v17 = arith.constant 37632 : index
    %v18 = arith.constant 112896 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 32 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 768 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 37632 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v24 : index
      %v32 = arith.muli %v31, %v21 : index
      %v33 = arith.divui %v29, %v24 : index
      %v34 = arith.remui %v33, %v25 : index
      %v35 = arith.muli %v34, %v26 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v23 : index
      %v38 = arith.muli %v37, %v24 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v22 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v11 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<1127424xf32>
      %v61 = arith.divui %v44, %v12 : index
      %v62 = arith.remui %v61, %v11 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v10 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<11760xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<376320xf32>
    }
    return
  }
}
""",
    'bedd8f75999b8e4227240234ff83732bdc8115c2536b0ac6ac0b30d15d754889': """\
module {
  func.func @s489_archived_elementwise_in487(%v0: memref<1127424xf32>, %v1: memref<11760xf32>, %v2: memref<376320xf32>, %v3: index, %v4: memref<376320xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 10 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 32 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 768 : index
    %v15 = arith.constant 1176 : index
    %v16 = arith.constant 2304 : index
    %v17 = arith.constant 37632 : index
    %v18 = arith.constant 112896 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 32 : index
    %v25 = arith.constant 49 : index
    %v26 = arith.constant 768 : index
    %v27 = arith.constant 1568 : index
    %v28 = arith.constant 37632 : index
    scf.for %v29 = %v19 to %v6 step %v20 {
      %v30 = arith.addi %v29, %v19 : index
      %v31 = arith.remui %v30, %v25 : index
      %v32 = arith.muli %v31, %v26 : index
      %v33 = arith.divui %v29, %v25 : index
      %v34 = arith.remui %v33, %v24 : index
      %v35 = arith.muli %v34, %v21 : index
      %v36 = arith.divui %v29, %v27 : index
      %v37 = arith.remui %v36, %v23 : index
      %v38 = arith.muli %v37, %v24 : index
      %v39 = arith.divui %v29, %v28 : index
      %v40 = arith.remui %v39, %v22 : index
      %v41 = arith.muli %v40, %v28 : index
      %v42 = arith.addi %v32, %v35 : index
      %v43 = arith.addi %v42, %v38 : index
      %v44 = arith.addi %v43, %v41 : index
      %v45 = arith.addi %v44, %v7 : index
      %v46 = arith.remui %v45, %v12 : index
      %v47 = arith.muli %v46, %v9 : index
      %v48 = arith.divui %v44, %v12 : index
      %v49 = arith.remui %v48, %v11 : index
      %v50 = arith.muli %v49, %v12 : index
      %v51 = arith.divui %v44, %v14 : index
      %v52 = arith.remui %v51, %v13 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v44, %v17 : index
      %v55 = arith.remui %v54, %v10 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.addi %v47, %v50 : index
      %v58 = arith.addi %v57, %v53 : index
      %v59 = arith.addi %v58, %v56 : index
      %v60 = memref.load %v0[%v59] : memref<1127424xf32>
      %v61 = arith.divui %v44, %v12 : index
      %v62 = arith.remui %v61, %v11 : index
      %v63 = arith.muli %v62, %v13 : index
      %v64 = arith.divui %v44, %v14 : index
      %v65 = arith.remui %v64, %v13 : index
      %v66 = arith.muli %v65, %v9 : index
      %v67 = arith.divui %v44, %v17 : index
      %v68 = arith.remui %v67, %v10 : index
      %v69 = arith.muli %v68, %v15 : index
      %v70 = arith.addi %v63, %v66 : index
      %v71 = arith.addi %v70, %v69 : index
      %v72 = memref.load %v1[%v71] : memref<11760xf32>
      %v73 = arith.divf %v60, %v72 : f32
      memref.store %v73, %v5[%v29] : memref<376320xf32>
    }
    return
  }
}
""",
    '3403ee5f0012006946f70a6ee3cab55303bd14c746722d19138377da7d2f5702': """\
module {
  func.func @s502_archived_elementwise_in494(%v0: memref<576240xf32>, %v1: memref<24xf32>, %v2: memref<576240xf32>, %v3: index, %v4: memref<576240xf32>, %v5: memref<57624xf32>, %v6: memref<576240xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 24 : index
    %v12 = arith.constant 2401 : index
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 24 : index
    %v17 = arith.constant 49 : index
    %v18 = arith.constant 2401 : index
    scf.for %v19 = %v13 to %v7 step %v14 {
      %v20 = memref.load %v0[%v19] : memref<576240xf32>
      %v21 = arith.divui %v19, %v12 : index
      %v22 = arith.remui %v21, %v11 : index
      %v23 = arith.muli %v22, %v10 : index
      %v24 = memref.load %v1[%v23] : memref<24xf32>
      %v25 = arith.mulf %v20, %v24 : f32
      %v26 = arith.addi %v19, %v13 : index
      %v27 = arith.remui %v26, %v17 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v19, %v17 : index
      %v30 = arith.remui %v29, %v17 : index
      %v31 = arith.muli %v30, %v17 : index
      %v32 = arith.divui %v19, %v18 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.addi %v28, %v31 : index
      %v36 = arith.addi %v35, %v34 : index
      %v37 = memref.load %v5[%v36] : memref<57624xf32>
      %v38 = arith.addf %v25, %v37 : f32
      memref.store %v38, %v6[%v19] : memref<576240xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.reorder('s9_archived_elementwise', 's10_archived_reduce')
    session = session.reorder('s9_archived_elementwise', 's11_archived_elementwise')
    session = session.reorder('s9_archived_elementwise', 's12_archived_elementwise')
    session = session.fuse(['s9_archived_elementwise', 's13_archived_elementwise'], via='same_index', name='s13_archived_elementwise_in9', mode='drop', candidate=CANDIDATES['1b4bf3309e2773e5f8243a6035fc8524732dcc4c7891a1ca5b6b2941775fec35'])
    session = session.lower('s13_archived_elementwise_in9', 'loop.parallelize', at=[22], integers=[432, 512])
    session = session.reorder('s12_archived_elementwise', 's13_archived_elementwise_in9')
    session = session.fuse(['s12_archived_elementwise', 's14_archived_elementwise'], via='same_index', name='s14_archived_elementwise_in12', mode='drop', candidate=CANDIDATES['675d075fe7d0feb1cb74e49beaf58e8766f38b641d22ca66a4a95b20bb5aac73'])
    session = session.lower('s14_archived_elementwise_in12', 'loop.parallelize', at=[22], integers=[432, 512])
    session = session.reorder('s19_archived_elementwise', 's20_archived_gemm_tiles')
    session = session.reorder('s19_archived_elementwise', 's22_archived_bmm_lanes')
    session = session.reorder('s19_archived_elementwise', 's23_archived_misc')
    session = session.reorder('s19_archived_elementwise', 's24_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's26_archived_elementwise')
    session = session.fuse(['s19_archived_elementwise', 's27_archived_elementwise'], via='same_index', name='s27_archived_elementwise_in19', mode='drop', candidate=CANDIDATES['c311d0aa5bb3907e432a53ff52dace107b0f6e02e901659b628710a6bfb2bd1f'])
    session = session.lower('s27_archived_elementwise_in19', 'loop.parallelize', at=[11], integers=[9004, 512])
    session = session.reorder('s51_archived_elementwise', 's52_archived_reduce')
    session = session.reorder('s51_archived_elementwise', 's53_archived_elementwise')
    session = session.reorder('s51_archived_elementwise', 's54_archived_elementwise')
    session = session.fuse(['s51_archived_elementwise', 's55_archived_elementwise'], via='same_index', name='s55_archived_elementwise_in51', mode='drop', candidate=CANDIDATES['270394f8d10e7f0efaca938f87f13bb57f67d13148e3f2aebdf4643807039450'])
    session = session.lower('s55_archived_elementwise_in51', 'loop.parallelize', at=[22], integers=[432, 512])
    session = session.reorder('s54_archived_elementwise', 's55_archived_elementwise_in51')
    session = session.fuse(['s54_archived_elementwise', 's56_archived_elementwise'], via='same_index', name='s56_archived_elementwise_in54', mode='drop', candidate=CANDIDATES['24165e54dd7fc0cf1fc9fa6bb7e13487e66a544760f585df7d418b2a0256ef6c'])
    session = session.lower('s56_archived_elementwise_in54', 'loop.parallelize', at=[22], integers=[432, 512])
    session = session.reorder('s61_archived_elementwise', 's62_archived_gemm_tiles')
    session = session.reorder('s61_archived_elementwise', 's64_archived_bmm_lanes')
    session = session.reorder('s61_archived_elementwise', 's65_archived_misc')
    session = session.reorder('s61_archived_elementwise', 's66_archived_elementwise')
    session = session.reorder('s61_archived_elementwise', 's68_archived_elementwise')
    session = session.fuse(['s61_archived_elementwise', 's69_archived_elementwise'], via='same_index', name='s69_archived_elementwise_in61', mode='drop', candidate=CANDIDATES['d881fba2483b9e8a4d7cdbaf5a5c9b0d7f45a6285bf52cf1bd2a82e72325b15f'])
    session = session.fuse(['s69_archived_elementwise_in61', 's70_archived_elementwise'], via='same_index', name='s70_archived_elementwise_in69', mode='drop', candidate=CANDIDATES['2c297f34be3f56d082054e336641ccdd2a195d905aa291ee3ec47d15207cb461'])
    session = session.lower('s70_archived_elementwise_in69', 'loop.parallelize', at=[18], integers=[9004, 512])
    session = session.fuse(['s77_archived_elementwise', 's78_archived_misc'], via='same_index', name='s78_archived_misc_in77', mode='drop', candidate=CANDIDATES['c0da005ceb4fccdf0d5bb6a9a7855b81a905a10d2c0a413520a4b0d4cc74eedf'])
    session = session.lower('s78_archived_misc_in77', 'loop.parallelize', at=[20], integers=[11760, 256])
    session = session.reorder('s98_archived_elementwise', 's99_archived_reduce')
    session = session.reorder('s98_archived_elementwise', 's100_archived_elementwise')
    session = session.reorder('s98_archived_elementwise', 's101_archived_elementwise')
    session = session.fuse(['s98_archived_elementwise', 's102_archived_elementwise'], via='same_index', name='s102_archived_elementwise_in98', mode='drop', candidate=CANDIDATES['3cca5e868f87c099d07e650c73c1ef733772e9ece515ae2a7a710b39087df3b8'])
    session = session.lower('s102_archived_elementwise_in98', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.reorder('s101_archived_elementwise', 's102_archived_elementwise_in98')
    session = session.fuse(['s101_archived_elementwise', 's103_archived_elementwise'], via='same_index', name='s103_archived_elementwise_in101', mode='drop', candidate=CANDIDATES['a3eb8bff1c74c1534eedac359e6f50e9135135d6526d9f3cf755a82e7616fbd6'])
    session = session.lower('s103_archived_elementwise_in101', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.reorder('s108_archived_elementwise', 's109_archived_gemm_tiles')
    session = session.reorder('s108_archived_elementwise', 's111_archived_bmm_lanes')
    session = session.reorder('s108_archived_elementwise', 's112_archived_misc')
    session = session.reorder('s108_archived_elementwise', 's113_archived_elementwise')
    session = session.reorder('s108_archived_elementwise', 's115_archived_elementwise')
    session = session.fuse(['s108_archived_elementwise', 's116_archived_elementwise'], via='same_index', name='s116_archived_elementwise_in108', mode='drop', candidate=CANDIDATES['5beed079d417e096598d33565d81cebc5bdfd1f9bfa4e45a64a065f2f9fee003'])
    session = session.lower('s116_archived_elementwise_in108', 'loop.parallelize', at=[11], integers=[864, 256])
    session = session.reorder('s140_archived_elementwise', 's141_archived_reduce')
    session = session.reorder('s140_archived_elementwise', 's142_archived_elementwise')
    session = session.reorder('s140_archived_elementwise', 's143_archived_elementwise')
    session = session.fuse(['s140_archived_elementwise', 's144_archived_elementwise'], via='same_index', name='s144_archived_elementwise_in140', mode='drop', candidate=CANDIDATES['a6bf8e17f9c9082363a4300b5b2c52e012e393e3d758bcde6f9652747f724cc6'])
    session = session.lower('s144_archived_elementwise_in140', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.reorder('s143_archived_elementwise', 's144_archived_elementwise_in140')
    session = session.fuse(['s143_archived_elementwise', 's145_archived_elementwise'], via='same_index', name='s145_archived_elementwise_in143', mode='drop', candidate=CANDIDATES['7d87fafa651fe7bc86ef9df45a853d1d0362c5b19cc5f4ffe7ef3a443db5770e'])
    session = session.lower('s145_archived_elementwise_in143', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.reorder('s150_archived_elementwise', 's151_archived_gemm_tiles')
    session = session.reorder('s150_archived_elementwise', 's153_archived_bmm_lanes')
    session = session.reorder('s150_archived_elementwise', 's154_archived_misc')
    session = session.reorder('s150_archived_elementwise', 's155_archived_elementwise')
    session = session.reorder('s150_archived_elementwise', 's157_archived_elementwise')
    session = session.fuse(['s150_archived_elementwise', 's158_archived_elementwise'], via='same_index', name='s158_archived_elementwise_in150', mode='drop', candidate=CANDIDATES['ab718e49a30e40fe0bcbd4f58d248e1b2345e44adb61efd19a79692db0e07510'])
    session = session.fuse(['s158_archived_elementwise_in150', 's159_archived_elementwise'], via='same_index', name='s159_archived_elementwise_in158', mode='drop', candidate=CANDIDATES['141439df4a9061819067341bba9dc24319db3a68b8ea68ce88a72c8f677c8821'])
    session = session.lower('s159_archived_elementwise_in158', 'loop.parallelize', at=[18], integers=[864, 256])
    session = session.fuse(['s166_archived_elementwise', 's167_archived_misc'], via='same_index', name='s167_archived_misc_in166', mode='drop', candidate=CANDIDATES['32fcc843e2c3326ac884a3dcb0b6128403649879076d639df17da46943ab430e'])
    session = session.lower('s167_archived_misc_in166', 'loop.parallelize', at=[20], integers=[11760, 128])
    session = session.reorder('s187_archived_elementwise', 's188_archived_reduce')
    session = session.reorder('s187_archived_elementwise', 's189_archived_elementwise')
    session = session.reorder('s187_archived_elementwise', 's190_archived_elementwise')
    session = session.fuse(['s187_archived_elementwise', 's191_archived_elementwise'], via='same_index', name='s191_archived_elementwise_in187', mode='drop', candidate=CANDIDATES['0a3fa65e07ea59534b2b35a9eb810afcab133170758faa4462dac6b971d704af'])
    session = session.lower('s191_archived_elementwise_in187', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s190_archived_elementwise', 's191_archived_elementwise_in187')
    session = session.fuse(['s190_archived_elementwise', 's192_archived_elementwise'], via='same_index', name='s192_archived_elementwise_in190', mode='drop', candidate=CANDIDATES['7d27bb12324ec472995e2ee72091cdddc6b04ad7aa2c2c5b210f2e4fa0c873bf'])
    session = session.lower('s192_archived_elementwise_in190', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s197_archived_elementwise', 's198_archived_gemm_tiles')
    session = session.reorder('s197_archived_elementwise', 's200_archived_bmm_lanes')
    session = session.reorder('s197_archived_elementwise', 's201_archived_misc')
    session = session.reorder('s197_archived_elementwise', 's202_archived_elementwise')
    session = session.reorder('s197_archived_elementwise', 's204_archived_elementwise')
    session = session.fuse(['s197_archived_elementwise', 's205_archived_elementwise'], via='same_index', name='s205_archived_elementwise_in197', mode='drop', candidate=CANDIDATES['ac4157f5953243a777210b3bad4afe625aceb910dc7de9eb5290372e8b937b1c'])
    session = session.lower('s205_archived_elementwise_in197', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.reorder('s229_archived_elementwise', 's230_archived_reduce')
    session = session.reorder('s229_archived_elementwise', 's231_archived_elementwise')
    session = session.reorder('s229_archived_elementwise', 's232_archived_elementwise')
    session = session.fuse(['s229_archived_elementwise', 's233_archived_elementwise'], via='same_index', name='s233_archived_elementwise_in229', mode='drop', candidate=CANDIDATES['fcbf44a2ce501e68a7fd7174e8f882a4265ede4c94f63baf888167b8fa36f152'])
    session = session.lower('s233_archived_elementwise_in229', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s232_archived_elementwise', 's233_archived_elementwise_in229')
    session = session.fuse(['s232_archived_elementwise', 's234_archived_elementwise'], via='same_index', name='s234_archived_elementwise_in232', mode='drop', candidate=CANDIDATES['97b91500b783ffed1943d144d5894274a2f439d04d939f358246e6af2e43c2f9'])
    session = session.lower('s234_archived_elementwise_in232', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s239_archived_elementwise', 's240_archived_gemm_tiles')
    session = session.reorder('s239_archived_elementwise', 's242_archived_bmm_lanes')
    session = session.reorder('s239_archived_elementwise', 's243_archived_misc')
    session = session.reorder('s239_archived_elementwise', 's244_archived_elementwise')
    session = session.reorder('s239_archived_elementwise', 's246_archived_elementwise')
    session = session.fuse(['s239_archived_elementwise', 's247_archived_elementwise'], via='same_index', name='s247_archived_elementwise_in239', mode='drop', candidate=CANDIDATES['21e040c4af5c82fe28dbad7ffaad703ed3cd89086cbaddcde1affad5b87fe6cf'])
    session = session.fuse(['s247_archived_elementwise_in239', 's248_archived_elementwise'], via='same_index', name='s248_archived_elementwise_in247', mode='drop', candidate=CANDIDATES['5238a389cb1b41f923b55ec0f611f81a337e86d7658736368a5ad5dd5e7785b8'])
    session = session.lower('s248_archived_elementwise_in247', 'loop.parallelize', at=[18], integers=[1728, 256])
    session = session.fuse(['s255_archived_elementwise', 's256_archived_misc'], via='same_index', name='s256_archived_misc_in255', mode='drop', candidate=CANDIDATES['1eccd1e42bc2c6beb34e15458f81bb74125ea88ba778c2d8370a52e0c8786b39'])
    session = session.lower('s256_archived_misc_in255', 'loop.parallelize', at=[20], integers=[5880, 128])
    session = session.reorder('s272_archived_elementwise', 's273_archived_reduce')
    session = session.reorder('s272_archived_elementwise', 's274_archived_elementwise')
    session = session.reorder('s272_archived_elementwise', 's275_archived_elementwise')
    session = session.fuse(['s272_archived_elementwise', 's276_archived_elementwise'], via='same_index', name='s276_archived_elementwise_in272', mode='drop', candidate=CANDIDATES['a21e2b1e4915a38300a13713ed4dde2c4594d2c77a16e2a6ebb994422724aa9e'])
    session = session.lower('s276_archived_elementwise_in272', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s275_archived_elementwise', 's276_archived_elementwise_in272')
    session = session.fuse(['s275_archived_elementwise', 's277_archived_elementwise'], via='same_index', name='s277_archived_elementwise_in275', mode='drop', candidate=CANDIDATES['53c39481459cc50fdc063688acac6cbe33d6443157dffc66b37c87d51c6bbec1'])
    session = session.lower('s277_archived_elementwise_in275', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s282_archived_elementwise', 's283_archived_gemm_tiles')
    session = session.reorder('s282_archived_elementwise', 's285_archived_bmm_lanes')
    session = session.reorder('s282_archived_elementwise', 's286_archived_misc')
    session = session.reorder('s282_archived_elementwise', 's287_archived_elementwise')
    session = session.reorder('s282_archived_elementwise', 's289_archived_elementwise')
    session = session.fuse(['s282_archived_elementwise', 's290_archived_elementwise'], via='same_index', name='s290_archived_elementwise_in282', mode='drop', candidate=CANDIDATES['5dddb66eeebe882e28c4a4192cb30d35d4860aec8fa6a2f029e48703d69d13d1'])
    session = session.lower('s290_archived_elementwise_in282', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.reorder('s314_archived_elementwise', 's315_archived_reduce')
    session = session.reorder('s314_archived_elementwise', 's316_archived_elementwise')
    session = session.reorder('s314_archived_elementwise', 's317_archived_elementwise')
    session = session.fuse(['s314_archived_elementwise', 's318_archived_elementwise'], via='same_index', name='s318_archived_elementwise_in314', mode='drop', candidate=CANDIDATES['784cc876b104db1e330da3c7a34482e35c08eab6e7ea24edd5c0b906c6778c11'])
    session = session.lower('s318_archived_elementwise_in314', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s317_archived_elementwise', 's318_archived_elementwise_in314')
    session = session.fuse(['s317_archived_elementwise', 's319_archived_elementwise'], via='same_index', name='s319_archived_elementwise_in317', mode='drop', candidate=CANDIDATES['2b48471763cefb8eec715e46b6c9946dfe6dc7fa50631c4e7b43e044a5059119'])
    session = session.lower('s319_archived_elementwise_in317', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s324_archived_elementwise', 's325_archived_gemm_tiles')
    session = session.reorder('s324_archived_elementwise', 's327_archived_bmm_lanes')
    session = session.reorder('s324_archived_elementwise', 's328_archived_misc')
    session = session.reorder('s324_archived_elementwise', 's329_archived_elementwise')
    session = session.reorder('s324_archived_elementwise', 's331_archived_elementwise')
    session = session.fuse(['s324_archived_elementwise', 's332_archived_elementwise'], via='same_index', name='s332_archived_elementwise_in324', mode='drop', candidate=CANDIDATES['eda86af960f6ba899c9e89202d4042508da907dced3b5c9394224414a1275491'])
    session = session.fuse(['s332_archived_elementwise_in324', 's333_archived_elementwise'], via='same_index', name='s333_archived_elementwise_in332', mode='drop', candidate=CANDIDATES['46fec9d25980428fe86f1a75ce02ed564731824c3af2a98af8b3aff3ec359556'])
    session = session.lower('s333_archived_elementwise_in332', 'loop.parallelize', at=[18], integers=[1728, 256])
    session = session.fuse(['s340_archived_elementwise', 's341_archived_misc'], via='same_index', name='s341_archived_misc_in340', mode='drop', candidate=CANDIDATES['ab217505fcda543dc830762bbde850319a2480a891dad4912be075a19c65d5d7'])
    session = session.lower('s341_archived_misc_in340', 'loop.parallelize', at=[20], integers=[5880, 128])
    session = session.reorder('s357_archived_elementwise', 's358_archived_reduce')
    session = session.reorder('s357_archived_elementwise', 's359_archived_elementwise')
    session = session.reorder('s357_archived_elementwise', 's360_archived_elementwise')
    session = session.fuse(['s357_archived_elementwise', 's361_archived_elementwise'], via='same_index', name='s361_archived_elementwise_in357', mode='drop', candidate=CANDIDATES['65203aebcc4fc1592304c4f1bb7114f7f829d9d96def1c4667cb806e36cb4baa'])
    session = session.lower('s361_archived_elementwise_in357', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s360_archived_elementwise', 's361_archived_elementwise_in357')
    session = session.fuse(['s360_archived_elementwise', 's362_archived_elementwise'], via='same_index', name='s362_archived_elementwise_in360', mode='drop', candidate=CANDIDATES['88fab6f2181f5c1ff836b379a4116aadeb97c5067d6a8d8d5a08387d8260069f'])
    session = session.lower('s362_archived_elementwise_in360', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s367_archived_elementwise', 's368_archived_gemm_tiles')
    session = session.reorder('s367_archived_elementwise', 's370_archived_bmm_lanes')
    session = session.reorder('s367_archived_elementwise', 's371_archived_misc')
    session = session.reorder('s367_archived_elementwise', 's372_archived_elementwise')
    session = session.reorder('s367_archived_elementwise', 's374_archived_elementwise')
    session = session.fuse(['s367_archived_elementwise', 's375_archived_elementwise'], via='same_index', name='s375_archived_elementwise_in367', mode='drop', candidate=CANDIDATES['40afdc4f2248f38697d7996b5f8eae8462a5a3505e65c4254aa72f3583e03c55'])
    session = session.lower('s375_archived_elementwise_in367', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.reorder('s399_archived_elementwise', 's400_archived_reduce')
    session = session.reorder('s399_archived_elementwise', 's401_archived_elementwise')
    session = session.reorder('s399_archived_elementwise', 's402_archived_elementwise')
    session = session.fuse(['s399_archived_elementwise', 's403_archived_elementwise'], via='same_index', name='s403_archived_elementwise_in399', mode='drop', candidate=CANDIDATES['31c82ab61ba804fd9efc7f058f09149163fbfeb188dfd4f1bd1773229f0f119e'])
    session = session.lower('s403_archived_elementwise_in399', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s402_archived_elementwise', 's403_archived_elementwise_in399')
    session = session.fuse(['s402_archived_elementwise', 's404_archived_elementwise'], via='same_index', name='s404_archived_elementwise_in402', mode='drop', candidate=CANDIDATES['93c60c10ec31a181b168c16ce707685808b932d71f1b4468e10c13ef832983e7'])
    session = session.lower('s404_archived_elementwise_in402', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.reorder('s409_archived_elementwise', 's410_archived_gemm_tiles')
    session = session.reorder('s409_archived_elementwise', 's412_archived_bmm_lanes')
    session = session.reorder('s409_archived_elementwise', 's413_archived_misc')
    session = session.reorder('s409_archived_elementwise', 's414_archived_elementwise')
    session = session.reorder('s409_archived_elementwise', 's416_archived_elementwise')
    session = session.fuse(['s409_archived_elementwise', 's417_archived_elementwise'], via='same_index', name='s417_archived_elementwise_in409', mode='drop', candidate=CANDIDATES['b14a8aa7b2ba98b53bd0e8115e39fac8ff2bc31d89d543103d21c74a3dfbff34'])
    session = session.fuse(['s417_archived_elementwise_in409', 's418_archived_elementwise'], via='same_index', name='s418_archived_elementwise_in417', mode='drop', candidate=CANDIDATES['03d5bd97cce088f0ad295b704bddac5356160290fbee7848343acfe6b8c523a8'])
    session = session.lower('s418_archived_elementwise_in417', 'loop.parallelize', at=[18], integers=[1728, 256])
    session = session.fuse(['s425_archived_elementwise', 's426_archived_misc'], via='same_index', name='s426_archived_misc_in425', mode='drop', candidate=CANDIDATES['7a72c3a441fe9ef06487edfcbbb3afd8870b0391408ea20cf79ed59c2f68d67a'])
    session = session.lower('s426_archived_misc_in425', 'loop.parallelize', at=[20], integers=[5880, 128])
    session = session.reorder('s445_archived_elementwise', 's446_archived_reduce')
    session = session.reorder('s445_archived_elementwise', 's447_archived_elementwise')
    session = session.reorder('s445_archived_elementwise', 's448_archived_elementwise')
    session = session.fuse(['s445_archived_elementwise', 's449_archived_elementwise'], via='same_index', name='s449_archived_elementwise_in445', mode='drop', candidate=CANDIDATES['ac4d220d1c35c19ef18e6247698658c7bd9a01841540da1d370b5983dad253b9'])
    session = session.lower('s449_archived_elementwise_in445', 'loop.parallelize', at=[22], integers=[1470, 256])
    session = session.reorder('s448_archived_elementwise', 's449_archived_elementwise_in445')
    session = session.fuse(['s448_archived_elementwise', 's450_archived_elementwise'], via='same_index', name='s450_archived_elementwise_in448', mode='drop', candidate=CANDIDATES['d8a946910b15d3077d796ab1295fb738ad24e42b5005a61480d0e838f16d98a5'])
    session = session.lower('s450_archived_elementwise_in448', 'loop.parallelize', at=[22], integers=[1470, 256])
    session = session.reorder('s455_archived_elementwise', 's456_archived_gemm_tiles')
    session = session.reorder('s455_archived_elementwise', 's458_archived_bmm_lanes')
    session = session.reorder('s455_archived_elementwise', 's459_archived_misc')
    session = session.reorder('s455_archived_elementwise', 's460_archived_elementwise')
    session = session.reorder('s455_archived_elementwise', 's462_archived_elementwise')
    session = session.fuse(['s455_archived_elementwise', 's463_archived_elementwise'], via='same_index', name='s463_archived_elementwise_in455', mode='drop', candidate=CANDIDATES['aebb898109af067a258ce51138e6786301aadd9eac3228b480f9345664ebf4e6'])
    session = session.lower('s463_archived_elementwise_in455', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.reorder('s484_archived_elementwise', 's485_archived_reduce')
    session = session.reorder('s484_archived_elementwise', 's486_archived_elementwise')
    session = session.reorder('s484_archived_elementwise', 's487_archived_elementwise')
    session = session.fuse(['s484_archived_elementwise', 's488_archived_elementwise'], via='same_index', name='s488_archived_elementwise_in484', mode='drop', candidate=CANDIDATES['23b922a20a1fda92281f7a61c3df9f3ae60cc091df79b136229b4eee4a83549e'])
    session = session.lower('s488_archived_elementwise_in484', 'loop.parallelize', at=[22], integers=[1470, 256])
    session = session.reorder('s487_archived_elementwise', 's488_archived_elementwise_in484')
    session = session.fuse(['s487_archived_elementwise', 's489_archived_elementwise'], via='same_index', name='s489_archived_elementwise_in487', mode='drop', candidate=CANDIDATES['bedd8f75999b8e4227240234ff83732bdc8115c2536b0ac6ac0b30d15d754889'])
    session = session.lower('s489_archived_elementwise_in487', 'loop.parallelize', at=[22], integers=[1470, 256])
    session = session.reorder('s494_archived_elementwise', 's495_archived_gemm_tiles')
    session = session.reorder('s494_archived_elementwise', 's497_archived_bmm_lanes')
    session = session.reorder('s494_archived_elementwise', 's498_archived_misc')
    session = session.reorder('s494_archived_elementwise', 's499_archived_elementwise')
    session = session.reorder('s494_archived_elementwise', 's501_archived_elementwise')
    session = session.fuse(['s494_archived_elementwise', 's502_archived_elementwise'], via='same_index', name='s502_archived_elementwise_in494', mode='drop', candidate=CANDIDATES['3403ee5f0012006946f70a6ee3cab55303bd14c746722d19138377da7d2f5702'])
    session = session.lower('s502_archived_elementwise_in494', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[5880, 256])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.split_tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_1', 'loop.map_output_folds', at=[7], integers=[980, 32])
    session = session.lower('s2_archived_layernorm_apply_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.parallelize', at=[3], integers=[2940, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 512])
    session = session.lower('s4_archived_misc', 'loop.parallelize', at=[2], integers=[1, 512])
    session = session.lower('s5_archived_cat', 'loop.parallelize', at=[6], integers=[432, 256])
    session = session.lower('s6_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[735], policy='a100-tf32-mma/v1')
    session = session.lower('s7_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[3], integers=[368, 256])
    session = session.lower('s10_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[3], integers=[368, 256])
    session = session.lower('s15_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 49])
    session = session.lower('s16_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s17_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s18_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s20_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s22_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s22_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[5, 1, 42, 3])
    session = session.lower('s23_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s24_archived_elementwise', 'loop.parallelize', at=[10], integers=[29, 256])
    session = session.lower('s26_archived_elementwise', 'loop.parallelize', at=[3], integers=[29, 256])
    session = session.lower('s28_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s28_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 36, 7])
    session = session.lower('s28_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s29_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[9004, 128])
    session = session.lower('s29_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s30_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 512])
    session = session.lower('s31_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s31_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 32])
    session = session.lower('s32_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 512])
    session = session.lower('s33_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 512])
    session = session.lower('s35_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s37_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s38_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s39_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s40_archived_gemm_splitk_0', 'contraction.split_tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s40_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s40_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s40_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[23520, 128])
    session = session.lower('s41_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s43_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s44_archived_misc', 'loop.parallelize', at=[8], integers=[11760, 256])
    session = session.lower('s45_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 512])
    session = session.lower('s46_archived_misc', 'loop.parallelize', at=[2], integers=[1, 512])
    session = session.lower('s47_archived_cat', 'loop.parallelize', at=[6], integers=[432, 256])
    session = session.lower('s48_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[735], policy='a100-tf32-mma/v1')
    session = session.lower('s49_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s50_archived_elementwise', 'loop.parallelize', at=[3], integers=[368, 256])
    session = session.lower('s52_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s53_archived_elementwise', 'loop.parallelize', at=[3], integers=[368, 256])
    session = session.lower('s57_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 49])
    session = session.lower('s58_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s59_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s60_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s62_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s64_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s64_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[5, 1, 42, 3])
    session = session.lower('s65_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[10], integers=[29, 256])
    session = session.lower('s68_archived_elementwise', 'loop.parallelize', at=[3], integers=[29, 256])
    session = session.lower('s71_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s71_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 36, 7])
    session = session.lower('s71_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s72_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[9004, 128])
    session = session.lower('s72_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s73_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 512])
    session = session.lower('s74_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s74_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 32])
    session = session.lower('s75_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 512])
    session = session.lower('s76_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s81_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s82_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s83_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s84_archived_gemm_splitk_0', 'contraction.split_tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s84_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s84_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s84_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[23520, 128])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s87_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s88_archived_cat', 'loop.parallelize', at=[9], integers=[11760, 256])
    session = session.lower('s89_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s90_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s92_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s93_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s94_archived_cat', 'loop.parallelize', at=[6], integers=[5, 128])
    session = session.lower('s95_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s96_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s97_archived_elementwise', 'loop.parallelize', at=[3], integers=[184, 256])
    session = session.lower('s99_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s100_archived_elementwise', 'loop.parallelize', at=[3], integers=[184, 256])
    session = session.lower('s104_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 8, 32])
    session = session.lower('s105_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s106_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s107_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s109_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s111_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s112_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s113_archived_elementwise', 'loop.parallelize', at=[10], integers=[57, 256])
    session = session.lower('s115_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 512])
    session = session.lower('s117_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s117_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 18, 7])
    session = session.lower('s117_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s117_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s117_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s117_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[368, 1, 128, 1])
    session = session.lower('s118_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s118_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s119_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.lower('s120_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[47040, 1, 1, 32])
    session = session.lower('s121_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s122_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s123_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s124_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s126_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s127_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[372], policy='a100-tf32-mma/v1')
    session = session.lower('s128_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s129_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s130_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s132_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s133_archived_misc', 'loop.parallelize', at=[8], integers=[11760, 128])
    session = session.lower('s134_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s135_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s136_archived_cat', 'loop.parallelize', at=[6], integers=[5, 128])
    session = session.lower('s137_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s138_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s139_archived_elementwise', 'loop.parallelize', at=[3], integers=[184, 256])
    session = session.lower('s141_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s142_archived_elementwise', 'loop.parallelize', at=[3], integers=[184, 256])
    session = session.lower('s146_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 8, 32])
    session = session.lower('s147_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s148_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s149_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s151_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s153_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s154_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s155_archived_elementwise', 'loop.parallelize', at=[10], integers=[57, 256])
    session = session.lower('s157_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 512])
    session = session.lower('s160_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s160_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 18, 7])
    session = session.lower('s160_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s160_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s160_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s160_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[368, 1, 128, 1])
    session = session.lower('s161_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s161_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s162_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.lower('s163_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[47040, 1, 1, 32])
    session = session.lower('s164_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s165_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s168_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s170_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s171_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[372], policy='a100-tf32-mma/v1')
    session = session.lower('s172_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s173_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s174_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s176_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s177_archived_cat', 'loop.parallelize', at=[9], integers=[5880, 256])
    session = session.lower('s178_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s179_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s181_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s182_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s183_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s184_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s185_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s186_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s188_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s189_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s193_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s194_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s195_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s196_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s198_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s200_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s201_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s202_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s204_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s206_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s206_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s207_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s208_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s209_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s210_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s211_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s212_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s213_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s215_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s216_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s217_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s218_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s219_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s221_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s222_archived_misc', 'loop.parallelize', at=[8], integers=[5880, 128])
    session = session.lower('s223_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s224_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s225_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s226_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s227_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s228_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s230_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s231_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s235_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s236_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s237_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s238_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s240_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s242_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s243_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s244_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s246_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s249_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s249_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s250_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s251_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s252_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s253_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s254_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s257_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s259_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s260_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s261_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s262_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s263_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s265_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s266_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s267_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s268_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s269_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s270_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s271_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s273_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s274_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s278_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s279_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s280_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s281_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s283_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s285_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s286_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s287_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s289_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s291_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s291_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s292_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s293_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s294_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s295_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s296_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s297_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s298_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s300_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s301_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s302_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s303_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s304_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s306_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s307_archived_misc', 'loop.parallelize', at=[8], integers=[5880, 128])
    session = session.lower('s308_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s309_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s310_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s311_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s312_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s313_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s315_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s316_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s320_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s321_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s322_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s323_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s325_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s327_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s328_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s329_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s331_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s334_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s334_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s335_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s336_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s337_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s338_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s339_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s342_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s344_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s345_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s346_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s347_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s348_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s350_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s351_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s352_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s353_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s354_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s355_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s356_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s358_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s359_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s363_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s364_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s365_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s366_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s368_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s370_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s371_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s372_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s374_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s376_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s376_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s377_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s378_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s379_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s380_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s381_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s382_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s383_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s385_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s386_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s387_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s388_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s389_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s391_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s392_archived_misc', 'loop.parallelize', at=[8], integers=[5880, 128])
    session = session.lower('s393_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s394_archived_misc', 'loop.parallelize', at=[2], integers=[2, 256])
    session = session.lower('s395_archived_cat', 'loop.parallelize', at=[6], integers=[864, 128])
    session = session.lower('s396_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[144], policy='a100-tf32-mma/v1')
    session = session.lower('s397_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s398_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s400_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s401_archived_elementwise', 'loop.parallelize', at=[3], integers=[92, 256])
    session = session.lower('s405_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 4, 32])
    session = session.lower('s406_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s407_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s408_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s410_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s412_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s413_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s414_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s416_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s419_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s419_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[184, 1, 128, 1])
    session = session.lower('s420_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 512])
    session = session.lower('s421_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower('s422_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s423_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s424_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s427_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s429_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s430_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[192], policy='a100-tf32-mma/v1')
    session = session.lower('s431_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s432_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s433_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s435_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s436_archived_cat', 'loop.parallelize', at=[9], integers=[2940, 256])
    session = session.lower('s437_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s438_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s440_archived_misc', 'loop.parallelize', at=[2], integers=[3, 256])
    session = session.lower('s441_archived_cat', 'loop.parallelize', at=[6], integers=[9, 256])
    session = session.lower('s442_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[72], policy='a100-tf32-mma/v1')
    session = session.lower('s443_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s444_archived_elementwise', 'loop.parallelize', at=[3], integers=[46, 256])
    session = session.lower('s446_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s447_archived_elementwise', 'loop.parallelize', at=[3], integers=[46, 256])
    session = session.lower('s451_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 2, 32])
    session = session.lower('s452_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s453_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s454_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s456_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s458_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[169, 1, 1, 24])
    session = session.lower('s459_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s460_archived_elementwise', 'loop.parallelize', at=[10], integers=[226, 256])
    session = session.lower('s462_archived_elementwise', 'loop.parallelize', at=[3], integers=[1728, 1024])
    session = session.lower('s464_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 4], strings=['single'])
    session = session.lower('s466_archived_elementwise', 'loop.parallelize', at=[11], integers=[1470, 256])
    session = session.lower('s467_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 1, 32])
    session = session.lower('s468_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s469_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s470_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s472_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s473_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[96], policy='a100-tf32-mma/v1')
    session = session.lower('s474_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 256])
    session = session.lower('s475_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s476_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s478_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s479_archived_misc', 'loop.parallelize', at=[2], integers=[3, 256])
    session = session.lower('s480_archived_cat', 'loop.parallelize', at=[6], integers=[9, 256])
    session = session.lower('s481_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[72], policy='a100-tf32-mma/v1')
    session = session.lower('s482_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s483_archived_elementwise', 'loop.parallelize', at=[3], integers=[46, 256])
    session = session.lower('s485_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s486_archived_elementwise', 'loop.parallelize', at=[3], integers=[46, 256])
    session = session.lower('s490_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 2, 2, 32])
    session = session.lower('s491_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s492_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s493_archived_elementwise', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s495_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s497_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[169, 1, 1, 24])
    session = session.lower('s498_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s499_archived_elementwise', 'loop.parallelize', at=[10], integers=[226, 256])
    session = session.lower('s501_archived_elementwise', 'loop.parallelize', at=[3], integers=[1728, 1024])
    session = session.lower('s503_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 4], strings=['single'])
    session = session.lower('s505_archived_elementwise', 'loop.parallelize', at=[11], integers=[1470, 256])
    session = session.lower('s506_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 1, 32])
    session = session.lower('s507_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s508_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s509_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s511_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s512_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[96], policy='a100-tf32-mma/v1')
    session = session.lower('s513_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 256])
    session = session.lower('s514_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s515_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s517_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s518_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s520_archived_reduce', 'loop.map_output_folds_tiled', at=[11], integers=[1, 512, 15], strings=['static_launch'])
    session = session.lower('s521_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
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
