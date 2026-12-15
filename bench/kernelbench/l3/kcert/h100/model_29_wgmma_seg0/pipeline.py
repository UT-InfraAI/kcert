"""KCert pass schedule for l3_model_29 (h100@v0, model_29_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1', 'tf32-rne/v1')

CANDIDATES: dict[str, str] = {
    '760deeda32f4ec465e687292e384a79cb98e43d6ed630f700e4da6a1dd53dd9a': """\
module {
  func.func @s6_archived_elementwise_in5(%v0: memref<3010560xf32>, %v1: memref<3010560xf32>, %v2: index, %v3: memref<3010560xf32>, %v4: memref<3010560xf32>, %v5: index) {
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
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 3 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 96 : index
    %v25 = arith.constant 640 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 4704 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v24 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v25 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v9 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v9 : index
      %v52 = arith.muli %v51, %v15 : index
      %v53 = arith.divui %v43, %v14 : index
      %v54 = arith.remui %v53, %v10 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<3010560xf32>
      memref.store %v67, %v4[%v28] : memref<3010560xf32>
    }
    return
  }
}
""",
    'a08ac5af1d3ebe1851f28cd16d3a94c212ad0a5b1b14ccb0c48b05b2a12eb01a': """\
module {
  func.func @s9_archived_elementwise_in8(%v0: memref<3010560xf32>, %v1: memref<3010560xf32>, %v2: index, %v3: memref<3010560xf32>, %v4: memref<3010560xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 3 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 96 : index
    %v14 = arith.constant 640 : index
    %v15 = arith.constant 1568 : index
    %v16 = arith.constant 4704 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 7 : index
    %v21 = arith.constant 8 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 96 : index
    %v24 = arith.constant 672 : index
    %v25 = arith.constant 4704 : index
    %v26 = arith.constant 5376 : index
    %v27 = arith.constant 37632 : index
    %v28 = arith.constant 301056 : index
    scf.for %v29 = %v17 to %v6 step %v18 {
      %v30 = arith.addi %v29, %v17 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v19 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v20 : index
      %v35 = arith.muli %v34, %v23 : index
      %v36 = arith.divui %v29, %v24 : index
      %v37 = arith.remui %v36, %v21 : index
      %v38 = arith.muli %v37, %v25 : index
      %v39 = arith.divui %v29, %v26 : index
      %v40 = arith.remui %v39, %v20 : index
      %v41 = arith.muli %v40, %v24 : index
      %v42 = arith.divui %v29, %v27 : index
      %v43 = arith.remui %v42, %v21 : index
      %v44 = arith.muli %v43, %v27 : index
      %v45 = arith.divui %v29, %v28 : index
      %v46 = arith.remui %v45, %v22 : index
      %v47 = arith.muli %v46, %v28 : index
      %v48 = arith.addi %v32, %v35 : index
      %v49 = arith.addi %v48, %v38 : index
      %v50 = arith.addi %v49, %v41 : index
      %v51 = arith.addi %v50, %v44 : index
      %v52 = arith.addi %v51, %v47 : index
      %v53 = arith.addi %v52, %v7 : index
      %v54 = arith.remui %v53, %v11 : index
      %v55 = arith.muli %v54, %v9 : index
      %v56 = arith.divui %v52, %v11 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v15 : index
      %v59 = arith.divui %v52, %v13 : index
      %v60 = arith.remui %v59, %v12 : index
      %v61 = arith.muli %v60, %v11 : index
      %v62 = arith.divui %v52, %v16 : index
      %v63 = arith.remui %v62, %v14 : index
      %v64 = arith.muli %v63, %v16 : index
      %v65 = arith.addi %v55, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = arith.addi %v66, %v64 : index
      %v68 = memref.load %v0[%v67] : memref<3010560xf32>
      %v69 = memref.load %v4[%v29] : memref<3010560xf32>
      %v70 = memref.load %v4[%v29] : memref<3010560xf32>
      %v71 = arith.addf %v70, %v68 : f32
      memref.store %v71, %v5[%v29] : memref<3010560xf32>
    }
    return
  }
}
""",
    '6d05bc15b05822866e3f169f71ef6483cb5fda18505c4ac494ffe4fba5ecc471': """\
module {
  func.func @s21_archived_elementwise_in20(%v0: memref<3810240xf32>, %v1: memref<3810240xf32>, %v2: index, %v3: memref<3810240xf32>, %v4: memref<3810240xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 7 : index
    %v10 = arith.constant 9 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 96 : index
    %v13 = arith.constant 672 : index
    %v14 = arith.constant 4704 : index
    %v15 = arith.constant 6048 : index
    %v16 = arith.constant 42336 : index
    %v17 = arith.constant 381024 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 3 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 96 : index
    %v25 = arith.constant 810 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 4704 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v24 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v25 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v9 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v9 : index
      %v52 = arith.muli %v51, %v15 : index
      %v53 = arith.divui %v43, %v14 : index
      %v54 = arith.remui %v53, %v10 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<3810240xf32>
      memref.store %v67, %v4[%v28] : memref<3810240xf32>
    }
    return
  }
}
""",
    '91417a46ccdcc2ff6b6b4fd053f413f50e551c2f9854a8c0d7d774083ec035c0': """\
module {
  func.func @s24_archived_elementwise_in23(%v0: memref<3810240xf32>, %v1: memref<3810240xf32>, %v2: index, %v3: memref<3810240xf32>, %v4: memref<3810240xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 3 : index
    %v10 = arith.constant 32 : index
    %v11 = arith.constant 49 : index
    %v12 = arith.constant 96 : index
    %v13 = arith.constant 810 : index
    %v14 = arith.constant 1568 : index
    %v15 = arith.constant 4704 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 7 : index
    %v20 = arith.constant 9 : index
    %v21 = arith.constant 10 : index
    %v22 = arith.constant 96 : index
    %v23 = arith.constant 672 : index
    %v24 = arith.constant 4704 : index
    %v25 = arith.constant 6048 : index
    %v26 = arith.constant 42336 : index
    %v27 = arith.constant 381024 : index
    scf.for %v28 = %v16 to %v5 step %v17 {
      %v29 = arith.addi %v28, %v16 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v19 : index
      %v34 = arith.muli %v33, %v22 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v20 : index
      %v37 = arith.muli %v36, %v24 : index
      %v38 = arith.divui %v28, %v25 : index
      %v39 = arith.remui %v38, %v19 : index
      %v40 = arith.muli %v39, %v23 : index
      %v41 = arith.divui %v28, %v26 : index
      %v42 = arith.remui %v41, %v20 : index
      %v43 = arith.muli %v42, %v26 : index
      %v44 = arith.divui %v28, %v27 : index
      %v45 = arith.remui %v44, %v21 : index
      %v46 = arith.muli %v45, %v27 : index
      %v47 = arith.addi %v31, %v34 : index
      %v48 = arith.addi %v47, %v37 : index
      %v49 = arith.addi %v48, %v40 : index
      %v50 = arith.addi %v49, %v43 : index
      %v51 = arith.addi %v50, %v46 : index
      %v52 = arith.addi %v51, %v6 : index
      %v53 = arith.remui %v52, %v10 : index
      %v54 = arith.muli %v53, %v8 : index
      %v55 = arith.divui %v51, %v10 : index
      %v56 = arith.remui %v55, %v9 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v51, %v12 : index
      %v59 = arith.remui %v58, %v11 : index
      %v60 = arith.muli %v59, %v10 : index
      %v61 = arith.divui %v51, %v15 : index
      %v62 = arith.remui %v61, %v13 : index
      %v63 = arith.muli %v62, %v15 : index
      %v64 = arith.addi %v54, %v57 : index
      %v65 = arith.addi %v64, %v60 : index
      %v66 = arith.addi %v65, %v63 : index
      %v67 = memref.load %v0[%v66] : memref<3810240xf32>
      memref.store %v67, %v4[%v28] : memref<3810240xf32>
    }
    return
  }
}
""",
    '0b18412ed765f2008eb5a3941e58abc0a0f9c6be47027cadafc883b3fffa0c05': """\
module {
  func.func @s40_archived_elementwise_in39(%v0: memref<1505280xf32>, %v1: memref<1505280xf32>, %v2: index, %v3: memref<1505280xf32>, %v4: memref<1505280xf32>, %v5: index) {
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
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 6 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 160 : index
    %v25 = arith.constant 192 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 9408 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v24 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<1505280xf32>
      memref.store %v67, %v4[%v28] : memref<1505280xf32>
    }
    return
  }
}
""",
    '26aa45a031e7d4da169e2cf488d0f48de08f0ced0d2a2efed88a0468c48f0883': """\
module {
  func.func @s43_archived_elementwise_in42(%v0: memref<1505280xf32>, %v1: memref<1505280xf32>, %v2: index, %v3: memref<1505280xf32>, %v4: memref<1505280xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 6 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 49 : index
    %v13 = arith.constant 160 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 1568 : index
    %v16 = arith.constant 9408 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 4 : index
    %v21 = arith.constant 7 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 192 : index
    %v24 = arith.constant 1344 : index
    %v25 = arith.constant 5376 : index
    %v26 = arith.constant 9408 : index
    %v27 = arith.constant 37632 : index
    %v28 = arith.constant 150528 : index
    scf.for %v29 = %v17 to %v6 step %v18 {
      %v30 = arith.addi %v29, %v17 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v19 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v21 : index
      %v35 = arith.muli %v34, %v23 : index
      %v36 = arith.divui %v29, %v24 : index
      %v37 = arith.remui %v36, %v20 : index
      %v38 = arith.muli %v37, %v26 : index
      %v39 = arith.divui %v29, %v25 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v24 : index
      %v42 = arith.divui %v29, %v27 : index
      %v43 = arith.remui %v42, %v20 : index
      %v44 = arith.muli %v43, %v27 : index
      %v45 = arith.divui %v29, %v28 : index
      %v46 = arith.remui %v45, %v22 : index
      %v47 = arith.muli %v46, %v28 : index
      %v48 = arith.addi %v32, %v35 : index
      %v49 = arith.addi %v48, %v38 : index
      %v50 = arith.addi %v49, %v41 : index
      %v51 = arith.addi %v50, %v44 : index
      %v52 = arith.addi %v51, %v47 : index
      %v53 = arith.addi %v52, %v7 : index
      %v54 = arith.remui %v53, %v11 : index
      %v55 = arith.muli %v54, %v9 : index
      %v56 = arith.divui %v52, %v11 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v15 : index
      %v59 = arith.divui %v52, %v14 : index
      %v60 = arith.remui %v59, %v12 : index
      %v61 = arith.muli %v60, %v11 : index
      %v62 = arith.divui %v52, %v16 : index
      %v63 = arith.remui %v62, %v13 : index
      %v64 = arith.muli %v63, %v16 : index
      %v65 = arith.addi %v55, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = arith.addi %v66, %v64 : index
      %v68 = memref.load %v0[%v67] : memref<1505280xf32>
      %v69 = memref.load %v4[%v29] : memref<1505280xf32>
      %v70 = memref.load %v4[%v29] : memref<1505280xf32>
      %v71 = arith.addf %v70, %v68 : f32
      memref.store %v71, %v5[%v29] : memref<1505280xf32>
    }
    return
  }
}
""",
    '17a7ac76a99c13fc6815395c19acc0982ab6e3015f2f3042deb595e1d29c370d': """\
module {
  func.func @s55_archived_elementwise_in54(%v0: memref<2352000xf32>, %v1: memref<2352000xf32>, %v2: index, %v3: memref<2352000xf32>, %v4: memref<2352000xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 5 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 192 : index
    %v13 = arith.constant 1344 : index
    %v14 = arith.constant 6720 : index
    %v15 = arith.constant 9408 : index
    %v16 = arith.constant 47040 : index
    %v17 = arith.constant 235200 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 6 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 192 : index
    %v25 = arith.constant 250 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 9408 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v24 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v25 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<2352000xf32>
      memref.store %v67, %v4[%v28] : memref<2352000xf32>
    }
    return
  }
}
""",
    'e7db0696f9b3112a84ba3575e5f3236f17a57a1df27caf798532c84a9f404a03': """\
module {
  func.func @s58_archived_elementwise_in57(%v0: memref<2352000xf32>, %v1: memref<2352000xf32>, %v2: index, %v3: memref<2352000xf32>, %v4: memref<2352000xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 6 : index
    %v10 = arith.constant 32 : index
    %v11 = arith.constant 49 : index
    %v12 = arith.constant 192 : index
    %v13 = arith.constant 250 : index
    %v14 = arith.constant 1568 : index
    %v15 = arith.constant 9408 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 5 : index
    %v20 = arith.constant 7 : index
    %v21 = arith.constant 10 : index
    %v22 = arith.constant 192 : index
    %v23 = arith.constant 1344 : index
    %v24 = arith.constant 6720 : index
    %v25 = arith.constant 9408 : index
    %v26 = arith.constant 47040 : index
    %v27 = arith.constant 235200 : index
    scf.for %v28 = %v16 to %v5 step %v17 {
      %v29 = arith.addi %v28, %v16 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v20 : index
      %v34 = arith.muli %v33, %v22 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v19 : index
      %v37 = arith.muli %v36, %v25 : index
      %v38 = arith.divui %v28, %v24 : index
      %v39 = arith.remui %v38, %v20 : index
      %v40 = arith.muli %v39, %v23 : index
      %v41 = arith.divui %v28, %v26 : index
      %v42 = arith.remui %v41, %v19 : index
      %v43 = arith.muli %v42, %v26 : index
      %v44 = arith.divui %v28, %v27 : index
      %v45 = arith.remui %v44, %v21 : index
      %v46 = arith.muli %v45, %v27 : index
      %v47 = arith.addi %v31, %v34 : index
      %v48 = arith.addi %v47, %v37 : index
      %v49 = arith.addi %v48, %v40 : index
      %v50 = arith.addi %v49, %v43 : index
      %v51 = arith.addi %v50, %v46 : index
      %v52 = arith.addi %v51, %v6 : index
      %v53 = arith.remui %v52, %v10 : index
      %v54 = arith.muli %v53, %v8 : index
      %v55 = arith.divui %v51, %v10 : index
      %v56 = arith.remui %v55, %v9 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v51, %v12 : index
      %v59 = arith.remui %v58, %v11 : index
      %v60 = arith.muli %v59, %v10 : index
      %v61 = arith.divui %v51, %v15 : index
      %v62 = arith.remui %v61, %v13 : index
      %v63 = arith.muli %v62, %v15 : index
      %v64 = arith.addi %v54, %v57 : index
      %v65 = arith.addi %v64, %v60 : index
      %v66 = arith.addi %v65, %v63 : index
      %v67 = memref.load %v0[%v66] : memref<2352000xf32>
      memref.store %v67, %v4[%v28] : memref<2352000xf32>
    }
    return
  }
}
""",
    '78e74ec5e98e214a899049b8c0369989d271822af27318d274b2be29ccd12be5': """\
module {
  func.func @s74_archived_elementwise_in73(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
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
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 40 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v24 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v23 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<752640xf32>
      memref.store %v67, %v4[%v28] : memref<752640xf32>
    }
    return
  }
}
""",
    'e0cd00f4673b96a3cb3fa1e2c91526b9e966995f2102861929cd5878c459517d': """\
module {
  func.func @s77_archived_elementwise_in76(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 1568 : index
    %v16 = arith.constant 18816 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 2 : index
    %v21 = arith.constant 7 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 384 : index
    %v24 = arith.constant 2688 : index
    %v25 = arith.constant 5376 : index
    %v26 = arith.constant 18816 : index
    %v27 = arith.constant 37632 : index
    %v28 = arith.constant 75264 : index
    scf.for %v29 = %v17 to %v6 step %v18 {
      %v30 = arith.addi %v29, %v17 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v19 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v21 : index
      %v35 = arith.muli %v34, %v23 : index
      %v36 = arith.divui %v29, %v24 : index
      %v37 = arith.remui %v36, %v20 : index
      %v38 = arith.muli %v37, %v26 : index
      %v39 = arith.divui %v29, %v25 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v24 : index
      %v42 = arith.divui %v29, %v27 : index
      %v43 = arith.remui %v42, %v20 : index
      %v44 = arith.muli %v43, %v27 : index
      %v45 = arith.divui %v29, %v28 : index
      %v46 = arith.remui %v45, %v22 : index
      %v47 = arith.muli %v46, %v28 : index
      %v48 = arith.addi %v32, %v35 : index
      %v49 = arith.addi %v48, %v38 : index
      %v50 = arith.addi %v49, %v41 : index
      %v51 = arith.addi %v50, %v44 : index
      %v52 = arith.addi %v51, %v47 : index
      %v53 = arith.addi %v52, %v7 : index
      %v54 = arith.remui %v53, %v11 : index
      %v55 = arith.muli %v54, %v9 : index
      %v56 = arith.divui %v52, %v11 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v15 : index
      %v59 = arith.divui %v52, %v14 : index
      %v60 = arith.remui %v59, %v13 : index
      %v61 = arith.muli %v60, %v11 : index
      %v62 = arith.divui %v52, %v16 : index
      %v63 = arith.remui %v62, %v12 : index
      %v64 = arith.muli %v63, %v16 : index
      %v65 = arith.addi %v55, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = arith.addi %v66, %v64 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      %v69 = memref.load %v4[%v29] : memref<752640xf32>
      %v70 = memref.load %v4[%v29] : memref<752640xf32>
      %v71 = arith.addf %v70, %v68 : f32
      memref.store %v71, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '51f4ad4ba2d39206d4d20551324b70bd125914e41996bfcdb04c675e330ffbeb': """\
module {
  func.func @s89_archived_elementwise_in88(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 3 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 8064 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 56448 : index
    %v17 = arith.constant 169344 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 90 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v24 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
    'e6b353e188fc59fad15ca412ed8d3fc013136872a162c61c777faef484fd8213': """\
module {
  func.func @s92_archived_elementwise_in91(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 12 : index
    %v10 = arith.constant 32 : index
    %v11 = arith.constant 49 : index
    %v12 = arith.constant 90 : index
    %v13 = arith.constant 384 : index
    %v14 = arith.constant 1568 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 3 : index
    %v20 = arith.constant 7 : index
    %v21 = arith.constant 10 : index
    %v22 = arith.constant 384 : index
    %v23 = arith.constant 2688 : index
    %v24 = arith.constant 8064 : index
    %v25 = arith.constant 18816 : index
    %v26 = arith.constant 56448 : index
    %v27 = arith.constant 169344 : index
    scf.for %v28 = %v16 to %v5 step %v17 {
      %v29 = arith.addi %v28, %v16 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v20 : index
      %v34 = arith.muli %v33, %v22 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v19 : index
      %v37 = arith.muli %v36, %v25 : index
      %v38 = arith.divui %v28, %v24 : index
      %v39 = arith.remui %v38, %v20 : index
      %v40 = arith.muli %v39, %v23 : index
      %v41 = arith.divui %v28, %v26 : index
      %v42 = arith.remui %v41, %v19 : index
      %v43 = arith.muli %v42, %v26 : index
      %v44 = arith.divui %v28, %v27 : index
      %v45 = arith.remui %v44, %v21 : index
      %v46 = arith.muli %v45, %v27 : index
      %v47 = arith.addi %v31, %v34 : index
      %v48 = arith.addi %v47, %v37 : index
      %v49 = arith.addi %v48, %v40 : index
      %v50 = arith.addi %v49, %v43 : index
      %v51 = arith.addi %v50, %v46 : index
      %v52 = arith.addi %v51, %v6 : index
      %v53 = arith.remui %v52, %v10 : index
      %v54 = arith.muli %v53, %v8 : index
      %v55 = arith.divui %v51, %v10 : index
      %v56 = arith.remui %v55, %v9 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v51, %v13 : index
      %v59 = arith.remui %v58, %v11 : index
      %v60 = arith.muli %v59, %v10 : index
      %v61 = arith.divui %v51, %v15 : index
      %v62 = arith.remui %v61, %v12 : index
      %v63 = arith.muli %v62, %v15 : index
      %v64 = arith.addi %v54, %v57 : index
      %v65 = arith.addi %v64, %v60 : index
      %v66 = arith.addi %v65, %v63 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
    '3433f44dc762094226a981f30990847f77c4aca8cc5c60ca2d1c1837ab81ab64': """\
module {
  func.func @s104_archived_elementwise_in103(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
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
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 40 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v24 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v23 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<752640xf32>
      memref.store %v67, %v4[%v28] : memref<752640xf32>
    }
    return
  }
}
""",
    'd85539c3685eb701c21c79f6ff0136f16be035d90557b7cf7909a5a81c74e1a3': """\
module {
  func.func @s107_archived_elementwise_in106(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 1568 : index
    %v16 = arith.constant 18816 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 2 : index
    %v21 = arith.constant 7 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 384 : index
    %v24 = arith.constant 2688 : index
    %v25 = arith.constant 5376 : index
    %v26 = arith.constant 18816 : index
    %v27 = arith.constant 37632 : index
    %v28 = arith.constant 75264 : index
    scf.for %v29 = %v17 to %v6 step %v18 {
      %v30 = arith.addi %v29, %v17 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v19 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v21 : index
      %v35 = arith.muli %v34, %v23 : index
      %v36 = arith.divui %v29, %v24 : index
      %v37 = arith.remui %v36, %v20 : index
      %v38 = arith.muli %v37, %v26 : index
      %v39 = arith.divui %v29, %v25 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v24 : index
      %v42 = arith.divui %v29, %v27 : index
      %v43 = arith.remui %v42, %v20 : index
      %v44 = arith.muli %v43, %v27 : index
      %v45 = arith.divui %v29, %v28 : index
      %v46 = arith.remui %v45, %v22 : index
      %v47 = arith.muli %v46, %v28 : index
      %v48 = arith.addi %v32, %v35 : index
      %v49 = arith.addi %v48, %v38 : index
      %v50 = arith.addi %v49, %v41 : index
      %v51 = arith.addi %v50, %v44 : index
      %v52 = arith.addi %v51, %v47 : index
      %v53 = arith.addi %v52, %v7 : index
      %v54 = arith.remui %v53, %v11 : index
      %v55 = arith.muli %v54, %v9 : index
      %v56 = arith.divui %v52, %v11 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v15 : index
      %v59 = arith.divui %v52, %v14 : index
      %v60 = arith.remui %v59, %v13 : index
      %v61 = arith.muli %v60, %v11 : index
      %v62 = arith.divui %v52, %v16 : index
      %v63 = arith.remui %v62, %v12 : index
      %v64 = arith.muli %v63, %v16 : index
      %v65 = arith.addi %v55, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = arith.addi %v66, %v64 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      %v69 = memref.load %v4[%v29] : memref<752640xf32>
      %v70 = memref.load %v4[%v29] : memref<752640xf32>
      %v71 = arith.addf %v70, %v68 : f32
      memref.store %v71, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    '6f1d61e5cf99057750fd19d9fe3e2626888ee322272368eef28fbce3df7ae358': """\
module {
  func.func @s119_archived_elementwise_in118(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 3 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 8064 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 56448 : index
    %v17 = arith.constant 169344 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 90 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v24 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
    '48c4ae14b29abadf0ccc84f25866bb89bd02bb40c9e4e36bfe07d74f954a2b98': """\
module {
  func.func @s122_archived_elementwise_in121(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 12 : index
    %v10 = arith.constant 32 : index
    %v11 = arith.constant 49 : index
    %v12 = arith.constant 90 : index
    %v13 = arith.constant 384 : index
    %v14 = arith.constant 1568 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 3 : index
    %v20 = arith.constant 7 : index
    %v21 = arith.constant 10 : index
    %v22 = arith.constant 384 : index
    %v23 = arith.constant 2688 : index
    %v24 = arith.constant 8064 : index
    %v25 = arith.constant 18816 : index
    %v26 = arith.constant 56448 : index
    %v27 = arith.constant 169344 : index
    scf.for %v28 = %v16 to %v5 step %v17 {
      %v29 = arith.addi %v28, %v16 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v20 : index
      %v34 = arith.muli %v33, %v22 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v19 : index
      %v37 = arith.muli %v36, %v25 : index
      %v38 = arith.divui %v28, %v24 : index
      %v39 = arith.remui %v38, %v20 : index
      %v40 = arith.muli %v39, %v23 : index
      %v41 = arith.divui %v28, %v26 : index
      %v42 = arith.remui %v41, %v19 : index
      %v43 = arith.muli %v42, %v26 : index
      %v44 = arith.divui %v28, %v27 : index
      %v45 = arith.remui %v44, %v21 : index
      %v46 = arith.muli %v45, %v27 : index
      %v47 = arith.addi %v31, %v34 : index
      %v48 = arith.addi %v47, %v37 : index
      %v49 = arith.addi %v48, %v40 : index
      %v50 = arith.addi %v49, %v43 : index
      %v51 = arith.addi %v50, %v46 : index
      %v52 = arith.addi %v51, %v6 : index
      %v53 = arith.remui %v52, %v10 : index
      %v54 = arith.muli %v53, %v8 : index
      %v55 = arith.divui %v51, %v10 : index
      %v56 = arith.remui %v55, %v9 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v51, %v13 : index
      %v59 = arith.remui %v58, %v11 : index
      %v60 = arith.muli %v59, %v10 : index
      %v61 = arith.divui %v51, %v15 : index
      %v62 = arith.remui %v61, %v12 : index
      %v63 = arith.muli %v62, %v15 : index
      %v64 = arith.addi %v54, %v57 : index
      %v65 = arith.addi %v64, %v60 : index
      %v66 = arith.addi %v65, %v63 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
    '84b0e25d11fcf4262de23a19b55fdd272ba1f4a0a88be12cda717bf966df80cf': """\
module {
  func.func @s134_archived_elementwise_in133(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: index) {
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
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 40 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v24 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v23 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<752640xf32>
      memref.store %v67, %v4[%v28] : memref<752640xf32>
    }
    return
  }
}
""",
    '810b26b1a3f03eff3e44cfe5b0a9b896dd33741462701392887fe7d5eb0faa87': """\
module {
  func.func @s137_archived_elementwise_in136(%v0: memref<752640xf32>, %v1: memref<752640xf32>, %v2: index, %v3: memref<752640xf32>, %v4: memref<752640xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 12 : index
    %v11 = arith.constant 32 : index
    %v12 = arith.constant 40 : index
    %v13 = arith.constant 49 : index
    %v14 = arith.constant 384 : index
    %v15 = arith.constant 1568 : index
    %v16 = arith.constant 18816 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 2 : index
    %v21 = arith.constant 7 : index
    %v22 = arith.constant 10 : index
    %v23 = arith.constant 384 : index
    %v24 = arith.constant 2688 : index
    %v25 = arith.constant 5376 : index
    %v26 = arith.constant 18816 : index
    %v27 = arith.constant 37632 : index
    %v28 = arith.constant 75264 : index
    scf.for %v29 = %v17 to %v6 step %v18 {
      %v30 = arith.addi %v29, %v17 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v19 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v21 : index
      %v35 = arith.muli %v34, %v23 : index
      %v36 = arith.divui %v29, %v24 : index
      %v37 = arith.remui %v36, %v20 : index
      %v38 = arith.muli %v37, %v26 : index
      %v39 = arith.divui %v29, %v25 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v24 : index
      %v42 = arith.divui %v29, %v27 : index
      %v43 = arith.remui %v42, %v20 : index
      %v44 = arith.muli %v43, %v27 : index
      %v45 = arith.divui %v29, %v28 : index
      %v46 = arith.remui %v45, %v22 : index
      %v47 = arith.muli %v46, %v28 : index
      %v48 = arith.addi %v32, %v35 : index
      %v49 = arith.addi %v48, %v38 : index
      %v50 = arith.addi %v49, %v41 : index
      %v51 = arith.addi %v50, %v44 : index
      %v52 = arith.addi %v51, %v47 : index
      %v53 = arith.addi %v52, %v7 : index
      %v54 = arith.remui %v53, %v11 : index
      %v55 = arith.muli %v54, %v9 : index
      %v56 = arith.divui %v52, %v11 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v15 : index
      %v59 = arith.divui %v52, %v14 : index
      %v60 = arith.remui %v59, %v13 : index
      %v61 = arith.muli %v60, %v11 : index
      %v62 = arith.divui %v52, %v16 : index
      %v63 = arith.remui %v62, %v12 : index
      %v64 = arith.muli %v63, %v16 : index
      %v65 = arith.addi %v55, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = arith.addi %v66, %v64 : index
      %v68 = memref.load %v0[%v67] : memref<752640xf32>
      %v69 = memref.load %v4[%v29] : memref<752640xf32>
      %v70 = memref.load %v4[%v29] : memref<752640xf32>
      %v71 = arith.addf %v70, %v68 : f32
      memref.store %v71, %v5[%v29] : memref<752640xf32>
    }
    return
  }
}
""",
    'cb87a7e3a394ff9e3af4a2e636acf9bdca049dc8c96d54acba9b9ecb1557a28b': """\
module {
  func.func @s149_archived_elementwise_in148(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 3 : index
    %v10 = arith.constant 7 : index
    %v11 = arith.constant 10 : index
    %v12 = arith.constant 384 : index
    %v13 = arith.constant 2688 : index
    %v14 = arith.constant 8064 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 56448 : index
    %v17 = arith.constant 169344 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 12 : index
    %v22 = arith.constant 32 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 90 : index
    %v25 = arith.constant 384 : index
    %v26 = arith.constant 1568 : index
    %v27 = arith.constant 18816 : index
    scf.for %v28 = %v18 to %v5 step %v19 {
      %v29 = arith.addi %v28, %v18 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v20 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v23 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v26 : index
      %v36 = arith.remui %v35, %v21 : index
      %v37 = arith.muli %v36, %v22 : index
      %v38 = arith.divui %v28, %v27 : index
      %v39 = arith.remui %v38, %v24 : index
      %v40 = arith.muli %v39, %v27 : index
      %v41 = arith.addi %v31, %v34 : index
      %v42 = arith.addi %v41, %v37 : index
      %v43 = arith.addi %v42, %v40 : index
      %v44 = arith.addi %v43, %v6 : index
      %v45 = arith.remui %v44, %v12 : index
      %v46 = arith.muli %v45, %v8 : index
      %v47 = arith.divui %v43, %v12 : index
      %v48 = arith.remui %v47, %v10 : index
      %v49 = arith.muli %v48, %v12 : index
      %v50 = arith.divui %v43, %v13 : index
      %v51 = arith.remui %v50, %v10 : index
      %v52 = arith.muli %v51, %v14 : index
      %v53 = arith.divui %v43, %v15 : index
      %v54 = arith.remui %v53, %v9 : index
      %v55 = arith.muli %v54, %v13 : index
      %v56 = arith.divui %v43, %v16 : index
      %v57 = arith.remui %v56, %v9 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v43, %v17 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v17 : index
      %v62 = arith.addi %v46, %v49 : index
      %v63 = arith.addi %v62, %v52 : index
      %v64 = arith.addi %v63, %v55 : index
      %v65 = arith.addi %v64, %v58 : index
      %v66 = arith.addi %v65, %v61 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
    '354ab6dcb6b0b49e677451e7dc7871b46430687f60f5f77e4c57a302487821cd': """\
module {
  func.func @s152_archived_elementwise_in151(%v0: memref<1693440xf32>, %v1: memref<1693440xf32>, %v2: index, %v3: memref<1693440xf32>, %v4: memref<1693440xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 12 : index
    %v10 = arith.constant 32 : index
    %v11 = arith.constant 49 : index
    %v12 = arith.constant 90 : index
    %v13 = arith.constant 384 : index
    %v14 = arith.constant 1568 : index
    %v15 = arith.constant 18816 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 3 : index
    %v20 = arith.constant 7 : index
    %v21 = arith.constant 10 : index
    %v22 = arith.constant 384 : index
    %v23 = arith.constant 2688 : index
    %v24 = arith.constant 8064 : index
    %v25 = arith.constant 18816 : index
    %v26 = arith.constant 56448 : index
    %v27 = arith.constant 169344 : index
    scf.for %v28 = %v16 to %v5 step %v17 {
      %v29 = arith.addi %v28, %v16 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v20 : index
      %v34 = arith.muli %v33, %v22 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v19 : index
      %v37 = arith.muli %v36, %v25 : index
      %v38 = arith.divui %v28, %v24 : index
      %v39 = arith.remui %v38, %v20 : index
      %v40 = arith.muli %v39, %v23 : index
      %v41 = arith.divui %v28, %v26 : index
      %v42 = arith.remui %v41, %v19 : index
      %v43 = arith.muli %v42, %v26 : index
      %v44 = arith.divui %v28, %v27 : index
      %v45 = arith.remui %v44, %v21 : index
      %v46 = arith.muli %v45, %v27 : index
      %v47 = arith.addi %v31, %v34 : index
      %v48 = arith.addi %v47, %v37 : index
      %v49 = arith.addi %v48, %v40 : index
      %v50 = arith.addi %v49, %v43 : index
      %v51 = arith.addi %v50, %v46 : index
      %v52 = arith.addi %v51, %v6 : index
      %v53 = arith.remui %v52, %v10 : index
      %v54 = arith.muli %v53, %v8 : index
      %v55 = arith.divui %v51, %v10 : index
      %v56 = arith.remui %v55, %v9 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v51, %v13 : index
      %v59 = arith.remui %v58, %v11 : index
      %v60 = arith.muli %v59, %v10 : index
      %v61 = arith.divui %v51, %v15 : index
      %v62 = arith.remui %v61, %v12 : index
      %v63 = arith.muli %v62, %v15 : index
      %v64 = arith.addi %v54, %v57 : index
      %v65 = arith.addi %v64, %v60 : index
      %v66 = arith.addi %v65, %v63 : index
      %v67 = memref.load %v0[%v66] : memref<1693440xf32>
      memref.store %v67, %v4[%v28] : memref<1693440xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s5_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in5', mode='drop', candidate=CANDIDATES['760deeda32f4ec465e687292e384a79cb98e43d6ed630f700e4da6a1dd53dd9a'])
    session = session.lower('s6_archived_elementwise_in5', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.lower('s6_archived_elementwise_in5', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s8_archived_elementwise', 's9_archived_elementwise'], via='same_index', name='s9_archived_elementwise_in8', mode='drop', candidate=CANDIDATES['a08ac5af1d3ebe1851f28cd16d3a94c212ad0a5b1b14ccb0c48b05b2a12eb01a'])
    session = session.lower('s9_archived_elementwise_in8', 'loop.parallelize', at=[22], integers=[432, 512])
    session = session.lower('s9_archived_elementwise_in8', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s20_archived_elementwise', 's21_archived_elementwise'], via='same_index', name='s21_archived_elementwise_in20', mode='drop', candidate=CANDIDATES['6d05bc15b05822866e3f169f71ef6483cb5fda18505c4ac494ffe4fba5ecc471'])
    session = session.lower('s21_archived_elementwise_in20', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s21_archived_elementwise_in20', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s23_archived_elementwise', 's24_archived_elementwise'], via='same_index', name='s24_archived_elementwise_in23', mode='drop', candidate=CANDIDATES['91417a46ccdcc2ff6b6b4fd053f413f50e551c2f9854a8c0d7d774083ec035c0'])
    session = session.lower('s24_archived_elementwise_in23', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s24_archived_elementwise_in23', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s39_archived_elementwise', 's40_archived_elementwise'], via='same_index', name='s40_archived_elementwise_in39', mode='drop', candidate=CANDIDATES['0b18412ed765f2008eb5a3941e58abc0a0f9c6be47027cadafc883b3fffa0c05'])
    session = session.lower('s40_archived_elementwise_in39', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.lower('s40_archived_elementwise_in39', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s42_archived_elementwise', 's43_archived_elementwise'], via='same_index', name='s43_archived_elementwise_in42', mode='drop', candidate=CANDIDATES['26aa45a031e7d4da169e2cf488d0f48de08f0ced0d2a2efed88a0468c48f0883'])
    session = session.lower('s43_archived_elementwise_in42', 'loop.parallelize', at=[22], integers=[2940, 512])
    session = session.lower('s43_archived_elementwise_in42', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s54_archived_elementwise', 's55_archived_elementwise'], via='same_index', name='s55_archived_elementwise_in54', mode='drop', candidate=CANDIDATES['17a7ac76a99c13fc6815395c19acc0982ab6e3015f2f3042deb595e1d29c370d'])
    session = session.lower('s55_archived_elementwise_in54', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s55_archived_elementwise_in54', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s57_archived_elementwise', 's58_archived_elementwise'], via='same_index', name='s58_archived_elementwise_in57', mode='drop', candidate=CANDIDATES['e7db0696f9b3112a84ba3575e5f3236f17a57a1df27caf798532c84a9f404a03'])
    session = session.lower('s58_archived_elementwise_in57', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s58_archived_elementwise_in57', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s73_archived_elementwise', 's74_archived_elementwise'], via='same_index', name='s74_archived_elementwise_in73', mode='drop', candidate=CANDIDATES['78e74ec5e98e214a899049b8c0369989d271822af27318d274b2be29ccd12be5'])
    session = session.lower('s74_archived_elementwise_in73', 'loop.parallelize', at=[22], integers=[216, 1024])
    session = session.lower('s74_archived_elementwise_in73', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s76_archived_elementwise', 's77_archived_elementwise'], via='same_index', name='s77_archived_elementwise_in76', mode='drop', candidate=CANDIDATES['e0cd00f4673b96a3cb3fa1e2c91526b9e966995f2102861929cd5878c459517d'])
    session = session.lower('s77_archived_elementwise_in76', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.lower('s77_archived_elementwise_in76', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s88_archived_elementwise', 's89_archived_elementwise'], via='same_index', name='s89_archived_elementwise_in88', mode='drop', candidate=CANDIDATES['51f4ad4ba2d39206d4d20551324b70bd125914e41996bfcdb04c675e330ffbeb'])
    session = session.lower('s89_archived_elementwise_in88', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s89_archived_elementwise_in88', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s91_archived_elementwise', 's92_archived_elementwise'], via='same_index', name='s92_archived_elementwise_in91', mode='drop', candidate=CANDIDATES['e6b353e188fc59fad15ca412ed8d3fc013136872a162c61c777faef484fd8213'])
    session = session.lower('s92_archived_elementwise_in91', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s92_archived_elementwise_in91', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s103_archived_elementwise', 's104_archived_elementwise'], via='same_index', name='s104_archived_elementwise_in103', mode='drop', candidate=CANDIDATES['3433f44dc762094226a981f30990847f77c4aca8cc5c60ca2d1c1837ab81ab64'])
    session = session.lower('s104_archived_elementwise_in103', 'loop.parallelize', at=[22], integers=[216, 1024])
    session = session.lower('s104_archived_elementwise_in103', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s106_archived_elementwise', 's107_archived_elementwise'], via='same_index', name='s107_archived_elementwise_in106', mode='drop', candidate=CANDIDATES['d85539c3685eb701c21c79f6ff0136f16be035d90557b7cf7909a5a81c74e1a3'])
    session = session.lower('s107_archived_elementwise_in106', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.lower('s107_archived_elementwise_in106', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s118_archived_elementwise', 's119_archived_elementwise'], via='same_index', name='s119_archived_elementwise_in118', mode='drop', candidate=CANDIDATES['6f1d61e5cf99057750fd19d9fe3e2626888ee322272368eef28fbce3df7ae358'])
    session = session.lower('s119_archived_elementwise_in118', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s119_archived_elementwise_in118', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s121_archived_elementwise', 's122_archived_elementwise'], via='same_index', name='s122_archived_elementwise_in121', mode='drop', candidate=CANDIDATES['48c4ae14b29abadf0ccc84f25866bb89bd02bb40c9e4e36bfe07d74f954a2b98'])
    session = session.lower('s122_archived_elementwise_in121', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s122_archived_elementwise_in121', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s133_archived_elementwise', 's134_archived_elementwise'], via='same_index', name='s134_archived_elementwise_in133', mode='drop', candidate=CANDIDATES['84b0e25d11fcf4262de23a19b55fdd272ba1f4a0a88be12cda717bf966df80cf'])
    session = session.lower('s134_archived_elementwise_in133', 'loop.parallelize', at=[22], integers=[216, 1024])
    session = session.lower('s134_archived_elementwise_in133', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s136_archived_elementwise', 's137_archived_elementwise'], via='same_index', name='s137_archived_elementwise_in136', mode='drop', candidate=CANDIDATES['810b26b1a3f03eff3e44cfe5b0a9b896dd33741462701392887fe7d5eb0faa87'])
    session = session.lower('s137_archived_elementwise_in136', 'loop.parallelize', at=[22], integers=[2940, 256])
    session = session.lower('s137_archived_elementwise_in136', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s148_archived_elementwise', 's149_archived_elementwise'], via='same_index', name='s149_archived_elementwise_in148', mode='drop', candidate=CANDIDATES['cb87a7e3a394ff9e3af4a2e636acf9bdca049dc8c96d54acba9b9ecb1557a28b'])
    session = session.lower('s149_archived_elementwise_in148', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s149_archived_elementwise_in148', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s151_archived_elementwise', 's152_archived_elementwise'], via='same_index', name='s152_archived_elementwise_in151', mode='drop', candidate=CANDIDATES['354ab6dcb6b0b49e677451e7dc7871b46430687f60f5f77e4c57a302487821cd'])
    session = session.lower('s152_archived_elementwise_in151', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.lower('s152_archived_elementwise_in151', 'loop.vectorize', at=[29], integers=[4])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[5880, 256])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.split_tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_1', 'loop.map_output_folds', at=[7], integers=[980, 32])
    session = session.lower('s2_archived_layernorm_apply_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.parallelize', at=[3], integers=[2940, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s3_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s7_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[11760, 256])
    session = session.lower(['s7_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s7_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s7_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[11760, 256])
    session = session.lower('s11_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s13_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s13_addmm'], 'contraction.strided_leaf', names=['s13_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s15_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s16_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s16_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s17_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s19_archived_misc', 'loop.parallelize', at=[11], integers=[14884, 256])
    session = session.lower('s22_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[14884, 256])
    session = session.lower(['s22_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s22_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s22_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[14884, 256])
    session = session.lower('s25_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 512])
    session = session.lower('s25_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s27_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s29_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s29_addmm'], 'contraction.strided_leaf', names=['s29_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s31_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s32_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s32_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s33_archived_cat', 'loop.parallelize', at=[9], integers=[11760, 256])
    session = session.lower('s34_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s36_mm', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower(['s36_mm'], 'contraction.strided_leaf', names=['s36_mm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'tile_rows': 128, 'tile_columns': 64, 'grid': 132})
    session = session.lower('s37_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s41_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[5880, 256])
    session = session.lower(['s41_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s41_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s41_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[5880, 256])
    session = session.lower('s45_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s47_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s47_addmm'], 'contraction.strided_leaf', names=['s47_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s49_addmm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower(['s49_addmm_0'], 'contraction.strided_leaf', names=['s49_addmm_0'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'tile_rows': 128, 'tile_columns': 64, 'grid': 132})
    session = session.lower('s49_addmm_1', 'loop.parallelize', at=[4], integers=[1470, 256])
    session = session.lower('s49_addmm_1', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s50_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s50_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s51_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s53_archived_misc', 'loop.parallelize', at=[11], integers=[9188, 256])
    session = session.lower('s56_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[9188, 256])
    session = session.lower(['s56_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s56_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s56_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[9188, 256])
    session = session.lower('s59_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 512])
    session = session.lower('s59_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s61_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s63_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s63_addmm'], 'contraction.strided_leaf', names=['s63_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s65_addmm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower(['s65_addmm_0'], 'contraction.strided_leaf', names=['s65_addmm_0'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'tile_rows': 128, 'tile_columns': 64, 'grid': 132})
    session = session.lower('s65_addmm_1', 'loop.parallelize', at=[4], integers=[1470, 256])
    session = session.lower('s65_addmm_1', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s66_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s67_archived_cat', 'loop.parallelize', at=[9], integers=[2940, 512])
    session = session.lower('s68_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s70_mm', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower(['s70_mm'], 'contraction.strided_leaf', names=['s70_mm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'tile_rows': 64, 'tile_columns': 128, 'grid': 132})
    session = session.lower('s71_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s75_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower(['s75_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s75_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s75_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s81_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s81_addmm'], 'contraction.strided_leaf', names=['s81_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s83_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s83_addmm'], 'contraction.strided_leaf', names=['s83_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s84_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s84_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s87_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s90_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower(['s90_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s90_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s90_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower('s93_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s93_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s95_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s97_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s97_addmm'], 'contraction.strided_leaf', names=['s97_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s99_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s99_addmm'], 'contraction.strided_leaf', names=['s99_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s100_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s100_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s101_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s105_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower(['s105_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s105_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s105_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower('s109_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s111_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s111_addmm'], 'contraction.strided_leaf', names=['s111_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s113_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s113_addmm'], 'contraction.strided_leaf', names=['s113_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s114_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s114_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s115_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s117_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s120_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower(['s120_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s120_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s120_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower('s123_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s123_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s125_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s127_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s127_addmm'], 'contraction.strided_leaf', names=['s127_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s129_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s129_addmm'], 'contraction.strided_leaf', names=['s129_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s130_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s130_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s131_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s135_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower(['s135_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s135_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s135_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[2940, 256])
    session = session.lower('s139_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s141_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s141_addmm'], 'contraction.strided_leaf', names=['s141_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s143_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s143_addmm'], 'contraction.strided_leaf', names=['s143_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s144_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s144_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s145_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s147_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s150_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower(['s150_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s150_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s150_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[6615, 256])
    session = session.lower('s153_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s153_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s155_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s157_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s157_addmm'], 'contraction.strided_leaf', names=['s157_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s159_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s159_addmm'], 'contraction.strided_leaf', names=['s159_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s160_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s160_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s161_archived_cat', 'loop.parallelize', at=[9], integers=[2940, 256])
    session = session.lower('s162_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s164_mm', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower(['s164_mm'], 'contraction.strided_leaf', names=['s164_mm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne', 'tile_rows': 64, 'tile_columns': 128, 'grid': 132})
    session = session.lower('s165_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s167_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 512])
    session = session.lower('s167_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s168_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[1470, 256])
    session = session.lower(['s168_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s168_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s168_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[1470, 256])
    session = session.lower('s169_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s169_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s171_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s173_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s173_addmm'], 'contraction.strided_leaf', names=['s173_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s175_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s175_addmm'], 'contraction.strided_leaf', names=['s175_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s176_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 256])
    session = session.lower('s176_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s177_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s179_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 512])
    session = session.lower('s179_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s180_archived_conv_g1x1_bmm_0', 'loop.parallelize', at=[6], integers=[1470, 256])
    session = session.lower(['s180_archived_conv_g1x1_bmm_1'], 'contraction.tf32_mma_bmm', names=['s180_archived_conv_g1x1_bmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s180_archived_conv_g1x1_bmm_2', 'loop.parallelize', at=[6], integers=[1470, 256])
    session = session.lower('s181_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s181_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
    session = session.lower('s183_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s185_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s185_addmm'], 'contraction.strided_leaf', names=['s185_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s187_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s187_addmm'], 'contraction.strided_leaf', names=['s187_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s188_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 256])
    session = session.lower('s188_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s189_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s191_archived_reduce', 'loop.map_output_folds_tiled', at=[11], integers=[1, 512, 15], strings=['static_launch'])
    session = session.lower('s192_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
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
