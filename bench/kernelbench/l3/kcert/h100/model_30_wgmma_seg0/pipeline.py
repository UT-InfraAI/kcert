"""KCert pass schedule for l3_model_30 (h100@v0, model_30_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1', 'tf32-rne/v1')

CANDIDATES: dict[str, str] = {
    'fc4242cbed5b693df86e65cbfbb81b7df9728068e08089297e7cb73ab7535946': """\
module {
  func.func @s9_archived_elementwise_in8(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 96 : index
    %v17 = arith.constant 147 : index
    %v18 = arith.constant 288 : index
    %v19 = arith.constant 640 : index
    %v20 = arith.constant 4704 : index
    %v21 = arith.constant 14112 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v16 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v19 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<9031488xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v16 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v19 : index
      %v47 = arith.muli %v46, %v17 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<94080xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<3010560xf32>
    }
    return
  }
}
""",
    'efc6383b7f277fa1d51e069bc6a2d784d40e779412b48052d21028b4c3095802': """\
module {
  func.func @s13_archived_elementwise_in9(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index, %v7: memref<3010560xf32>, %v8: memref<3010560xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 3 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 96 : index
    %v20 = arith.constant 147 : index
    %v21 = arith.constant 288 : index
    %v22 = arith.constant 640 : index
    %v23 = arith.constant 4704 : index
    %v24 = arith.constant 14112 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 3 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 49 : index
    %v31 = arith.constant 96 : index
    %v32 = arith.constant 640 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 4704 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v30 : index
      %v41 = arith.muli %v40, %v31 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v32 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v19 : index
      %v58 = arith.remui %v57, %v18 : index
      %v59 = arith.muli %v58, %v21 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v22 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<9031488xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v18 : index
      %v70 = arith.divui %v50, %v19 : index
      %v71 = arith.remui %v70, %v18 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v22 : index
      %v75 = arith.muli %v74, %v20 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<94080xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<3010560xf32>
    }
    return
  }
}
""",
    'f4eca7eb21eae2e641cb110a8eab504e8cfdb090945123eed237083e97c1cf73': """\
module {
  func.func @s12_archived_elementwise_in11(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 96 : index
    %v17 = arith.constant 147 : index
    %v18 = arith.constant 288 : index
    %v19 = arith.constant 640 : index
    %v20 = arith.constant 4704 : index
    %v21 = arith.constant 14112 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v16 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v19 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<9031488xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v16 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v19 : index
      %v47 = arith.muli %v46, %v17 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<94080xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<3010560xf32>
    }
    return
  }
}
""",
    '09f732ec667789a0807630e79e74624879a81cebc78f39955f889c6c98bb5993': """\
module {
  func.func @s17_archived_elementwise_in16(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<3xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<3xf32>
    }
    return
  }
}
""",
    '14bd52a01edd10056b712b27a72ad2e6fb758be9129ae295b4857bff0ea7ac2a': """\
module {
  func.func @s18_archived_elementwise_in17(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index, %v7: memref<3xf32>, %v8: memref<3xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<3xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<3xf32>
    }
    return
  }
}
""",
    '44d45626400969e62af9a0f8b5ac483abed7ed74de87cd260ae94fc89231c7e6': """\
module {
  func.func @s19_archived_elementwise_in18(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index, %v7: memref<3xf32>, %v8: memref<3xf32>, %v9: index, %v10: memref<4609920xf32>, %v11: memref<3xf32>, %v12: memref<4609920xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 3 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<4609920xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<3xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<4609920xf32>
    }
    return
  }
}
""",
    'ff330c6b5c92089e19bd637d9bb39acbfb2134636c87a581460e0abf2d469ab0': """\
module {
  func.func @s27_archived_elementwise_in26(%v0: memref<7203xf32>, %v1: memref<7203xf32>, %v2: index, %v3: memref<4609920xf32>, %v4: memref<7203xf32>, %v5: memref<4609920xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<4609920xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<7203xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<4609920xf32>
    }
    return
  }
}
""",
    '14f390a00b9d6eea55b2c47cfc2c1594052fa9ec432ba3b7b378a399d5f6bb93': """\
module {
  func.func @s51_archived_elementwise_in50(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 96 : index
    %v17 = arith.constant 147 : index
    %v18 = arith.constant 288 : index
    %v19 = arith.constant 640 : index
    %v20 = arith.constant 4704 : index
    %v21 = arith.constant 14112 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v16 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v19 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<9031488xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v16 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v19 : index
      %v47 = arith.muli %v46, %v17 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<94080xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<3010560xf32>
    }
    return
  }
}
""",
    '759c56c4d49928476251a25b916c1383fd6ab05bb0feb03336d81d0473317a9d': """\
module {
  func.func @s55_archived_elementwise_in51(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index, %v7: memref<3010560xf32>, %v8: memref<3010560xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 3 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 96 : index
    %v20 = arith.constant 147 : index
    %v21 = arith.constant 288 : index
    %v22 = arith.constant 640 : index
    %v23 = arith.constant 4704 : index
    %v24 = arith.constant 14112 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 3 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 49 : index
    %v31 = arith.constant 96 : index
    %v32 = arith.constant 640 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 4704 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v30 : index
      %v41 = arith.muli %v40, %v31 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v32 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v19 : index
      %v58 = arith.remui %v57, %v18 : index
      %v59 = arith.muli %v58, %v21 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v22 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<9031488xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v18 : index
      %v70 = arith.divui %v50, %v19 : index
      %v71 = arith.remui %v70, %v18 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v22 : index
      %v75 = arith.muli %v74, %v20 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<94080xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<3010560xf32>
    }
    return
  }
}
""",
    '0810a925a72f38c59baab6631b8f44c18337422a1f1ceb7f9c1cbce13ac9caa5': """\
module {
  func.func @s54_archived_elementwise_in53(%v0: memref<94080xf32>, %v1: memref<94080xf32>, %v2: index, %v3: memref<9031488xf32>, %v4: memref<94080xf32>, %v5: memref<3010560xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 96 : index
    %v17 = arith.constant 147 : index
    %v18 = arith.constant 288 : index
    %v19 = arith.constant 640 : index
    %v20 = arith.constant 4704 : index
    %v21 = arith.constant 14112 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v16 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v18 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v19 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<9031488xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v16 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v19 : index
      %v47 = arith.muli %v46, %v17 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<94080xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<3010560xf32>
    }
    return
  }
}
""",
    'a88373b0e3ac346e41e7c6f015700f9002ff5b13f6590f4a94d683b8f32f44cf': """\
module {
  func.func @s59_archived_elementwise_in58(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<3xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<3xf32>
    }
    return
  }
}
""",
    'a68758dc04a52af7a8ec41e498330d3781dcc8fa3afb5653031e76e467c2532c': """\
module {
  func.func @s60_archived_elementwise_in59(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index, %v7: memref<3xf32>, %v8: memref<3xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<3xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<3xf32>
    }
    return
  }
}
""",
    'edce68bea17ae884e5b0454f147471cb09cc5ec5f1b5a26b3669c4e3f8f021fd': """\
module {
  func.func @s61_archived_elementwise_in60(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<3xf32>, %v4: memref<1xf32>, %v5: memref<3xf32>, %v6: index, %v7: memref<3xf32>, %v8: memref<3xf32>, %v9: index, %v10: memref<4609920xf32>, %v11: memref<3xf32>, %v12: memref<4609920xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 3 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<4609920xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<3xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<4609920xf32>
    }
    return
  }
}
""",
    '864ad83326e3de4cec5a4b40262eadff4dd5fcc24f3d67970fedf547384c4574': """\
module {
  func.func @s69_archived_elementwise_in68(%v0: memref<7203xf32>, %v1: memref<7203xf32>, %v2: index, %v3: memref<4609920xf32>, %v4: memref<7203xf32>, %v5: memref<4609920xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 3 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<4609920xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<7203xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<4609920xf32>
    }
    return
  }
}
""",
    '92f69c4b25ed70795a057b31e5a0a8ead2daa3838153fe4bc62393d52a9243e8': """\
module {
  func.func @s70_archived_elementwise_in69(%v0: memref<7203xf32>, %v1: memref<7203xf32>, %v2: index, %v3: memref<4609920xf32>, %v4: memref<7203xf32>, %v5: memref<4609920xf32>, %v6: index, %v7: memref<4609920xf32>, %v8: memref<153664xf32>, %v9: memref<4609920xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 0x41800000 : f32
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 3 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 2401 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 49 : index
    %v24 = arith.constant 64 : index
    %v25 = arith.constant 2401 : index
    %v26 = arith.constant 7203 : index
    scf.for %v27 = %v20 to %v10 step %v21 {
      %v28 = memref.load %v3[%v27] : memref<4609920xf32>
      %v29 = arith.addi %v27, %v14 : index
      %v30 = arith.remui %v29, %v18 : index
      %v31 = arith.muli %v30, %v16 : index
      %v32 = arith.divui %v27, %v18 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.divui %v27, %v19 : index
      %v36 = arith.remui %v35, %v17 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<7203xf32>
      %v41 = arith.mulf %v40, %v13 : f32
      %v42 = arith.addf %v28, %v41 : f32
      %v43 = arith.addi %v27, %v20 : index
      %v44 = arith.remui %v43, %v23 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.divui %v27, %v23 : index
      %v47 = arith.remui %v46, %v23 : index
      %v48 = arith.muli %v47, %v23 : index
      %v49 = arith.divui %v27, %v26 : index
      %v50 = arith.remui %v49, %v24 : index
      %v51 = arith.muli %v50, %v25 : index
      %v52 = arith.addi %v45, %v48 : index
      %v53 = arith.addi %v52, %v51 : index
      %v54 = memref.load %v8[%v53] : memref<153664xf32>
      %v55 = arith.addf %v42, %v54 : f32
      memref.store %v55, %v9[%v27] : memref<4609920xf32>
    }
    return
  }
}
""",
    '1ab728482641f962865c56ae30a23c5bc3c2744cd3566da7f48c340454f98367': """\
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
    '49e8a8a323e3ae21983f88ceecc3c614252845661fe9ce7c007c448faa1ecfee': """\
module {
  func.func @s98_archived_elementwise_in97(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 160 : index
    %v17 = arith.constant 192 : index
    %v18 = arith.constant 294 : index
    %v19 = arith.constant 576 : index
    %v20 = arith.constant 9408 : index
    %v21 = arith.constant 28224 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<4515456xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v16 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<47040xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<1505280xf32>
    }
    return
  }
}
""",
    'e4ed67db0db9dd0567caff112c67ae956b9793ec09d4d456f5d212c27c93aa64': """\
module {
  func.func @s102_archived_elementwise_in98(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index, %v7: memref<1505280xf32>, %v8: memref<1505280xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 6 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 160 : index
    %v20 = arith.constant 192 : index
    %v21 = arith.constant 294 : index
    %v22 = arith.constant 576 : index
    %v23 = arith.constant 9408 : index
    %v24 = arith.constant 28224 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 6 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 49 : index
    %v31 = arith.constant 160 : index
    %v32 = arith.constant 192 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 9408 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v30 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v31 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v18 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v19 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<4515456xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v18 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v18 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v19 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<47040xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<1505280xf32>
    }
    return
  }
}
""",
    '922335b9775c042444101914b7b4e58eb39379b42ce240bf6a2c5b64e273f377': """\
module {
  func.func @s101_archived_elementwise_in100(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 160 : index
    %v17 = arith.constant 192 : index
    %v18 = arith.constant 294 : index
    %v19 = arith.constant 576 : index
    %v20 = arith.constant 9408 : index
    %v21 = arith.constant 28224 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<4515456xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v16 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<47040xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<1505280xf32>
    }
    return
  }
}
""",
    '7e5456f6649cfb134e6ec26f6680914cb8dec395ebaa9e469fadbbe17dae9df0': """\
module {
  func.func @s106_archived_elementwise_in105(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<6xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<6xf32>
    }
    return
  }
}
""",
    '863d5e34dca35a42fbec566b6b8268f45a4076975c2bb8cb2050ee151bcb9a4e': """\
module {
  func.func @s107_archived_elementwise_in106(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index, %v7: memref<6xf32>, %v8: memref<6xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<6xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<6xf32>
    }
    return
  }
}
""",
    'd6c2ecec2380caf42d2e037293e48e7dd1ae4339f89da99c85910d8e81e2bfae': """\
module {
  func.func @s108_archived_elementwise_in107(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index, %v7: memref<6xf32>, %v8: memref<6xf32>, %v9: index, %v10: memref<2304960xf32>, %v11: memref<6xf32>, %v12: memref<2304960xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 6 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<2304960xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<6xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<2304960xf32>
    }
    return
  }
}
""",
    'de27616bec31edb54a9c90b474e7365defd9827c39bb84af81dc17ea8fa0179b': """\
module {
  func.func @s116_archived_elementwise_in115(%v0: memref<14406xf32>, %v1: memref<14406xf32>, %v2: index, %v3: memref<2304960xf32>, %v4: memref<14406xf32>, %v5: memref<2304960xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<2304960xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<14406xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<2304960xf32>
    }
    return
  }
}
""",
    'd283ad096356fb70f793567f961633f8bc3b633559b15316ef9529814e5ad2c4': """\
module {
  func.func @s140_archived_elementwise_in139(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 160 : index
    %v17 = arith.constant 192 : index
    %v18 = arith.constant 294 : index
    %v19 = arith.constant 576 : index
    %v20 = arith.constant 9408 : index
    %v21 = arith.constant 28224 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<4515456xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v16 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<47040xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<1505280xf32>
    }
    return
  }
}
""",
    '6bfe48cce0d3ca3d49c1042e5d9ebb1c7511d48b40dbc58ff6cb30d24820560f': """\
module {
  func.func @s144_archived_elementwise_in140(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index, %v7: memref<1505280xf32>, %v8: memref<1505280xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 6 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 160 : index
    %v20 = arith.constant 192 : index
    %v21 = arith.constant 294 : index
    %v22 = arith.constant 576 : index
    %v23 = arith.constant 9408 : index
    %v24 = arith.constant 28224 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 6 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 49 : index
    %v31 = arith.constant 160 : index
    %v32 = arith.constant 192 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 9408 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v30 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v31 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v18 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v19 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<4515456xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v18 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v18 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v19 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<47040xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<1505280xf32>
    }
    return
  }
}
""",
    '12e1958164d7c93a7b711380d1ecc8e95105591453f9c629ae1317a63affd7d0': """\
module {
  func.func @s143_archived_elementwise_in142(%v0: memref<47040xf32>, %v1: memref<47040xf32>, %v2: index, %v3: memref<4515456xf32>, %v4: memref<47040xf32>, %v5: memref<1505280xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 49 : index
    %v16 = arith.constant 160 : index
    %v17 = arith.constant 192 : index
    %v18 = arith.constant 294 : index
    %v19 = arith.constant 576 : index
    %v20 = arith.constant 9408 : index
    %v21 = arith.constant 28224 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v15 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<4515456xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v15 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v15 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v16 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<47040xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<1505280xf32>
    }
    return
  }
}
""",
    '4ba76ee4fd6322fc8799e56f30a8903a457854fd0c134a935d797ec10a097a92': """\
module {
  func.func @s148_archived_elementwise_in147(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<6xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<6xf32>
    }
    return
  }
}
""",
    '04a0778b1fe596d7a00b936ad80ab4592bf0066f769b6c344a5a74814408469a': """\
module {
  func.func @s149_archived_elementwise_in148(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index, %v7: memref<6xf32>, %v8: memref<6xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<6xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<6xf32>
    }
    return
  }
}
""",
    'c56a860277e8c4a8f8c628144a93c0a7c24ec4afed8512843fd506b9d2120dc8': """\
module {
  func.func @s150_archived_elementwise_in149(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<6xf32>, %v4: memref<1xf32>, %v5: memref<6xf32>, %v6: index, %v7: memref<6xf32>, %v8: memref<6xf32>, %v9: index, %v10: memref<2304960xf32>, %v11: memref<6xf32>, %v12: memref<2304960xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 6 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<2304960xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<6xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<2304960xf32>
    }
    return
  }
}
""",
    'c0d747f4c3bd31e82351495ce85415c861baaf1c5f4481b9be6bc04cc5f581b2': """\
module {
  func.func @s158_archived_elementwise_in157(%v0: memref<14406xf32>, %v1: memref<14406xf32>, %v2: index, %v3: memref<2304960xf32>, %v4: memref<14406xf32>, %v5: memref<2304960xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 6 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<2304960xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<14406xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<2304960xf32>
    }
    return
  }
}
""",
    '23fb7e406308124fa0e337c3ed51ef17dfd2410955cd4ee387fbd7c61331754c': """\
module {
  func.func @s159_archived_elementwise_in158(%v0: memref<14406xf32>, %v1: memref<14406xf32>, %v2: index, %v3: memref<2304960xf32>, %v4: memref<14406xf32>, %v5: memref<2304960xf32>, %v6: index, %v7: memref<2304960xf32>, %v8: memref<38416xf32>, %v9: memref<2304960xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 0x41800000 : f32
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 6 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 2401 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 16 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 2401 : index
    %v26 = arith.constant 14406 : index
    scf.for %v27 = %v20 to %v10 step %v21 {
      %v28 = memref.load %v3[%v27] : memref<2304960xf32>
      %v29 = arith.addi %v27, %v14 : index
      %v30 = arith.remui %v29, %v18 : index
      %v31 = arith.muli %v30, %v16 : index
      %v32 = arith.divui %v27, %v18 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.divui %v27, %v19 : index
      %v36 = arith.remui %v35, %v17 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<14406xf32>
      %v41 = arith.mulf %v40, %v13 : f32
      %v42 = arith.addf %v28, %v41 : f32
      %v43 = arith.addi %v27, %v20 : index
      %v44 = arith.remui %v43, %v24 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.divui %v27, %v24 : index
      %v47 = arith.remui %v46, %v24 : index
      %v48 = arith.muli %v47, %v24 : index
      %v49 = arith.divui %v27, %v26 : index
      %v50 = arith.remui %v49, %v23 : index
      %v51 = arith.muli %v50, %v25 : index
      %v52 = arith.addi %v45, %v48 : index
      %v53 = arith.addi %v52, %v51 : index
      %v54 = memref.load %v8[%v53] : memref<38416xf32>
      %v55 = arith.addf %v42, %v54 : f32
      memref.store %v55, %v9[%v27] : memref<2304960xf32>
    }
    return
  }
}
""",
    'f2e93bf4baaabeab4be3ec10972f63393fb8294844b8ac64666d57f35563b610': """\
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
    '497b05e5690b428b4d067eb04123fe1455410a1277938f8430801a7384afb1cc': """\
module {
  func.func @s187_archived_elementwise_in186(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '0bb31162637f0ca50979eca533f213ff00290347d6e9c9f3dbcc1140859dfe35': """\
module {
  func.func @s191_archived_elementwise_in187(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    'a7a0b290b077d619a5117f81a12d9712bd51d6bf272dcabd14a8761ada122e44': """\
module {
  func.func @s190_archived_elementwise_in189(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    'de57fb3f4e472882c696b168f1232c96a23dc9070376926165d3fa96e0f82cd3': """\
module {
  func.func @s195_archived_elementwise_in194(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    '292ad9f112a3ed10385f59d031d65d8061b204486fa91d48226c5708c7d1c186': """\
module {
  func.func @s196_archived_elementwise_in195(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    '41ec3bf1c0fb1d90245d6ef21dea4f5fbf28c1628b12689ff8fa636d2a6d7fbe': """\
module {
  func.func @s197_archived_elementwise_in196(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    'ac13b0e4e9f299dbfb0c001d265b13dae2a4a9daa90c1033c2216044bc6ae831': """\
module {
  func.func @s205_archived_elementwise_in204(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    'fe39e5d084843716f8d2840ceb5fefaaae9ff1321faa7e5d06223a98c9f8677b': """\
module {
  func.func @s229_archived_elementwise_in228(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    'cefbb15496c70930e8d28e597a3c13a89aee8266ef094c77a1cb487cbc45f286': """\
module {
  func.func @s233_archived_elementwise_in229(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    'eb19cccd5de228d086541ca22f4606f3b5f5b8b1ae7cea16e26f09c308147439': """\
module {
  func.func @s232_archived_elementwise_in231(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '88fb4104c038b71ae2d18a36e0514f70538638b4a44d399b4aa8772fe4aabfc2': """\
module {
  func.func @s237_archived_elementwise_in236(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    '4e1ba7fc19eeaccabcf529169800dc9b7205b03a26aa1ad57b706f75ce15a121': """\
module {
  func.func @s238_archived_elementwise_in237(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    'be79d2dd2292e35bd349b5c4ffc5695a1c033932d3d972123485913aa7d090df': """\
module {
  func.func @s239_archived_elementwise_in238(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    '5d5585f6b448297bdb34f5e1aef4233b2d3021a6cf067231c03b3a31f3b60924': """\
module {
  func.func @s247_archived_elementwise_in246(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    'e0730745daee42850bf75ee1a050c1be460cef89695a1ae784caa4377109aca3': """\
module {
  func.func @s248_archived_elementwise_in247(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index, %v7: memref<1152480xf32>, %v8: memref<9604xf32>, %v9: memref<1152480xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 0x41800000 : f32
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 12 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 2401 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 4 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 2401 : index
    %v26 = arith.constant 28812 : index
    scf.for %v27 = %v20 to %v10 step %v21 {
      %v28 = memref.load %v3[%v27] : memref<1152480xf32>
      %v29 = arith.addi %v27, %v14 : index
      %v30 = arith.remui %v29, %v18 : index
      %v31 = arith.muli %v30, %v16 : index
      %v32 = arith.divui %v27, %v18 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.divui %v27, %v19 : index
      %v36 = arith.remui %v35, %v17 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<28812xf32>
      %v41 = arith.mulf %v40, %v13 : f32
      %v42 = arith.addf %v28, %v41 : f32
      %v43 = arith.addi %v27, %v20 : index
      %v44 = arith.remui %v43, %v24 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.divui %v27, %v24 : index
      %v47 = arith.remui %v46, %v24 : index
      %v48 = arith.muli %v47, %v24 : index
      %v49 = arith.divui %v27, %v26 : index
      %v50 = arith.remui %v49, %v23 : index
      %v51 = arith.muli %v50, %v25 : index
      %v52 = arith.addi %v45, %v48 : index
      %v53 = arith.addi %v52, %v51 : index
      %v54 = memref.load %v8[%v53] : memref<9604xf32>
      %v55 = arith.addf %v42, %v54 : f32
      memref.store %v55, %v9[%v27] : memref<1152480xf32>
    }
    return
  }
}
""",
    '55008b11e4a734b535f45da51f7258fc5b9f397657c08deac171ece2bdcf90fe': """\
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
    'fd766487151e2020d73bdc98b2f7a5ee76422c82bcdc66d1f2cb84e34ebfc3f5': """\
module {
  func.func @s272_archived_elementwise_in271(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '8592fd639863b7036917d1507a148603cd4d8befbf7e65aac10d8800ec5ace5d': """\
module {
  func.func @s276_archived_elementwise_in272(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    '3ea2890f5c42548db4443a8acf05dd904496662f87d0448185aebc5155c25bdf': """\
module {
  func.func @s275_archived_elementwise_in274(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '8516a6901a34cf0ffc19584f95d176d84e1bb308c705c625c39fbba89876fdb0': """\
module {
  func.func @s280_archived_elementwise_in279(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    '9da83c919f8105ac63560e2db96762ee4c465a895854c2e7fbb948a255d632bb': """\
module {
  func.func @s281_archived_elementwise_in280(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    '5d5fae1a5798b9fb482b31b5edd26677c45ed0ee5963200ef9deb508cf25a44e': """\
module {
  func.func @s282_archived_elementwise_in281(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    '9a0565c972e80f553e504f910a935e8bcf5d04e1a78255d513591258973f13df': """\
module {
  func.func @s290_archived_elementwise_in289(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    'f00722b9a2c206ba2fcf690fe047fc8b1969eb8887712e4dfef34094e5594184': """\
module {
  func.func @s314_archived_elementwise_in313(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    'c2ff645302b42cbfc3f2704e041603cff3ca043dd103b2548602da326124e631': """\
module {
  func.func @s318_archived_elementwise_in314(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    '4748f3acc34551b30f6b5867d87006a8fa8a3288fe4da3013ee9149d704277e4': """\
module {
  func.func @s317_archived_elementwise_in316(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '16e7ad79588c13f3342bc4c5e83ec21ee0da06afa2b7d23e456d6492d332cc35': """\
module {
  func.func @s322_archived_elementwise_in321(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    'f8bca6e18ec34729f2c88f29cbe0f93d29b17801d6407f1553983ee175d8146d': """\
module {
  func.func @s323_archived_elementwise_in322(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    '9336a16f909cdbfa87de5ac9a7fbc447a74fa6b78fcec4a5e4a484e66e8a9969': """\
module {
  func.func @s324_archived_elementwise_in323(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    '8eec9ceb2db204a603e4b95ae66bf6234784c8e8b62c50804fa249849f2ba5b7': """\
module {
  func.func @s332_archived_elementwise_in331(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    '7ee180ea7b703d0b13d9f579ad2291d8d87e6e3e39880933dad5f072110345ac': """\
module {
  func.func @s333_archived_elementwise_in332(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index, %v7: memref<1152480xf32>, %v8: memref<9604xf32>, %v9: memref<1152480xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 0x41800000 : f32
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 12 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 2401 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 4 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 2401 : index
    %v26 = arith.constant 28812 : index
    scf.for %v27 = %v20 to %v10 step %v21 {
      %v28 = memref.load %v3[%v27] : memref<1152480xf32>
      %v29 = arith.addi %v27, %v14 : index
      %v30 = arith.remui %v29, %v18 : index
      %v31 = arith.muli %v30, %v16 : index
      %v32 = arith.divui %v27, %v18 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.divui %v27, %v19 : index
      %v36 = arith.remui %v35, %v17 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<28812xf32>
      %v41 = arith.mulf %v40, %v13 : f32
      %v42 = arith.addf %v28, %v41 : f32
      %v43 = arith.addi %v27, %v20 : index
      %v44 = arith.remui %v43, %v24 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.divui %v27, %v24 : index
      %v47 = arith.remui %v46, %v24 : index
      %v48 = arith.muli %v47, %v24 : index
      %v49 = arith.divui %v27, %v26 : index
      %v50 = arith.remui %v49, %v23 : index
      %v51 = arith.muli %v50, %v25 : index
      %v52 = arith.addi %v45, %v48 : index
      %v53 = arith.addi %v52, %v51 : index
      %v54 = memref.load %v8[%v53] : memref<9604xf32>
      %v55 = arith.addf %v42, %v54 : f32
      memref.store %v55, %v9[%v27] : memref<1152480xf32>
    }
    return
  }
}
""",
    'f8c03e17cd7d157ce1ec40ca2e56cbd73859bd3fbcb3319e4dc9f3be8c8bf16a': """\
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
    'b8afa45e8b9d9a01462e5dc7a7ed692fba46daf2e56dfb4862e868ae97f4c763': """\
module {
  func.func @s357_archived_elementwise_in356(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    'c8ee493b60bbaf79f07feaf37f1f23a3bc53b6ad0917ec166045a54c030ba0d6': """\
module {
  func.func @s361_archived_elementwise_in357(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    '04597a7ca2bb4aa27323fa1a94a54c3063dd005fb0abd0405aa92fdfa3562b63': """\
module {
  func.func @s360_archived_elementwise_in359(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '3afbc63eef4cf07ea83b0d122524bb93f646ecf06c65d21687af253e840aee05': """\
module {
  func.func @s365_archived_elementwise_in364(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    '7225a996fab704c1deb2cb375726e2ac0263eee2efcc3bdb35885e5888160c5c': """\
module {
  func.func @s366_archived_elementwise_in365(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    '2de98ce2be202c818a2a24346123c673f73b5b80e85e42c76ffc4ba523de77af': """\
module {
  func.func @s367_archived_elementwise_in366(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    'b34ca44004a5b08f2122e08dd6f0dc00742f11ed9e34ae3588db3ac6bae55b3a': """\
module {
  func.func @s375_archived_elementwise_in374(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    'e3cec7866bd6c01d7ecf1714011466dcf2865d302552298b6f81355f14669c92': """\
module {
  func.func @s399_archived_elementwise_in398(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '685a90af4a0158dc98c8d0833c68d486b958187fd20c9eda4e32f6d0e1f603b6': """\
module {
  func.func @s403_archived_elementwise_in399(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index, %v7: memref<752640xf32>, %v8: memref<752640xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 12 : index
    %v17 = arith.constant 32 : index
    %v18 = arith.constant 40 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 384 : index
    %v21 = arith.constant 588 : index
    %v22 = arith.constant 1152 : index
    %v23 = arith.constant 18816 : index
    %v24 = arith.constant 56448 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 12 : index
    %v29 = arith.constant 32 : index
    %v30 = arith.constant 40 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 384 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 18816 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v29 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v29 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v28 : index
      %v44 = arith.muli %v43, %v29 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v30 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v17 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v17 : index
      %v55 = arith.remui %v54, %v16 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<2257152xf32>
      %v67 = arith.divui %v50, %v17 : index
      %v68 = arith.remui %v67, %v16 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v18 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<23520xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<752640xf32>
    }
    return
  }
}
""",
    '5f762e85d3a1eb64d61a57524a732052f56f289701d4fa8b7311023a46be2f7e': """\
module {
  func.func @s402_archived_elementwise_in401(%v0: memref<23520xf32>, %v1: memref<23520xf32>, %v2: index, %v3: memref<2257152xf32>, %v4: memref<23520xf32>, %v5: memref<752640xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 32 : index
    %v15 = arith.constant 40 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 384 : index
    %v18 = arith.constant 588 : index
    %v19 = arith.constant 1152 : index
    %v20 = arith.constant 18816 : index
    %v21 = arith.constant 56448 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v14 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v14 : index
      %v27 = arith.remui %v26, %v13 : index
      %v28 = arith.muli %v27, %v14 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<2257152xf32>
      %v39 = arith.divui %v22, %v14 : index
      %v40 = arith.remui %v39, %v13 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v15 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<23520xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<752640xf32>
    }
    return
  }
}
""",
    '819be126207534d112d074209a0d88d5ffcbea7cd2cee9596c04c6f46a375366': """\
module {
  func.func @s407_archived_elementwise_in406(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<12xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<12xf32>
    }
    return
  }
}
""",
    '154f2f6121932088c2c4a5a5baec441a99259f9171a4f5e92837ad241402469e': """\
module {
  func.func @s408_archived_elementwise_in407(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<12xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<12xf32>
    }
    return
  }
}
""",
    '8f0ba56bd5a6d543bff7b1c941eb2e5ae8eb06df321f5a6dae2e56106c43f251': """\
module {
  func.func @s409_archived_elementwise_in408(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<12xf32>, %v4: memref<1xf32>, %v5: memref<12xf32>, %v6: index, %v7: memref<12xf32>, %v8: memref<12xf32>, %v9: index, %v10: memref<1152480xf32>, %v11: memref<12xf32>, %v12: memref<1152480xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 12 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<1152480xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<12xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<1152480xf32>
    }
    return
  }
}
""",
    'a225d7477b8df5c2d54e8e4b9cce7afd3615aa537f4929742255230503fdec65': """\
module {
  func.func @s417_archived_elementwise_in416(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 12 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<1152480xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<28812xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<1152480xf32>
    }
    return
  }
}
""",
    '85f826b2f76d495cde9810917275d4d3a503607086ad410e4e9d278f1a12ec27': """\
module {
  func.func @s418_archived_elementwise_in417(%v0: memref<28812xf32>, %v1: memref<28812xf32>, %v2: index, %v3: memref<1152480xf32>, %v4: memref<28812xf32>, %v5: memref<1152480xf32>, %v6: index, %v7: memref<1152480xf32>, %v8: memref<9604xf32>, %v9: memref<1152480xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 0x41800000 : f32
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 12 : index
    %v18 = arith.constant 49 : index
    %v19 = arith.constant 2401 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 4 : index
    %v24 = arith.constant 49 : index
    %v25 = arith.constant 2401 : index
    %v26 = arith.constant 28812 : index
    scf.for %v27 = %v20 to %v10 step %v21 {
      %v28 = memref.load %v3[%v27] : memref<1152480xf32>
      %v29 = arith.addi %v27, %v14 : index
      %v30 = arith.remui %v29, %v18 : index
      %v31 = arith.muli %v30, %v16 : index
      %v32 = arith.divui %v27, %v18 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v18 : index
      %v35 = arith.divui %v27, %v19 : index
      %v36 = arith.remui %v35, %v17 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.addi %v31, %v34 : index
      %v39 = arith.addi %v38, %v37 : index
      %v40 = memref.load %v0[%v39] : memref<28812xf32>
      %v41 = arith.mulf %v40, %v13 : f32
      %v42 = arith.addf %v28, %v41 : f32
      %v43 = arith.addi %v27, %v20 : index
      %v44 = arith.remui %v43, %v24 : index
      %v45 = arith.muli %v44, %v22 : index
      %v46 = arith.divui %v27, %v24 : index
      %v47 = arith.remui %v46, %v24 : index
      %v48 = arith.muli %v47, %v24 : index
      %v49 = arith.divui %v27, %v26 : index
      %v50 = arith.remui %v49, %v23 : index
      %v51 = arith.muli %v50, %v25 : index
      %v52 = arith.addi %v45, %v48 : index
      %v53 = arith.addi %v52, %v51 : index
      %v54 = memref.load %v8[%v53] : memref<9604xf32>
      %v55 = arith.addf %v42, %v54 : f32
      memref.store %v55, %v9[%v27] : memref<1152480xf32>
    }
    return
  }
}
""",
    '258a5150bb410f8b429379a190cbe445e9898dc5612f6be7ad64da62de195ad5': """\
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
    'ca25037cc5af86acd2040e58899fbd3d57719a9e8e7fb083d1c7168812d463cc': """\
module {
  func.func @s445_archived_elementwise_in444(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 10 : index
    %v14 = arith.constant 24 : index
    %v15 = arith.constant 32 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 768 : index
    %v18 = arith.constant 1176 : index
    %v19 = arith.constant 2304 : index
    %v20 = arith.constant 37632 : index
    %v21 = arith.constant 112896 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v15 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v15 : index
      %v27 = arith.remui %v26, %v14 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v13 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<1127424xf32>
      %v39 = arith.divui %v22, %v15 : index
      %v40 = arith.remui %v39, %v14 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v13 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<11760xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<376320xf32>
    }
    return
  }
}
""",
    '90ea5bdf6044b075bb23a2c663e6f399ed8b690e0745bd5e8633febfe450976e': """\
module {
  func.func @s449_archived_elementwise_in445(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index, %v7: memref<376320xf32>, %v8: memref<376320xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 24 : index
    %v18 = arith.constant 32 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 768 : index
    %v21 = arith.constant 1176 : index
    %v22 = arith.constant 2304 : index
    %v23 = arith.constant 37632 : index
    %v24 = arith.constant 112896 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 10 : index
    %v29 = arith.constant 24 : index
    %v30 = arith.constant 32 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 768 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 37632 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v30 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v30 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v29 : index
      %v44 = arith.muli %v43, %v30 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v28 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v18 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v18 : index
      %v55 = arith.remui %v54, %v17 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v16 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<1127424xf32>
      %v67 = arith.divui %v50, %v18 : index
      %v68 = arith.remui %v67, %v17 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v16 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<11760xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<376320xf32>
    }
    return
  }
}
""",
    '269a9d893f0c3c52d8b402bd8fa2cfd74defac117b6fa93f6fdff8f738187bdf': """\
module {
  func.func @s448_archived_elementwise_in447(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 10 : index
    %v14 = arith.constant 24 : index
    %v15 = arith.constant 32 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 768 : index
    %v18 = arith.constant 1176 : index
    %v19 = arith.constant 2304 : index
    %v20 = arith.constant 37632 : index
    %v21 = arith.constant 112896 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v15 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v15 : index
      %v27 = arith.remui %v26, %v14 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v13 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<1127424xf32>
      %v39 = arith.divui %v22, %v15 : index
      %v40 = arith.remui %v39, %v14 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v13 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<11760xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<376320xf32>
    }
    return
  }
}
""",
    'f696edfc55dab89a2ec4e7d3790a6bf870141fe5581ad9ff48509ae8b4e48dc7': """\
module {
  func.func @s453_archived_elementwise_in452(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<24xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<24xf32>
    }
    return
  }
}
""",
    'e008b9eb33cbaedbb50696a330fea55b8bb66110a0da21a8dc1dc95b09a34e65': """\
module {
  func.func @s454_archived_elementwise_in453(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index, %v7: memref<24xf32>, %v8: memref<24xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<24xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<24xf32>
    }
    return
  }
}
""",
    'e8c0f54f7cf784bf43622755c7fa0da2ab2b652371c52d2bda1e45d80674cdf5': """\
module {
  func.func @s455_archived_elementwise_in454(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index, %v7: memref<24xf32>, %v8: memref<24xf32>, %v9: index, %v10: memref<576240xf32>, %v11: memref<24xf32>, %v12: memref<576240xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<576240xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<24xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<576240xf32>
    }
    return
  }
}
""",
    'cdcc9b66743db2ef9178f5e84df49a1fc995c87b84da122fa7cfafff96a5438f': """\
module {
  func.func @s463_archived_elementwise_in462(%v0: memref<57624xf32>, %v1: memref<57624xf32>, %v2: index, %v3: memref<576240xf32>, %v4: memref<57624xf32>, %v5: memref<576240xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 24 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<576240xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<57624xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<576240xf32>
    }
    return
  }
}
""",
    '3ebb0050a9aca9dc11350a4946cd778344f127c516d1635263de6315c1f24d5c': """\
module {
  func.func @s484_archived_elementwise_in483(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 10 : index
    %v14 = arith.constant 24 : index
    %v15 = arith.constant 32 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 768 : index
    %v18 = arith.constant 1176 : index
    %v19 = arith.constant 2304 : index
    %v20 = arith.constant 37632 : index
    %v21 = arith.constant 112896 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v15 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v15 : index
      %v27 = arith.remui %v26, %v14 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v13 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<1127424xf32>
      %v39 = arith.divui %v22, %v15 : index
      %v40 = arith.remui %v39, %v14 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v13 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<11760xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<376320xf32>
    }
    return
  }
}
""",
    '8567697eb1506403821f5825bc6368c259c7990a87bdcf51ab8190f2dd666b2b': """\
module {
  func.func @s488_archived_elementwise_in484(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index, %v7: memref<376320xf32>, %v8: memref<376320xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x2B8CBCCC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 24 : index
    %v18 = arith.constant 32 : index
    %v19 = arith.constant 49 : index
    %v20 = arith.constant 768 : index
    %v21 = arith.constant 1176 : index
    %v22 = arith.constant 2304 : index
    %v23 = arith.constant 37632 : index
    %v24 = arith.constant 112896 : index
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 10 : index
    %v29 = arith.constant 24 : index
    %v30 = arith.constant 32 : index
    %v31 = arith.constant 49 : index
    %v32 = arith.constant 768 : index
    %v33 = arith.constant 1568 : index
    %v34 = arith.constant 37632 : index
    scf.for %v35 = %v25 to %v9 step %v26 {
      %v36 = arith.addi %v35, %v25 : index
      %v37 = arith.remui %v36, %v30 : index
      %v38 = arith.muli %v37, %v27 : index
      %v39 = arith.divui %v35, %v30 : index
      %v40 = arith.remui %v39, %v31 : index
      %v41 = arith.muli %v40, %v32 : index
      %v42 = arith.divui %v35, %v33 : index
      %v43 = arith.remui %v42, %v29 : index
      %v44 = arith.muli %v43, %v30 : index
      %v45 = arith.divui %v35, %v34 : index
      %v46 = arith.remui %v45, %v28 : index
      %v47 = arith.muli %v46, %v34 : index
      %v48 = arith.addi %v38, %v41 : index
      %v49 = arith.addi %v48, %v44 : index
      %v50 = arith.addi %v49, %v47 : index
      %v51 = arith.addi %v50, %v13 : index
      %v52 = arith.remui %v51, %v18 : index
      %v53 = arith.muli %v52, %v15 : index
      %v54 = arith.divui %v50, %v18 : index
      %v55 = arith.remui %v54, %v17 : index
      %v56 = arith.muli %v55, %v18 : index
      %v57 = arith.divui %v50, %v20 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v22 : index
      %v60 = arith.divui %v50, %v23 : index
      %v61 = arith.remui %v60, %v16 : index
      %v62 = arith.muli %v61, %v24 : index
      %v63 = arith.addi %v53, %v56 : index
      %v64 = arith.addi %v63, %v59 : index
      %v65 = arith.addi %v64, %v62 : index
      %v66 = memref.load %v3[%v65] : memref<1127424xf32>
      %v67 = arith.divui %v50, %v18 : index
      %v68 = arith.remui %v67, %v17 : index
      %v69 = arith.muli %v68, %v19 : index
      %v70 = arith.divui %v50, %v20 : index
      %v71 = arith.remui %v70, %v19 : index
      %v72 = arith.muli %v71, %v15 : index
      %v73 = arith.divui %v50, %v23 : index
      %v74 = arith.remui %v73, %v16 : index
      %v75 = arith.muli %v74, %v21 : index
      %v76 = arith.addi %v69, %v72 : index
      %v77 = arith.addi %v76, %v75 : index
      %v78 = memref.load %v0[%v77] : memref<11760xf32>
      %v79 = arith.cmpf ole, %v78, %v12 : f32
      %v80 = arith.select %v79, %v12, %v78 : f32
      %v81 = arith.divf %v66, %v80 : f32
      memref.store %v81, %v8[%v35] : memref<376320xf32>
    }
    return
  }
}
""",
    'd7be6661a0501055ed649a0982b132fb0a58dcdf5dd7c4b672a680427974627a': """\
module {
  func.func @s487_archived_elementwise_in486(%v0: memref<11760xf32>, %v1: memref<11760xf32>, %v2: index, %v3: memref<1127424xf32>, %v4: memref<11760xf32>, %v5: memref<376320xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x2B8CBCCC : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 10 : index
    %v14 = arith.constant 24 : index
    %v15 = arith.constant 32 : index
    %v16 = arith.constant 49 : index
    %v17 = arith.constant 768 : index
    %v18 = arith.constant 1176 : index
    %v19 = arith.constant 2304 : index
    %v20 = arith.constant 37632 : index
    %v21 = arith.constant 112896 : index
    scf.for %v22 = %v10 to %v6 step %v11 {
      %v23 = arith.addi %v22, %v10 : index
      %v24 = arith.remui %v23, %v15 : index
      %v25 = arith.muli %v24, %v12 : index
      %v26 = arith.divui %v22, %v15 : index
      %v27 = arith.remui %v26, %v14 : index
      %v28 = arith.muli %v27, %v15 : index
      %v29 = arith.divui %v22, %v17 : index
      %v30 = arith.remui %v29, %v16 : index
      %v31 = arith.muli %v30, %v19 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v13 : index
      %v34 = arith.muli %v33, %v21 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v3[%v37] : memref<1127424xf32>
      %v39 = arith.divui %v22, %v15 : index
      %v40 = arith.remui %v39, %v14 : index
      %v41 = arith.muli %v40, %v16 : index
      %v42 = arith.divui %v22, %v17 : index
      %v43 = arith.remui %v42, %v16 : index
      %v44 = arith.muli %v43, %v12 : index
      %v45 = arith.divui %v22, %v20 : index
      %v46 = arith.remui %v45, %v13 : index
      %v47 = arith.muli %v46, %v18 : index
      %v48 = arith.addi %v41, %v44 : index
      %v49 = arith.addi %v48, %v47 : index
      %v50 = memref.load %v0[%v49] : memref<11760xf32>
      %v51 = arith.cmpf ole, %v50, %v9 : f32
      %v52 = arith.select %v51, %v9, %v50 : f32
      %v53 = arith.divf %v38, %v52 : f32
      memref.store %v53, %v5[%v22] : memref<376320xf32>
    }
    return
  }
}
""",
    'e2ff0c2514c71baaaca509699eac9e43f011460c01610e3e2802851c50d5d3de': """\
module {
  func.func @s492_archived_elementwise_in491(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    scf.for %v11 = %v9 to %v6 step %v10 {
      %v12 = memref.load %v3[%v11] : memref<24xf32>
      %v13 = arith.addi %v9, %v9 : index
      %v14 = memref.load %v0[%v13] : memref<1xf32>
      %v15 = math.log %v14 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v16 = arith.cmpf ole, %v15, %v12 : f32
      %v17 = arith.select %v16, %v15, %v12 : f32
      memref.store %v17, %v5[%v11] : memref<24xf32>
    }
    return
  }
}
""",
    '6cec4c7d56db7881d479d3630424e9ce581f4ce9b51e7f49912dd334c9b8b1e2': """\
module {
  func.func @s493_archived_elementwise_in492(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index, %v7: memref<24xf32>, %v8: memref<24xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    scf.for %v16 = %v14 to %v9 step %v15 {
      %v17 = memref.load %v3[%v16] : memref<24xf32>
      %v18 = arith.addi %v12, %v12 : index
      %v19 = memref.load %v0[%v18] : memref<1xf32>
      %v20 = math.log %v19 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v21 = arith.cmpf ole, %v20, %v17 : f32
      %v22 = arith.select %v21, %v20, %v17 : f32
      %v23 = math.exp %v22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v23, %v8[%v16] : memref<24xf32>
    }
    return
  }
}
""",
    '6f0b75b1e0cc5729f448be34fcb448d6935ac9ceaa8d150a60054688a8bd9cd5': """\
module {
  func.func @s494_archived_elementwise_in493(%v0: memref<1xf32>, %v1: memref<1xf32>, %v2: index, %v3: memref<24xf32>, %v4: memref<1xf32>, %v5: memref<24xf32>, %v6: index, %v7: memref<24xf32>, %v8: memref<24xf32>, %v9: index, %v10: memref<576240xf32>, %v11: memref<24xf32>, %v12: memref<576240xf32>, %v13: index) {
    %v14 = arith.constant 0 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 24 : index
    %v24 = arith.constant 2401 : index
    scf.for %v25 = %v20 to %v13 step %v21 {
      %v26 = memref.load %v10[%v25] : memref<576240xf32>
      %v27 = arith.divui %v25, %v24 : index
      %v28 = arith.remui %v27, %v23 : index
      %v29 = arith.muli %v28, %v22 : index
      %v30 = memref.load %v3[%v29] : memref<24xf32>
      %v31 = arith.addi %v16, %v16 : index
      %v32 = memref.load %v0[%v31] : memref<1xf32>
      %v33 = math.log %v32 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %v34 = arith.cmpf ole, %v33, %v30 : f32
      %v35 = arith.select %v34, %v33, %v30 : f32
      %v36 = math.exp %v35 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v37 = arith.mulf %v26, %v36 : f32
      memref.store %v37, %v12[%v25] : memref<576240xf32>
    }
    return
  }
}
""",
    '4e1847d913c1f939ef3c7ae5c64766f19d253561ab43da385f4cc8b7cfa8f8c6': """\
module {
  func.func @s502_archived_elementwise_in501(%v0: memref<57624xf32>, %v1: memref<57624xf32>, %v2: index, %v3: memref<576240xf32>, %v4: memref<57624xf32>, %v5: memref<576240xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x41800000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 24 : index
    %v14 = arith.constant 49 : index
    %v15 = arith.constant 2401 : index
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<576240xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v14 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v14 : index
      %v22 = arith.remui %v21, %v14 : index
      %v23 = arith.muli %v22, %v14 : index
      %v24 = arith.divui %v16, %v15 : index
      %v25 = arith.remui %v24, %v13 : index
      %v26 = arith.muli %v25, %v15 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<57624xf32>
      %v30 = arith.mulf %v29, %v9 : f32
      %v31 = arith.addf %v17, %v30 : f32
      memref.store %v31, %v5[%v16] : memref<576240xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s8_archived_elementwise', 's9_archived_elementwise'], via='same_index', name='s9_archived_elementwise_in8', mode='drop', candidate=CANDIDATES['fc4242cbed5b693df86e65cbfbb81b7df9728068e08089297e7cb73ab7535946'])
    session = session.reorder('s9_archived_elementwise_in8', 's10_archived_reduce')
    session = session.reorder('s9_archived_elementwise_in8', 's11_archived_elementwise')
    session = session.reorder('s9_archived_elementwise_in8', 's12_archived_elementwise')
    session = session.fuse(['s9_archived_elementwise_in8', 's13_archived_elementwise'], via='same_index', name='s13_archived_elementwise_in9', mode='drop', candidate=CANDIDATES['efc6383b7f277fa1d51e069bc6a2d784d40e779412b48052d21028b4c3095802'])
    session = session.fuse(['s11_archived_elementwise', 's12_archived_elementwise'], via='same_index', name='s12_archived_elementwise_in11', mode='drop', candidate=CANDIDATES['f4eca7eb21eae2e641cb110a8eab504e8cfdb090945123eed237083e97c1cf73'])
    session = session.lower('s13_archived_elementwise_in9', 'loop.parallelize', at=[25], integers=[1728, 512])
    session = session.lower('s13_archived_elementwise_in9', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s12_archived_elementwise_in11', 'loop.parallelize', at=[15], integers=[1728, 512])
    session = session.lower('s12_archived_elementwise_in11', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s16_archived_elementwise', 's17_archived_elementwise'], via='same_index', name='s17_archived_elementwise_in16', mode='drop', candidate=CANDIDATES['09f732ec667789a0807630e79e74624879a81cebc78f39955f889c6c98bb5993'])
    session = session.fuse(['s17_archived_elementwise_in16', 's18_archived_elementwise'], via='same_index', name='s18_archived_elementwise_in17', mode='drop', candidate=CANDIDATES['14bd52a01edd10056b712b27a72ad2e6fb758be9129ae295b4857bff0ea7ac2a'])
    session = session.fuse(['s18_archived_elementwise_in17', 's19_archived_elementwise'], via='same_index', name='s19_archived_elementwise_in18', mode='drop', candidate=CANDIDATES['44d45626400969e62af9a0f8b5ac483abed7ed74de87cd260ae94fc89231c7e6'])
    session = session.lower('s19_archived_elementwise_in18', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s19_archived_elementwise_in18', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s26_archived_elementwise', 's27_archived_elementwise'], via='same_index', name='s27_archived_elementwise_in26', mode='drop', candidate=CANDIDATES['ff330c6b5c92089e19bd637d9bb39acbfb2134636c87a581460e0abf2d469ab0'])
    session = session.lower('s27_archived_elementwise_in26', 'loop.parallelize', at=[9], integers=[1728, 256])
    session = session.lower('s27_archived_elementwise_in26', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s50_archived_elementwise', 's51_archived_elementwise'], via='same_index', name='s51_archived_elementwise_in50', mode='drop', candidate=CANDIDATES['14f390a00b9d6eea55b2c47cfc2c1594052fa9ec432ba3b7b378a399d5f6bb93'])
    session = session.reorder('s51_archived_elementwise_in50', 's52_archived_reduce')
    session = session.reorder('s51_archived_elementwise_in50', 's53_archived_elementwise')
    session = session.reorder('s51_archived_elementwise_in50', 's54_archived_elementwise')
    session = session.fuse(['s51_archived_elementwise_in50', 's55_archived_elementwise'], via='same_index', name='s55_archived_elementwise_in51', mode='drop', candidate=CANDIDATES['759c56c4d49928476251a25b916c1383fd6ab05bb0feb03336d81d0473317a9d'])
    session = session.fuse(['s53_archived_elementwise', 's54_archived_elementwise'], via='same_index', name='s54_archived_elementwise_in53', mode='drop', candidate=CANDIDATES['0810a925a72f38c59baab6631b8f44c18337422a1f1ceb7f9c1cbce13ac9caa5'])
    session = session.lower('s55_archived_elementwise_in51', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s55_archived_elementwise_in51', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s54_archived_elementwise_in53', 'loop.parallelize', at=[15], integers=[864, 512])
    session = session.lower('s54_archived_elementwise_in53', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s58_archived_elementwise', 's59_archived_elementwise'], via='same_index', name='s59_archived_elementwise_in58', mode='drop', candidate=CANDIDATES['a88373b0e3ac346e41e7c6f015700f9002ff5b13f6590f4a94d683b8f32f44cf'])
    session = session.fuse(['s59_archived_elementwise_in58', 's60_archived_elementwise'], via='same_index', name='s60_archived_elementwise_in59', mode='drop', candidate=CANDIDATES['a68758dc04a52af7a8ec41e498330d3781dcc8fa3afb5653031e76e467c2532c'])
    session = session.fuse(['s60_archived_elementwise_in59', 's61_archived_elementwise'], via='same_index', name='s61_archived_elementwise_in60', mode='drop', candidate=CANDIDATES['edce68bea17ae884e5b0454f147471cb09cc5ec5f1b5a26b3669c4e3f8f021fd'])
    session = session.lower('s61_archived_elementwise_in60', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s61_archived_elementwise_in60', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s68_archived_elementwise', 's69_archived_elementwise'], via='same_index', name='s69_archived_elementwise_in68', mode='drop', candidate=CANDIDATES['864ad83326e3de4cec5a4b40262eadff4dd5fcc24f3d67970fedf547384c4574'])
    session = session.fuse(['s69_archived_elementwise_in68', 's70_archived_elementwise'], via='same_index', name='s70_archived_elementwise_in69', mode='drop', candidate=CANDIDATES['92f69c4b25ed70795a057b31e5a0a8ead2daa3838153fe4bc62393d52a9243e8'])
    session = session.lower('s70_archived_elementwise_in69', 'loop.parallelize', at=[16], integers=[1728, 256])
    session = session.lower('s70_archived_elementwise_in69', 'loop.vectorize', at=[23], integers=[4])
    session = session.fuse(['s77_archived_elementwise', 's78_archived_misc'], via='same_index', name='s78_archived_misc_in77', mode='drop', candidate=CANDIDATES['1ab728482641f962865c56ae30a23c5bc3c2744cd3566da7f48c340454f98367'])
    session = session.lower('s78_archived_misc_in77', 'loop.parallelize', at=[20], integers=[11760, 256])
    session = session.fuse(['s97_archived_elementwise', 's98_archived_elementwise'], via='same_index', name='s98_archived_elementwise_in97', mode='drop', candidate=CANDIDATES['49e8a8a323e3ae21983f88ceecc3c614252845661fe9ce7c007c448faa1ecfee'])
    session = session.reorder('s98_archived_elementwise_in97', 's99_archived_reduce')
    session = session.reorder('s98_archived_elementwise_in97', 's100_archived_elementwise')
    session = session.reorder('s98_archived_elementwise_in97', 's101_archived_elementwise')
    session = session.fuse(['s98_archived_elementwise_in97', 's102_archived_elementwise'], via='same_index', name='s102_archived_elementwise_in98', mode='drop', candidate=CANDIDATES['e4ed67db0db9dd0567caff112c67ae956b9793ec09d4d456f5d212c27c93aa64'])
    session = session.fuse(['s100_archived_elementwise', 's101_archived_elementwise'], via='same_index', name='s101_archived_elementwise_in100', mode='drop', candidate=CANDIDATES['922335b9775c042444101914b7b4e58eb39379b42ce240bf6a2c5b64e273f377'])
    session = session.lower('s102_archived_elementwise_in98', 'loop.parallelize', at=[25], integers=[1728, 512])
    session = session.lower('s102_archived_elementwise_in98', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s101_archived_elementwise_in100', 'loop.parallelize', at=[15], integers=[2940, 512])
    session = session.lower('s101_archived_elementwise_in100', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s105_archived_elementwise', 's106_archived_elementwise'], via='same_index', name='s106_archived_elementwise_in105', mode='drop', candidate=CANDIDATES['7e5456f6649cfb134e6ec26f6680914cb8dec395ebaa9e469fadbbe17dae9df0'])
    session = session.fuse(['s106_archived_elementwise_in105', 's107_archived_elementwise'], via='same_index', name='s107_archived_elementwise_in106', mode='drop', candidate=CANDIDATES['863d5e34dca35a42fbec566b6b8268f45a4076975c2bb8cb2050ee151bcb9a4e'])
    session = session.fuse(['s107_archived_elementwise_in106', 's108_archived_elementwise'], via='same_index', name='s108_archived_elementwise_in107', mode='drop', candidate=CANDIDATES['d6c2ecec2380caf42d2e037293e48e7dd1ae4339f89da99c85910d8e81e2bfae'])
    session = session.lower('s108_archived_elementwise_in107', 'loop.parallelize', at=[11], integers=[864, 512])
    session = session.lower('s108_archived_elementwise_in107', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s115_archived_elementwise', 's116_archived_elementwise'], via='same_index', name='s116_archived_elementwise_in115', mode='drop', candidate=CANDIDATES['de27616bec31edb54a9c90b474e7365defd9827c39bb84af81dc17ea8fa0179b'])
    session = session.lower('s116_archived_elementwise_in115', 'loop.parallelize', at=[9], integers=[1728, 128])
    session = session.lower('s116_archived_elementwise_in115', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s139_archived_elementwise', 's140_archived_elementwise'], via='same_index', name='s140_archived_elementwise_in139', mode='drop', candidate=CANDIDATES['d283ad096356fb70f793567f961633f8bc3b633559b15316ef9529814e5ad2c4'])
    session = session.reorder('s140_archived_elementwise_in139', 's141_archived_reduce')
    session = session.reorder('s140_archived_elementwise_in139', 's142_archived_elementwise')
    session = session.reorder('s140_archived_elementwise_in139', 's143_archived_elementwise')
    session = session.fuse(['s140_archived_elementwise_in139', 's144_archived_elementwise'], via='same_index', name='s144_archived_elementwise_in140', mode='drop', candidate=CANDIDATES['6bfe48cce0d3ca3d49c1042e5d9ebb1c7511d48b40dbc58ff6cb30d24820560f'])
    session = session.fuse(['s142_archived_elementwise', 's143_archived_elementwise'], via='same_index', name='s143_archived_elementwise_in142', mode='drop', candidate=CANDIDATES['12e1958164d7c93a7b711380d1ecc8e95105591453f9c629ae1317a63affd7d0'])
    session = session.lower('s144_archived_elementwise_in140', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s144_archived_elementwise_in140', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s143_archived_elementwise_in142', 'loop.parallelize', at=[15], integers=[864, 512])
    session = session.lower('s143_archived_elementwise_in142', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s147_archived_elementwise', 's148_archived_elementwise'], via='same_index', name='s148_archived_elementwise_in147', mode='drop', candidate=CANDIDATES['4ba76ee4fd6322fc8799e56f30a8903a457854fd0c134a935d797ec10a097a92'])
    session = session.fuse(['s148_archived_elementwise_in147', 's149_archived_elementwise'], via='same_index', name='s149_archived_elementwise_in148', mode='drop', candidate=CANDIDATES['04a0778b1fe596d7a00b936ad80ab4592bf0066f769b6c344a5a74814408469a'])
    session = session.fuse(['s149_archived_elementwise_in148', 's150_archived_elementwise'], via='same_index', name='s150_archived_elementwise_in149', mode='drop', candidate=CANDIDATES['c56a860277e8c4a8f8c628144a93c0a7c24ec4afed8512843fd506b9d2120dc8'])
    session = session.lower('s150_archived_elementwise_in149', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s150_archived_elementwise_in149', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s157_archived_elementwise', 's158_archived_elementwise'], via='same_index', name='s158_archived_elementwise_in157', mode='drop', candidate=CANDIDATES['c0d747f4c3bd31e82351495ce85415c861baaf1c5f4481b9be6bc04cc5f581b2'])
    session = session.fuse(['s158_archived_elementwise_in157', 's159_archived_elementwise'], via='same_index', name='s159_archived_elementwise_in158', mode='drop', candidate=CANDIDATES['23fb7e406308124fa0e337c3ed51ef17dfd2410955cd4ee387fbd7c61331754c'])
    session = session.lower('s159_archived_elementwise_in158', 'loop.parallelize', at=[16], integers=[4502, 512])
    session = session.lower('s159_archived_elementwise_in158', 'loop.vectorize', at=[23], integers=[4])
    session = session.fuse(['s166_archived_elementwise', 's167_archived_misc'], via='same_index', name='s167_archived_misc_in166', mode='drop', candidate=CANDIDATES['f2e93bf4baaabeab4be3ec10972f63393fb8294844b8ac64666d57f35563b610'])
    session = session.lower('s167_archived_misc_in166', 'loop.parallelize', at=[20], integers=[5880, 256])
    session = session.fuse(['s186_archived_elementwise', 's187_archived_elementwise'], via='same_index', name='s187_archived_elementwise_in186', mode='drop', candidate=CANDIDATES['497b05e5690b428b4d067eb04123fe1455410a1277938f8430801a7384afb1cc'])
    session = session.reorder('s187_archived_elementwise_in186', 's188_archived_reduce')
    session = session.reorder('s187_archived_elementwise_in186', 's189_archived_elementwise')
    session = session.reorder('s187_archived_elementwise_in186', 's190_archived_elementwise')
    session = session.fuse(['s187_archived_elementwise_in186', 's191_archived_elementwise'], via='same_index', name='s191_archived_elementwise_in187', mode='drop', candidate=CANDIDATES['0bb31162637f0ca50979eca533f213ff00290347d6e9c9f3dbcc1140859dfe35'])
    session = session.fuse(['s189_archived_elementwise', 's190_archived_elementwise'], via='same_index', name='s190_archived_elementwise_in189', mode='drop', candidate=CANDIDATES['a7a0b290b077d619a5117f81a12d9712bd51d6bf272dcabd14a8761ada122e44'])
    session = session.lower('s191_archived_elementwise_in187', 'loop.parallelize', at=[25], integers=[864, 512])
    session = session.lower('s191_archived_elementwise_in187', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s190_archived_elementwise_in189', 'loop.parallelize', at=[15], integers=[1728, 256])
    session = session.lower('s190_archived_elementwise_in189', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s194_archived_elementwise', 's195_archived_elementwise'], via='same_index', name='s195_archived_elementwise_in194', mode='drop', candidate=CANDIDATES['de57fb3f4e472882c696b168f1232c96a23dc9070376926165d3fa96e0f82cd3'])
    session = session.fuse(['s195_archived_elementwise_in194', 's196_archived_elementwise'], via='same_index', name='s196_archived_elementwise_in195', mode='drop', candidate=CANDIDATES['292ad9f112a3ed10385f59d031d65d8061b204486fa91d48226c5708c7d1c186'])
    session = session.fuse(['s196_archived_elementwise_in195', 's197_archived_elementwise'], via='same_index', name='s197_archived_elementwise_in196', mode='drop', candidate=CANDIDATES['41ec3bf1c0fb1d90245d6ef21dea4f5fbf28c1628b12689ff8fa636d2a6d7fbe'])
    session = session.lower('s197_archived_elementwise_in196', 'loop.parallelize', at=[11], integers=[864, 512])
    session = session.lower('s197_archived_elementwise_in196', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s204_archived_elementwise', 's205_archived_elementwise'], via='same_index', name='s205_archived_elementwise_in204', mode='drop', candidate=CANDIDATES['ac13b0e4e9f299dbfb0c001d265b13dae2a4a9daa90c1033c2216044bc6ae831'])
    session = session.lower('s205_archived_elementwise_in204', 'loop.parallelize', at=[9], integers=[432, 1024])
    session = session.lower('s205_archived_elementwise_in204', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s228_archived_elementwise', 's229_archived_elementwise'], via='same_index', name='s229_archived_elementwise_in228', mode='drop', candidate=CANDIDATES['fe39e5d084843716f8d2840ceb5fefaaae9ff1321faa7e5d06223a98c9f8677b'])
    session = session.reorder('s229_archived_elementwise_in228', 's230_archived_reduce')
    session = session.reorder('s229_archived_elementwise_in228', 's231_archived_elementwise')
    session = session.reorder('s229_archived_elementwise_in228', 's232_archived_elementwise')
    session = session.fuse(['s229_archived_elementwise_in228', 's233_archived_elementwise'], via='same_index', name='s233_archived_elementwise_in229', mode='drop', candidate=CANDIDATES['cefbb15496c70930e8d28e597a3c13a89aee8266ef094c77a1cb487cbc45f286'])
    session = session.fuse(['s231_archived_elementwise', 's232_archived_elementwise'], via='same_index', name='s232_archived_elementwise_in231', mode='drop', candidate=CANDIDATES['eb19cccd5de228d086541ca22f4606f3b5f5b8b1ae7cea16e26f09c308147439'])
    session = session.lower('s233_archived_elementwise_in229', 'loop.parallelize', at=[25], integers=[864, 512])
    session = session.lower('s233_archived_elementwise_in229', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s232_archived_elementwise_in231', 'loop.parallelize', at=[15], integers=[864, 1024])
    session = session.lower('s232_archived_elementwise_in231', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s236_archived_elementwise', 's237_archived_elementwise'], via='same_index', name='s237_archived_elementwise_in236', mode='drop', candidate=CANDIDATES['88fb4104c038b71ae2d18a36e0514f70538638b4a44d399b4aa8772fe4aabfc2'])
    session = session.fuse(['s237_archived_elementwise_in236', 's238_archived_elementwise'], via='same_index', name='s238_archived_elementwise_in237', mode='drop', candidate=CANDIDATES['4e1ba7fc19eeaccabcf529169800dc9b7205b03a26aa1ad57b706f75ce15a121'])
    session = session.fuse(['s238_archived_elementwise_in237', 's239_archived_elementwise'], via='same_index', name='s239_archived_elementwise_in238', mode='drop', candidate=CANDIDATES['be79d2dd2292e35bd349b5c4ffc5695a1c033932d3d972123485913aa7d090df'])
    session = session.lower('s239_archived_elementwise_in238', 'loop.parallelize', at=[11], integers=[864, 512])
    session = session.lower('s239_archived_elementwise_in238', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s246_archived_elementwise', 's247_archived_elementwise'], via='same_index', name='s247_archived_elementwise_in246', mode='drop', candidate=CANDIDATES['5d5585f6b448297bdb34f5e1aef4233b2d3021a6cf067231c03b3a31f3b60924'])
    session = session.fuse(['s247_archived_elementwise_in246', 's248_archived_elementwise'], via='same_index', name='s248_archived_elementwise_in247', mode='drop', candidate=CANDIDATES['e0730745daee42850bf75ee1a050c1be460cef89695a1ae784caa4377109aca3'])
    session = session.lower('s248_archived_elementwise_in247', 'loop.parallelize', at=[16], integers=[432, 1024])
    session = session.lower('s248_archived_elementwise_in247', 'loop.vectorize', at=[23], integers=[4])
    session = session.fuse(['s255_archived_elementwise', 's256_archived_misc'], via='same_index', name='s256_archived_misc_in255', mode='drop', candidate=CANDIDATES['55008b11e4a734b535f45da51f7258fc5b9f397657c08deac171ece2bdcf90fe'])
    session = session.lower('s256_archived_misc_in255', 'loop.parallelize', at=[20], integers=[5880, 128])
    session = session.fuse(['s271_archived_elementwise', 's272_archived_elementwise'], via='same_index', name='s272_archived_elementwise_in271', mode='drop', candidate=CANDIDATES['fd766487151e2020d73bdc98b2f7a5ee76422c82bcdc66d1f2cb84e34ebfc3f5'])
    session = session.reorder('s272_archived_elementwise_in271', 's273_archived_reduce')
    session = session.reorder('s272_archived_elementwise_in271', 's274_archived_elementwise')
    session = session.reorder('s272_archived_elementwise_in271', 's275_archived_elementwise')
    session = session.fuse(['s272_archived_elementwise_in271', 's276_archived_elementwise'], via='same_index', name='s276_archived_elementwise_in272', mode='drop', candidate=CANDIDATES['8592fd639863b7036917d1507a148603cd4d8befbf7e65aac10d8800ec5ace5d'])
    session = session.fuse(['s274_archived_elementwise', 's275_archived_elementwise'], via='same_index', name='s275_archived_elementwise_in274', mode='drop', candidate=CANDIDATES['3ea2890f5c42548db4443a8acf05dd904496662f87d0448185aebc5155c25bdf'])
    session = session.lower('s276_archived_elementwise_in272', 'loop.parallelize', at=[25], integers=[5880, 128])
    session = session.lower('s276_archived_elementwise_in272', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s275_archived_elementwise_in274', 'loop.parallelize', at=[15], integers=[864, 256])
    session = session.lower('s275_archived_elementwise_in274', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s279_archived_elementwise', 's280_archived_elementwise'], via='same_index', name='s280_archived_elementwise_in279', mode='drop', candidate=CANDIDATES['8516a6901a34cf0ffc19584f95d176d84e1bb308c705c625c39fbba89876fdb0'])
    session = session.fuse(['s280_archived_elementwise_in279', 's281_archived_elementwise'], via='same_index', name='s281_archived_elementwise_in280', mode='drop', candidate=CANDIDATES['9da83c919f8105ac63560e2db96762ee4c465a895854c2e7fbb948a255d632bb'])
    session = session.fuse(['s281_archived_elementwise_in280', 's282_archived_elementwise'], via='same_index', name='s282_archived_elementwise_in281', mode='drop', candidate=CANDIDATES['5d5fae1a5798b9fb482b31b5edd26677c45ed0ee5963200ef9deb508cf25a44e'])
    session = session.lower('s282_archived_elementwise_in281', 'loop.parallelize', at=[11], integers=[864, 512])
    session = session.lower('s282_archived_elementwise_in281', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s289_archived_elementwise', 's290_archived_elementwise'], via='same_index', name='s290_archived_elementwise_in289', mode='drop', candidate=CANDIDATES['9a0565c972e80f553e504f910a935e8bcf5d04e1a78255d513591258973f13df'])
    session = session.lower('s290_archived_elementwise_in289', 'loop.parallelize', at=[9], integers=[432, 1024])
    session = session.lower('s290_archived_elementwise_in289', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s313_archived_elementwise', 's314_archived_elementwise'], via='same_index', name='s314_archived_elementwise_in313', mode='drop', candidate=CANDIDATES['f00722b9a2c206ba2fcf690fe047fc8b1969eb8887712e4dfef34094e5594184'])
    session = session.reorder('s314_archived_elementwise_in313', 's315_archived_reduce')
    session = session.reorder('s314_archived_elementwise_in313', 's316_archived_elementwise')
    session = session.reorder('s314_archived_elementwise_in313', 's317_archived_elementwise')
    session = session.fuse(['s314_archived_elementwise_in313', 's318_archived_elementwise'], via='same_index', name='s318_archived_elementwise_in314', mode='drop', candidate=CANDIDATES['c2ff645302b42cbfc3f2704e041603cff3ca043dd103b2548602da326124e631'])
    session = session.fuse(['s316_archived_elementwise', 's317_archived_elementwise'], via='same_index', name='s317_archived_elementwise_in316', mode='drop', candidate=CANDIDATES['4748f3acc34551b30f6b5867d87006a8fa8a3288fe4da3013ee9149d704277e4'])
    session = session.lower('s318_archived_elementwise_in314', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s318_archived_elementwise_in314', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s317_archived_elementwise_in316', 'loop.parallelize', at=[15], integers=[864, 512])
    session = session.lower('s317_archived_elementwise_in316', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s321_archived_elementwise', 's322_archived_elementwise'], via='same_index', name='s322_archived_elementwise_in321', mode='drop', candidate=CANDIDATES['16e7ad79588c13f3342bc4c5e83ec21ee0da06afa2b7d23e456d6492d332cc35'])
    session = session.fuse(['s322_archived_elementwise_in321', 's323_archived_elementwise'], via='same_index', name='s323_archived_elementwise_in322', mode='drop', candidate=CANDIDATES['f8bca6e18ec34729f2c88f29cbe0f93d29b17801d6407f1553983ee175d8146d'])
    session = session.fuse(['s323_archived_elementwise_in322', 's324_archived_elementwise'], via='same_index', name='s324_archived_elementwise_in323', mode='drop', candidate=CANDIDATES['9336a16f909cdbfa87de5ac9a7fbc447a74fa6b78fcec4a5e4a484e66e8a9969'])
    session = session.lower('s324_archived_elementwise_in323', 'loop.parallelize', at=[11], integers=[216, 1024])
    session = session.lower('s324_archived_elementwise_in323', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s331_archived_elementwise', 's332_archived_elementwise'], via='same_index', name='s332_archived_elementwise_in331', mode='drop', candidate=CANDIDATES['8eec9ceb2db204a603e4b95ae66bf6234784c8e8b62c50804fa249849f2ba5b7'])
    session = session.fuse(['s332_archived_elementwise_in331', 's333_archived_elementwise'], via='same_index', name='s333_archived_elementwise_in332', mode='drop', candidate=CANDIDATES['7ee180ea7b703d0b13d9f579ad2291d8d87e6e3e39880933dad5f072110345ac'])
    session = session.lower('s333_archived_elementwise_in332', 'loop.parallelize', at=[16], integers=[432, 1024])
    session = session.lower('s333_archived_elementwise_in332', 'loop.vectorize', at=[23], integers=[4])
    session = session.fuse(['s340_archived_elementwise', 's341_archived_misc'], via='same_index', name='s341_archived_misc_in340', mode='drop', candidate=CANDIDATES['f8c03e17cd7d157ce1ec40ca2e56cbd73859bd3fbcb3319e4dc9f3be8c8bf16a'])
    session = session.lower('s341_archived_misc_in340', 'loop.parallelize', at=[20], integers=[2940, 256])
    session = session.fuse(['s356_archived_elementwise', 's357_archived_elementwise'], via='same_index', name='s357_archived_elementwise_in356', mode='drop', candidate=CANDIDATES['b8afa45e8b9d9a01462e5dc7a7ed692fba46daf2e56dfb4862e868ae97f4c763'])
    session = session.reorder('s357_archived_elementwise_in356', 's358_archived_reduce')
    session = session.reorder('s357_archived_elementwise_in356', 's359_archived_elementwise')
    session = session.reorder('s357_archived_elementwise_in356', 's360_archived_elementwise')
    session = session.fuse(['s357_archived_elementwise_in356', 's361_archived_elementwise'], via='same_index', name='s361_archived_elementwise_in357', mode='drop', candidate=CANDIDATES['c8ee493b60bbaf79f07feaf37f1f23a3bc53b6ad0917ec166045a54c030ba0d6'])
    session = session.fuse(['s359_archived_elementwise', 's360_archived_elementwise'], via='same_index', name='s360_archived_elementwise_in359', mode='drop', candidate=CANDIDATES['04597a7ca2bb4aa27323fa1a94a54c3063dd005fb0abd0405aa92fdfa3562b63'])
    session = session.lower('s361_archived_elementwise_in357', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s361_archived_elementwise_in357', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s360_archived_elementwise_in359', 'loop.parallelize', at=[15], integers=[735, 1024])
    session = session.lower('s360_archived_elementwise_in359', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s364_archived_elementwise', 's365_archived_elementwise'], via='same_index', name='s365_archived_elementwise_in364', mode='drop', candidate=CANDIDATES['3afbc63eef4cf07ea83b0d122524bb93f646ecf06c65d21687af253e840aee05'])
    session = session.fuse(['s365_archived_elementwise_in364', 's366_archived_elementwise'], via='same_index', name='s366_archived_elementwise_in365', mode='drop', candidate=CANDIDATES['7225a996fab704c1deb2cb375726e2ac0263eee2efcc3bdb35885e5888160c5c'])
    session = session.fuse(['s366_archived_elementwise_in365', 's367_archived_elementwise'], via='same_index', name='s367_archived_elementwise_in366', mode='drop', candidate=CANDIDATES['2de98ce2be202c818a2a24346123c673f73b5b80e85e42c76ffc4ba523de77af'])
    session = session.lower('s367_archived_elementwise_in366', 'loop.parallelize', at=[11], integers=[216, 1024])
    session = session.lower('s367_archived_elementwise_in366', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s374_archived_elementwise', 's375_archived_elementwise'], via='same_index', name='s375_archived_elementwise_in374', mode='drop', candidate=CANDIDATES['b34ca44004a5b08f2122e08dd6f0dc00742f11ed9e34ae3588db3ac6bae55b3a'])
    session = session.lower('s375_archived_elementwise_in374', 'loop.parallelize', at=[9], integers=[432, 1024])
    session = session.lower('s375_archived_elementwise_in374', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s398_archived_elementwise', 's399_archived_elementwise'], via='same_index', name='s399_archived_elementwise_in398', mode='drop', candidate=CANDIDATES['e3cec7866bd6c01d7ecf1714011466dcf2865d302552298b6f81355f14669c92'])
    session = session.reorder('s399_archived_elementwise_in398', 's400_archived_reduce')
    session = session.reorder('s399_archived_elementwise_in398', 's401_archived_elementwise')
    session = session.reorder('s399_archived_elementwise_in398', 's402_archived_elementwise')
    session = session.fuse(['s399_archived_elementwise_in398', 's403_archived_elementwise'], via='same_index', name='s403_archived_elementwise_in399', mode='drop', candidate=CANDIDATES['685a90af4a0158dc98c8d0833c68d486b958187fd20c9eda4e32f6d0e1f603b6'])
    session = session.fuse(['s401_archived_elementwise', 's402_archived_elementwise'], via='same_index', name='s402_archived_elementwise_in401', mode='drop', candidate=CANDIDATES['5f762e85d3a1eb64d61a57524a732052f56f289701d4fa8b7311023a46be2f7e'])
    session = session.lower('s403_archived_elementwise_in399', 'loop.parallelize', at=[25], integers=[5880, 128])
    session = session.lower('s403_archived_elementwise_in399', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s402_archived_elementwise_in401', 'loop.parallelize', at=[15], integers=[864, 512])
    session = session.lower('s402_archived_elementwise_in401', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s406_archived_elementwise', 's407_archived_elementwise'], via='same_index', name='s407_archived_elementwise_in406', mode='drop', candidate=CANDIDATES['819be126207534d112d074209a0d88d5ffcbea7cd2cee9596c04c6f46a375366'])
    session = session.fuse(['s407_archived_elementwise_in406', 's408_archived_elementwise'], via='same_index', name='s408_archived_elementwise_in407', mode='drop', candidate=CANDIDATES['154f2f6121932088c2c4a5a5baec441a99259f9171a4f5e92837ad241402469e'])
    session = session.fuse(['s408_archived_elementwise_in407', 's409_archived_elementwise'], via='same_index', name='s409_archived_elementwise_in408', mode='drop', candidate=CANDIDATES['8f0ba56bd5a6d543bff7b1c941eb2e5ae8eb06df321f5a6dae2e56106c43f251'])
    session = session.lower('s409_archived_elementwise_in408', 'loop.parallelize', at=[11], integers=[432, 1024])
    session = session.lower('s409_archived_elementwise_in408', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s416_archived_elementwise', 's417_archived_elementwise'], via='same_index', name='s417_archived_elementwise_in416', mode='drop', candidate=CANDIDATES['a225d7477b8df5c2d54e8e4b9cce7afd3615aa537f4929742255230503fdec65'])
    session = session.fuse(['s417_archived_elementwise_in416', 's418_archived_elementwise'], via='same_index', name='s418_archived_elementwise_in417', mode='drop', candidate=CANDIDATES['85f826b2f76d495cde9810917275d4d3a503607086ad410e4e9d278f1a12ec27'])
    session = session.lower('s418_archived_elementwise_in417', 'loop.parallelize', at=[16], integers=[432, 1024])
    session = session.lower('s418_archived_elementwise_in417', 'loop.vectorize', at=[23], integers=[4])
    session = session.fuse(['s425_archived_elementwise', 's426_archived_misc'], via='same_index', name='s426_archived_misc_in425', mode='drop', candidate=CANDIDATES['258a5150bb410f8b429379a190cbe445e9898dc5612f6be7ad64da62de195ad5'])
    session = session.lower('s426_archived_misc_in425', 'loop.parallelize', at=[20], integers=[5880, 128])
    session = session.fuse(['s444_archived_elementwise', 's445_archived_elementwise'], via='same_index', name='s445_archived_elementwise_in444', mode='drop', candidate=CANDIDATES['ca25037cc5af86acd2040e58899fbd3d57719a9e8e7fb083d1c7168812d463cc'])
    session = session.reorder('s445_archived_elementwise_in444', 's446_archived_reduce')
    session = session.reorder('s445_archived_elementwise_in444', 's447_archived_elementwise')
    session = session.reorder('s445_archived_elementwise_in444', 's448_archived_elementwise')
    session = session.fuse(['s445_archived_elementwise_in444', 's449_archived_elementwise'], via='same_index', name='s449_archived_elementwise_in445', mode='drop', candidate=CANDIDATES['90ea5bdf6044b075bb23a2c663e6f399ed8b690e0745bd5e8633febfe450976e'])
    session = session.fuse(['s447_archived_elementwise', 's448_archived_elementwise'], via='same_index', name='s448_archived_elementwise_in447', mode='drop', candidate=CANDIDATES['269a9d893f0c3c52d8b402bd8fa2cfd74defac117b6fa93f6fdff8f738187bdf'])
    session = session.lower('s449_archived_elementwise_in445', 'loop.parallelize', at=[25], integers=[432, 512])
    session = session.lower('s449_archived_elementwise_in445', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s448_archived_elementwise_in447', 'loop.parallelize', at=[15], integers=[1728, 128])
    session = session.lower('s448_archived_elementwise_in447', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s452_archived_elementwise', 's453_archived_elementwise'], via='same_index', name='s453_archived_elementwise_in452', mode='drop', candidate=CANDIDATES['f696edfc55dab89a2ec4e7d3790a6bf870141fe5581ad9ff48509ae8b4e48dc7'])
    session = session.fuse(['s453_archived_elementwise_in452', 's454_archived_elementwise'], via='same_index', name='s454_archived_elementwise_in453', mode='drop', candidate=CANDIDATES['e008b9eb33cbaedbb50696a330fea55b8bb66110a0da21a8dc1dc95b09a34e65'])
    session = session.fuse(['s454_archived_elementwise_in453', 's455_archived_elementwise'], via='same_index', name='s455_archived_elementwise_in454', mode='drop', candidate=CANDIDATES['e8c0f54f7cf784bf43622755c7fa0da2ab2b652371c52d2bda1e45d80674cdf5'])
    session = session.lower('s455_archived_elementwise_in454', 'loop.parallelize', at=[11], integers=[432, 1024])
    session = session.lower('s455_archived_elementwise_in454', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s462_archived_elementwise', 's463_archived_elementwise'], via='same_index', name='s463_archived_elementwise_in462', mode='drop', candidate=CANDIDATES['cdcc9b66743db2ef9178f5e84df49a1fc995c87b84da122fa7cfafff96a5438f'])
    session = session.lower('s463_archived_elementwise_in462', 'loop.parallelize', at=[9], integers=[432, 512])
    session = session.lower('s463_archived_elementwise_in462', 'loop.vectorize', at=[16], integers=[4])
    session = session.fuse(['s483_archived_elementwise', 's484_archived_elementwise'], via='same_index', name='s484_archived_elementwise_in483', mode='drop', candidate=CANDIDATES['3ebb0050a9aca9dc11350a4946cd778344f127c516d1635263de6315c1f24d5c'])
    session = session.reorder('s484_archived_elementwise_in483', 's485_archived_reduce')
    session = session.reorder('s484_archived_elementwise_in483', 's486_archived_elementwise')
    session = session.reorder('s484_archived_elementwise_in483', 's487_archived_elementwise')
    session = session.fuse(['s484_archived_elementwise_in483', 's488_archived_elementwise'], via='same_index', name='s488_archived_elementwise_in484', mode='drop', candidate=CANDIDATES['8567697eb1506403821f5825bc6368c259c7990a87bdcf51ab8190f2dd666b2b'])
    session = session.fuse(['s486_archived_elementwise', 's487_archived_elementwise'], via='same_index', name='s487_archived_elementwise_in486', mode='drop', candidate=CANDIDATES['d7be6661a0501055ed649a0982b132fb0a58dcdf5dd7c4b672a680427974627a'])
    session = session.lower('s488_archived_elementwise_in484', 'loop.parallelize', at=[25], integers=[1728, 512])
    session = session.lower('s488_archived_elementwise_in484', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s487_archived_elementwise_in486', 'loop.parallelize', at=[15], integers=[1728, 128])
    session = session.lower('s487_archived_elementwise_in486', 'loop.vectorize', at=[22], integers=[4])
    session = session.fuse(['s491_archived_elementwise', 's492_archived_elementwise'], via='same_index', name='s492_archived_elementwise_in491', mode='drop', candidate=CANDIDATES['e2ff0c2514c71baaaca509699eac9e43f011460c01610e3e2802851c50d5d3de'])
    session = session.fuse(['s492_archived_elementwise_in491', 's493_archived_elementwise'], via='same_index', name='s493_archived_elementwise_in492', mode='drop', candidate=CANDIDATES['6cec4c7d56db7881d479d3630424e9ce581f4ce9b51e7f49912dd334c9b8b1e2'])
    session = session.fuse(['s493_archived_elementwise_in492', 's494_archived_elementwise'], via='same_index', name='s494_archived_elementwise_in493', mode='drop', candidate=CANDIDATES['6f0b75b1e0cc5729f448be34fcb448d6935ac9ceaa8d150a60054688a8bd9cd5'])
    session = session.lower('s494_archived_elementwise_in493', 'loop.parallelize', at=[11], integers=[1728, 512])
    session = session.lower('s494_archived_elementwise_in493', 'loop.vectorize', at=[18], integers=[4])
    session = session.fuse(['s501_archived_elementwise', 's502_archived_elementwise'], via='same_index', name='s502_archived_elementwise_in501', mode='drop', candidate=CANDIDATES['4e1847d913c1f939ef3c7ae5c64766f19d253561ab43da385f4cc8b7cfa8f8c6'])
    session = session.lower('s502_archived_elementwise_in501', 'loop.parallelize', at=[9], integers=[432, 512])
    session = session.lower('s502_archived_elementwise_in501', 'loop.vectorize', at=[16], integers=[4])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[5880, 256])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_1', 'loop.map_output_folds', at=[7], integers=[980, 32])
    session = session.lower('s2_archived_layernorm_apply_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.parallelize', at=[3], integers=[5880, 128])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 256])
    session = session.lower('s4_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s5_archived_cat', 'loop.parallelize', at=[6], integers=[432, 128])
    session = session.lower('s6_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[735], policy='a100-tf32-mma/v1')
    session = session.lower('s6_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[35280, 256])
    session = session.lower('s7_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s10_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s14_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower(['s15_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s15_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s20_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s22_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[17, 1, 10, 3])
    session = session.lower('s23_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s24_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 512])
    session = session.lower('s28_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s28_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 36, 7])
    session = session.lower('s28_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s29_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s30_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 256])
    session = session.lower(['s31_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s31_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s32_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s33_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 512])
    session = session.lower('s35_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s37_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s38_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s38_addmm'], 'contraction.strided_leaf', names=['s38_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s40_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s41_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s43_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 512])
    session = session.lower('s44_archived_misc', 'loop.parallelize', at=[8], integers=[11760, 256])
    session = session.lower('s45_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 256])
    session = session.lower('s46_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s47_archived_cat', 'loop.parallelize', at=[6], integers=[864, 512])
    session = session.lower('s48_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[735], policy='a100-tf32-mma/v1')
    session = session.lower('s48_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[35280, 256])
    session = session.lower('s49_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s52_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s56_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s57_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s57_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s62_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[169, 512])
    session = session.lower('s64_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[17, 1, 10, 3])
    session = session.lower('s65_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 512])
    session = session.lower('s71_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s71_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[5227, 1, 18, 7])
    session = session.lower('s71_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s72_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s73_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 512])
    session = session.lower(['s74_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s74_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s75_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 1024])
    session = session.lower('s76_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s81_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s82_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s82_addmm'], 'contraction.strided_leaf', names=['s82_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s84_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s87_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s88_archived_cat', 'loop.parallelize', at=[9], integers=[11760, 256])
    session = session.lower('s89_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s90_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s92_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 256])
    session = session.lower('s93_archived_misc', 'loop.parallelize', at=[2], integers=[1, 512])
    session = session.lower('s94_archived_cat', 'loop.parallelize', at=[6], integers=[1728, 128])
    session = session.lower('s95_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s95_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[17640, 256])
    session = session.lower('s96_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s99_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s103_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 512])
    session = session.lower(['s104_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s104_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s109_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s111_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s112_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s113_archived_elementwise', 'loop.parallelize', at=[10], integers=[57, 256])
    session = session.lower('s117_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s117_archived_softmax_online_0', 'loop.unroll_hint', at=[16, 2, 1], integers=[4])
    session = session.lower('s117_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[184, 1, 256, 1])
    session = session.lower('s117_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s117_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[368, 1, 128, 1])
    session = session.lower('s118_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s119_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 512])
    session = session.lower(['s120_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s120_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s121_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s122_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s123_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s124_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s126_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s127_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s127_addmm'], 'contraction.strided_leaf', names=['s127_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s129_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s130_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s132_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s133_archived_misc', 'loop.parallelize', at=[8], integers=[5880, 256])
    session = session.lower('s134_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 512])
    session = session.lower('s135_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s136_archived_cat', 'loop.parallelize', at=[6], integers=[864, 512])
    session = session.lower('s137_archived_gemm_splitk_0', 'contraction.tf32_mma_gemm', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s137_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[17640, 256])
    session = session.lower('s138_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s141_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s145_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower(['s146_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s146_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s151_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 32, 32, 32, 4, 1])
    session = session.lower('s153_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s154_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s155_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 1024])
    session = session.lower('s160_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 64, 1])
    session = session.lower('s161_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 128])
    session = session.lower('s161_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s162_archived_elementwise', 'loop.parallelize', at=[11], integers=[216, 1024])
    session = session.lower(['s163_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s163_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s164_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s165_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s168_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s170_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 1024])
    session = session.lower('s171_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s171_addmm'], 'contraction.strided_leaf', names=['s171_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s173_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[124], policy='a100-tf32-mma/v1')
    session = session.lower('s174_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s176_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 1024])
    session = session.lower('s177_archived_cat', 'loop.parallelize', at=[9], integers=[5880, 256])
    session = session.lower('s178_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[48], policy='a100-tf32-mma/v1')
    session = session.lower('s179_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s181_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 256])
    session = session.lower('s182_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s183_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s184_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s184_addmm'], 'contraction.strided_leaf', names=['s184_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s185_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s188_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s192_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s193_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s193_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s198_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[338, 256])
    session = session.lower('s200_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s201_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s202_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s206_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s206_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[654, 1, 36, 7])
    session = session.lower('s206_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s206_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s206_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s206_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[184, 1, 128, 1])
    session = session.lower('s207_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[1728, 128])
    session = session.lower('s207_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s208_archived_elementwise', 'loop.parallelize', at=[11], integers=[1470, 512])
    session = session.lower(['s209_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s209_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s210_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s211_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s211_addmm'], 'contraction.strided_leaf', names=['s211_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s212_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 1024])
    session = session.lower('s213_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s215_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s216_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s216_addmm'], 'contraction.strided_leaf', names=['s216_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s218_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s218_addmm'], 'contraction.strided_leaf', names=['s218_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s219_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s221_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 1024])
    session = session.lower('s222_archived_misc', 'loop.parallelize', at=[8], integers=[2940, 256])
    session = session.lower('s223_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 256])
    session = session.lower('s224_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s225_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s226_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s226_addmm'], 'contraction.strided_leaf', names=['s226_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s227_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s230_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s234_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s235_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s235_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s240_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s242_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s243_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s244_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s249_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s249_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s250_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[4502, 256])
    session = session.lower('s251_archived_elementwise', 'loop.parallelize', at=[11], integers=[2940, 256])
    session = session.lower(['s252_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s252_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s253_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 512])
    session = session.lower('s254_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s254_addmm'], 'contraction.strided_leaf', names=['s254_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s257_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s259_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 512])
    session = session.lower('s260_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s260_addmm'], 'contraction.strided_leaf', names=['s260_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s262_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s262_addmm'], 'contraction.strided_leaf', names=['s262_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s263_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s265_archived_elementwise', 'loop.parallelize', at=[2], integers=[216, 1024])
    session = session.lower('s266_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s267_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s268_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s269_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s269_addmm'], 'contraction.strided_leaf', names=['s269_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s270_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 46], strings=['static_launch'])
    session = session.lower('s273_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s277_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s278_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s278_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s283_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s285_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s285_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s286_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s287_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s291_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s291_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[654, 1, 36, 7])
    session = session.lower('s291_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s291_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s291_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s291_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[184, 1, 128, 1])
    session = session.lower('s292_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[1728, 128])
    session = session.lower('s292_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s293_archived_elementwise', 'loop.parallelize', at=[11], integers=[1470, 512])
    session = session.lower(['s294_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s294_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s295_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s296_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s296_addmm'], 'contraction.strided_leaf', names=['s296_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s297_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 256])
    session = session.lower('s298_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s300_archived_elementwise', 'loop.parallelize', at=[2], integers=[216, 1024])
    session = session.lower('s301_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s301_addmm'], 'contraction.strided_leaf', names=['s301_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s303_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s303_addmm'], 'contraction.strided_leaf', names=['s303_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s304_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s306_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s307_archived_misc', 'loop.parallelize', at=[8], integers=[2940, 256])
    session = session.lower('s308_archived_elementwise', 'loop.parallelize', at=[12], integers=[1470, 512])
    session = session.lower('s309_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s310_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s311_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s311_addmm'], 'contraction.strided_leaf', names=['s311_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s312_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 46], strings=['static_launch'])
    session = session.lower('s315_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s319_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower(['s320_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s320_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s325_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[338, 256])
    session = session.lower('s327_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s327_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s328_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s329_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s334_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s335_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 256])
    session = session.lower('s336_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 1024])
    session = session.lower(['s337_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s337_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s338_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 1024])
    session = session.lower('s339_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s339_addmm'], 'contraction.strided_leaf', names=['s339_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s342_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s344_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 512])
    session = session.lower('s345_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s345_addmm'], 'contraction.strided_leaf', names=['s345_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s347_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s347_addmm'], 'contraction.strided_leaf', names=['s347_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s348_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s350_archived_elementwise', 'loop.parallelize', at=[2], integers=[2940, 256])
    session = session.lower('s351_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s352_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s353_archived_cat', 'loop.parallelize', at=[6], integers=[864, 1024])
    session = session.lower('s354_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s354_addmm'], 'contraction.strided_leaf', names=['s354_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s355_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s358_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s362_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s363_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s363_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s368_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s370_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s370_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s371_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s372_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s376_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s376_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[654, 1, 36, 7])
    session = session.lower('s376_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s376_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s376_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s376_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[184, 1, 128, 1])
    session = session.lower('s377_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[1126, 256])
    session = session.lower('s377_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s378_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.lower(['s379_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s379_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s380_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s381_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s381_addmm'], 'contraction.strided_leaf', names=['s381_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s382_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s383_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s385_archived_elementwise', 'loop.parallelize', at=[2], integers=[735, 1024])
    session = session.lower('s386_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s386_addmm'], 'contraction.strided_leaf', names=['s386_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s388_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s388_addmm'], 'contraction.strided_leaf', names=['s388_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s389_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s391_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s392_archived_misc', 'loop.parallelize', at=[8], integers=[2940, 256])
    session = session.lower('s393_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s394_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s395_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s396_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s396_addmm'], 'contraction.strided_leaf', names=['s396_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s397_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s400_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s404_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower(['s405_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s405_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s410_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[338, 256])
    session = session.lower('s412_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s412_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s413_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s414_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s419_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s420_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 256])
    session = session.lower('s421_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 512])
    session = session.lower(['s422_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s422_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s423_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 512])
    session = session.lower('s424_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s424_addmm'], 'contraction.strided_leaf', names=['s424_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s427_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s429_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 512])
    session = session.lower('s430_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s430_addmm'], 'contraction.strided_leaf', names=['s430_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s432_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s432_addmm'], 'contraction.strided_leaf', names=['s432_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s433_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s435_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s436_archived_cat', 'loop.parallelize', at=[9], integers=[1470, 512])
    session = session.lower('s437_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[24], policy='a100-tf32-mma/v1')
    session = session.lower('s438_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s440_archived_misc', 'loop.parallelize', at=[2], integers=[6, 128])
    session = session.lower('s441_archived_cat', 'loop.parallelize', at=[6], integers=[432, 128])
    session = session.lower('s442_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s442_addmm'], 'contraction.strided_leaf', names=['s442_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s443_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s446_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s450_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 512])
    session = session.lower(['s451_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s451_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s456_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 128, 8, 8, 128, 2, 1])
    session = session.lower(['s458_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s458_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s459_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s460_archived_elementwise', 'loop.parallelize', at=[10], integers=[226, 256])
    session = session.lower('s464_archived_softmax_stats', 'index.narrow_readonly', at=[5, 1, 0], integers=[32])
    session = session.lower('s464_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[368, 1, 32, 1])
    session = session.lower('s465_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[864, 256])
    session = session.lower('s466_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.lower(['s467_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s467_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s468_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 128])
    session = session.lower('s469_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s469_addmm'], 'contraction.strided_leaf', names=['s469_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s470_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s472_archived_elementwise', 'loop.parallelize', at=[2], integers=[216, 1024])
    session = session.lower('s473_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s473_addmm'], 'contraction.strided_leaf', names=['s473_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s475_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s475_addmm'], 'contraction.strided_leaf', names=['s475_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s476_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s478_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s479_archived_misc', 'loop.parallelize', at=[2], integers=[3, 256])
    session = session.lower('s480_archived_cat', 'loop.parallelize', at=[6], integers=[5, 512])
    session = session.lower('s481_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s481_addmm'], 'contraction.strided_leaf', names=['s481_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s482_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s485_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s489_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower(['s490_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s490_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s495_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[169, 512])
    session = session.lower(['s497_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s497_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s498_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s499_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 128])
    session = session.lower('s503_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[368, 1, 32, 1])
    session = session.lower('s504_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[1728, 256])
    session = session.lower('s505_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower(['s506_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s506_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s507_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 128])
    session = session.lower('s508_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s508_addmm'], 'contraction.strided_leaf', names=['s508_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s509_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s511_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s512_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s512_addmm'], 'contraction.strided_leaf', names=['s512_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s514_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s514_addmm'], 'contraction.strided_leaf', names=['s514_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'tile_rows': 64})
    session = session.lower('s515_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s517_archived_elementwise', 'loop.parallelize', at=[2], integers=[216, 1024])
    session = session.lower('s518_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s520_archived_reduce', 'loop.map_output_folds_tiled', at=[11], integers=[1, 256, 30], strings=['static_launch'])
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
