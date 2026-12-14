"""KCert pass schedule for l3_model_30 (h100@v0, model_30_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)

CANDIDATES: dict[str, str] = {
    'c909f9b452e76076849b24726bf9916f4133b99f747b0b20d2c35c31f86933f0': """\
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
    '65d6b0a089adafdef67aac1dfe5baaa86f30fc1a6af283d4b219136e36bce843': """\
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
    '413e454e47803f3a8d8bd08bb338c1cf98fa516a7201029825d3ad4d6f512d3f': """\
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
    '4e66f0fb2e406ad797176d550580410c7f30b785399b2a30b80e0fe100334bdd': """\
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
    '0918d699e4654e9f80b7ba06f41441f01e9ab2c59c9e01e7d92f5f0c757a8ec2': """\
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
    '7825aa82906ef56346c0497a7ed3dd47b1fb71dd6a847604be764480b56e6f41': """\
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
    'a4127eb1bb97b4b06aa149eb07444ffbb4ebd36cdcefe72aa64953d202d7537e': """\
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
    'bf1bed63ab9ef172d1085aa5f81efb8c6026e160af06b1e03d712e93d99c2575': """\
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
    '4999fb90e8e641d5bc618d4d617179f6bcd6aae4b276ac3f5b19878be1ac15dc': """\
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
    '860c5dccd47716614a08cc6ef69c3aa024055e5d0a48ab3f0bac2249ea792583': """\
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
    '069479c8af8bbffe3a241964a2b919a8a279b191de97431f54d7403b4304a872': """\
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
    '66bb1c3a501c41a12c6577122892106a820f9f1261b5b1de3f5e7b19fdc3c819': """\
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
    '7b0b985b061e4fbc5d14ca8eed316b8323b1e952d00086c9282ebc32f7c7b29e': """\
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
    '400395a3866b56ce608a1a0646e11d972d0900c900e5d0287678ddfa2c86164c': """\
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
    'ed58bb5a759d41bfab905e32af53e2c15b8171b180d2b54772e6b3961c28fe85': """\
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
    '26308cbc672d19bade40f924334071b1ea90680ab1572bdc13b020ce84a64ebe': """\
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
    '79c793535fd37282876f182b89f20b35ccb13b46b3cb305f8ddae92d38d402ac': """\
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
    '51db20d07eb73fe522316e9f67354f1aaac5171bc87e2b6cde6ca4fb4ea545d5': """\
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
    '9fa7e2bde6f49c90a1fbb44e077d6545a672757e1346031d071826f124bdaec6': """\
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
    'fc9b9dbe101a636fe1d069ad922ec4eae9ae982d7bd96a0a9d70a2b819c1d978': """\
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
    '2a60df402aacbf7668472e6ed336dae229906e833d9f92e882880c7e0a1811d3': """\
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
    'eb0aa7f9f514565d3400b4b98dd8efd826f451c4a6b52817746e84cacc628c0b': """\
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
    '2fa20cb1f79169b1eeae76a2c563be1cfa8f64555bb26b417295984c59dbf81f': """\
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
    '9db0c651301c08ff8998c3082ac50b281bec6589de6e63d2664c8faac605c721': """\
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
    '7e04f298aec02983a700a2a2f2becb48bf784f4b2a45c30c9d4e0d75ed97e13e': """\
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
    'fcd5b45e9e8074a09110b2fc505540ec209a5c46f8d6fa61445805aa534f37d3': """\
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
    '7c95448de9af26e2527efd548c4701d2eaa9f4ffe005bdafbc99affa22158fc1': """\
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
    '8b04bdfb09a77ee3fe0acd655b52d01dd788a729424bbb318891d199136b7d08': """\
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
    'f73c71f7f09605687000683516c135097d730f3722851de594f33783a0ae0d54': """\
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
    'd4f4f3ecbeda174ff969337b2ba9857892bbe81f22f7066a86c1c7344c9f7501': """\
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
    'be3bf65063fa9d14b436976cec0452bc6a684c4b9697a6b5d84ecfa031486cb6': """\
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
    '978f847e94aeddfa0a9039ec2cecfc4faaa67fb7cb0fb23a156cbe572a059dae': """\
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
    'f5f1808bbc00d422fefcb68bf00c00a161504e3c38d7a27e04ca0847afb9a0b6': """\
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
    '8594bcd8943543e0948398bbea507f2889800dd9b7e12a6b8c0ed72a3033ef3d': """\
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
    'e9c2bce77346de5ea021ff86fc29cece95c83263381c74761f6b63969bdcaef9': """\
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
    'f8970ff86f9e4d3495b19aa98d6a52cce5243c6aa5a73f0cf814a5e2239f9fe0': """\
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
    'f3e85843d02a01957d3989aedb12274196143d813167a05c3b610bba82ce0577': """\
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
    'e40e5cb2cb20ec29d3ebd42906a649ffa0843a4ee6f5ce153b845b5c82685d8c': """\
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
    '4fd4ef1f6fcd9ebd95cdf488093060cac829c87399d5a11f519a993319d806e2': """\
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
    '511ef844283ea130b555d1012efb45746797206379cc264c7608c1710c671c8f': """\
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
    '25d2387939c4615feb6fd4da952012f8fbcab3973d46e65a8c34b670914255bc': """\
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
    '7b167be35f1370d32a2ef2c2a97cd56eea90daca9d15a6d2196c9c6cafbbede5': """\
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
    'a5115d4afb1f154b6bfc62361272b2b0bd7f10f906a437ebd9ea94c7328bcd4c': """\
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
    '9569604e8ce442ea92c5e151d7bd347009fee09ebb14a7b435ebc5a7e9b30367': """\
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
    'd30929563e5283574bc3d16da2c937b91cf5cd3e7a32fc7115afa8d0be5b5fcd': """\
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
    '8ec50a0686e1b906ddd5fa77d2175927d850c819081f388bbc3dd34751739728': """\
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
    '584089772d481e68cf69010808d13b1329102fdd818e6be27561a411981d2ff9': """\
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
    'e1d12ab9dd42b9c8def973dd5b35396099c57ffe6c69b405ea35f95e57ed2465': """\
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
    '18a926651b2dd9f52b12a8b7192dc5efa385b463da503fd050fdba664b3ae013': """\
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
    'cb6879e4c2999d95540321afced5ab37b52a4c3c23cd2e696ff9a3feb0bff0e6': """\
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
    'fc983d98bdf1b5d05bc5539e9fa016bf60d60c037fd2adec06e55162dfea333a': """\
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
    '11dc569933407e109e6b6e84dc03079ffd1ca05666b757f2c0a01552a6095d43': """\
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
    '3ca68a8d5ee6ec1af4b4aeaf67c65025b3f9872bc2f1e9b09fe3c2cc794ec22a': """\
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
    'c48937c0d49d13d4cfa16aa4df316f73934bc5f9f298896eba665a555649fa33': """\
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
    'cf1a60693d7cdce2a1d908ce7c384e0f466ef7d1d58dbd82057edc361f6577d7': """\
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
    '01747ad5869c7efd0df4ec97df6271590afe54c6cf7cda2c655331ae873c34ed': """\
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
    '0a6e4d7a0d571c8bb0061227b01d0dc1d9955c3cb78cd8db52f5bdb235fe7d8c': """\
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
    'c8aa0c6119fb249e560e2441f626b5b5091729a427ad378f8ecd1a4643f2cd8c': """\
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
    '003b88ef09c0fd48e0150806764f9ae1ad0b118e101070b95641581d80f1fe73': """\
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
    '2c09ef0a66802364c3e1259e4a9d6170ad68339c0ba4576d75c2b15a5fca5aca': """\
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
    '2aebc93d88206da8933384b297b3aefbb3a9e3a982464bc7a5198cac2a16d367': """\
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
    '3296c7823d11e487b6cb5803d66a705ea1534acb8e9fb8fb39fc6c82242f1830': """\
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
    '119bbd0a62a3c72ee773a5b3a1ee2c5a70487622695e14d45fdcb0f87568d663': """\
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
    '55c4efd5687b08b4a9590b3f3b53618231de27dc6df22687a370fc5afc145a08': """\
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
    '051cdd1adc257b9b1edcdace6b368acad5365650c47e1521b9f1b2222ea1bdcd': """\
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
    'd5d3470debacfeb5e7a6953e0d1f7771b4060fe855888a6844b01b63a434365d': """\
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
    '44bc73e19e9418701d58942097466a31cd1e976764a000a3917310822ba63ac0': """\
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
    '87cb2e68dcb56d2abf86f67ff1e07bdca29c0434ebd686c70d6b3cc1b9a60a31': """\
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
    '736e15ec07dcca5453010bb2580d8b8487656de80202230b3c1757e62561a96d': """\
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
    'e6e4627311539e3ed4b74860daaa01205529de69afda100644406c324b17558f': """\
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
    'c84327e05f627cd678ce4cded538cb487c7c8d02139bc76bbf648ed7188c1da8': """\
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
    '660286ca8aff0372c4ebf88eabe4ef35c33deee16ce6556ea5dc6a67c674e86e': """\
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
    'f8bf19aa0d286182816c80b4dceeebaf71144f2bd1f082443a144227849b9631': """\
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
    '42d78850c1638508a3b96e4e20f2e7ad97fb4981738f1b9829eafead6d71664b': """\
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
    'e6e018bde782d23294331f91239b58ffd6aaaae72e678f09cb5bd691fff88a17': """\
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
    'c472802a2d4567717882f031ae20f872491124d1e65eae34842d7fb416096582': """\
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
    '3d0f6f20a855e69a963af78d77542623e968f4c101f56632b6003d73db1f267e': """\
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
    '8d14edf38a2d5055679d3629871637e73fb67500500a48cc683222ed27216348': """\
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
    '256186d25619f25c746a67a44319ab3ac1274d902541f558ad4d3078b0158659': """\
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
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s8_archived_elementwise', 's9_archived_elementwise'], via='same_index', name='s9_archived_elementwise_in8', mode='drop', candidate=CANDIDATES['c909f9b452e76076849b24726bf9916f4133b99f747b0b20d2c35c31f86933f0'])
    session = session.reorder('s9_archived_elementwise_in8', 's10_archived_reduce')
    session = session.reorder('s9_archived_elementwise_in8', 's11_archived_elementwise')
    session = session.reorder('s9_archived_elementwise_in8', 's12_archived_elementwise')
    session = session.fuse(['s9_archived_elementwise_in8', 's13_archived_elementwise'], via='same_index', name='s13_archived_elementwise_in9', mode='drop', candidate=CANDIDATES['65d6b0a089adafdef67aac1dfe5baaa86f30fc1a6af283d4b219136e36bce843'])
    session = session.fuse(['s11_archived_elementwise', 's12_archived_elementwise'], via='same_index', name='s12_archived_elementwise_in11', mode='drop', candidate=CANDIDATES['413e454e47803f3a8d8bd08bb338c1cf98fa516a7201029825d3ad4d6f512d3f'])
    session = session.lower('s13_archived_elementwise_in9', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s12_archived_elementwise_in11', 'loop.parallelize', at=[15], integers=[1728, 256])
    session = session.fuse(['s16_archived_elementwise', 's17_archived_elementwise'], via='same_index', name='s17_archived_elementwise_in16', mode='drop', candidate=CANDIDATES['4e66f0fb2e406ad797176d550580410c7f30b785399b2a30b80e0fe100334bdd'])
    session = session.fuse(['s17_archived_elementwise_in16', 's18_archived_elementwise'], via='same_index', name='s18_archived_elementwise_in17', mode='drop', candidate=CANDIDATES['0918d699e4654e9f80b7ba06f41441f01e9ab2c59c9e01e7d92f5f0c757a8ec2'])
    session = session.fuse(['s18_archived_elementwise_in17', 's19_archived_elementwise'], via='same_index', name='s19_archived_elementwise_in18', mode='drop', candidate=CANDIDATES['7825aa82906ef56346c0497a7ed3dd47b1fb71dd6a847604be764480b56e6f41'])
    session = session.lower('s19_archived_elementwise_in18', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.fuse(['s50_archived_elementwise', 's51_archived_elementwise'], via='same_index', name='s51_archived_elementwise_in50', mode='drop', candidate=CANDIDATES['a4127eb1bb97b4b06aa149eb07444ffbb4ebd36cdcefe72aa64953d202d7537e'])
    session = session.reorder('s51_archived_elementwise_in50', 's52_archived_reduce')
    session = session.reorder('s51_archived_elementwise_in50', 's53_archived_elementwise')
    session = session.reorder('s51_archived_elementwise_in50', 's54_archived_elementwise')
    session = session.fuse(['s51_archived_elementwise_in50', 's55_archived_elementwise'], via='same_index', name='s55_archived_elementwise_in51', mode='drop', candidate=CANDIDATES['bf1bed63ab9ef172d1085aa5f81efb8c6026e160af06b1e03d712e93d99c2575'])
    session = session.fuse(['s53_archived_elementwise', 's54_archived_elementwise'], via='same_index', name='s54_archived_elementwise_in53', mode='drop', candidate=CANDIDATES['4999fb90e8e641d5bc618d4d617179f6bcd6aae4b276ac3f5b19878be1ac15dc'])
    session = session.lower('s55_archived_elementwise_in51', 'loop.parallelize', at=[25], integers=[1728, 256])
    session = session.lower('s54_archived_elementwise_in53', 'loop.parallelize', at=[15], integers=[1728, 256])
    session = session.fuse(['s58_archived_elementwise', 's59_archived_elementwise'], via='same_index', name='s59_archived_elementwise_in58', mode='drop', candidate=CANDIDATES['860c5dccd47716614a08cc6ef69c3aa024055e5d0a48ab3f0bac2249ea792583'])
    session = session.fuse(['s59_archived_elementwise_in58', 's60_archived_elementwise'], via='same_index', name='s60_archived_elementwise_in59', mode='drop', candidate=CANDIDATES['069479c8af8bbffe3a241964a2b919a8a279b191de97431f54d7403b4304a872'])
    session = session.fuse(['s60_archived_elementwise_in59', 's61_archived_elementwise'], via='same_index', name='s61_archived_elementwise_in60', mode='drop', candidate=CANDIDATES['66bb1c3a501c41a12c6577122892106a820f9f1261b5b1de3f5e7b19fdc3c819'])
    session = session.lower('s61_archived_elementwise_in60', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.fuse(['s77_archived_elementwise', 's78_archived_misc'], via='same_index', name='s78_archived_misc_in77', mode='drop', candidate=CANDIDATES['7b0b985b061e4fbc5d14ca8eed316b8323b1e952d00086c9282ebc32f7c7b29e'])
    session = session.lower('s78_archived_misc_in77', 'loop.parallelize', at=[20], integers=[11760, 256])
    session = session.fuse(['s97_archived_elementwise', 's98_archived_elementwise'], via='same_index', name='s98_archived_elementwise_in97', mode='drop', candidate=CANDIDATES['400395a3866b56ce608a1a0646e11d972d0900c900e5d0287678ddfa2c86164c'])
    session = session.reorder('s98_archived_elementwise_in97', 's99_archived_reduce')
    session = session.reorder('s98_archived_elementwise_in97', 's100_archived_elementwise')
    session = session.reorder('s98_archived_elementwise_in97', 's101_archived_elementwise')
    session = session.fuse(['s98_archived_elementwise_in97', 's102_archived_elementwise'], via='same_index', name='s102_archived_elementwise_in98', mode='drop', candidate=CANDIDATES['ed58bb5a759d41bfab905e32af53e2c15b8171b180d2b54772e6b3961c28fe85'])
    session = session.fuse(['s100_archived_elementwise', 's101_archived_elementwise'], via='same_index', name='s101_archived_elementwise_in100', mode='drop', candidate=CANDIDATES['26308cbc672d19bade40f924334071b1ea90680ab1572bdc13b020ce84a64ebe'])
    session = session.lower('s102_archived_elementwise_in98', 'loop.parallelize', at=[25], integers=[864, 256])
    session = session.lower('s101_archived_elementwise_in100', 'loop.parallelize', at=[15], integers=[1728, 512])
    session = session.fuse(['s105_archived_elementwise', 's106_archived_elementwise'], via='same_index', name='s106_archived_elementwise_in105', mode='drop', candidate=CANDIDATES['79c793535fd37282876f182b89f20b35ccb13b46b3cb305f8ddae92d38d402ac'])
    session = session.fuse(['s106_archived_elementwise_in105', 's107_archived_elementwise'], via='same_index', name='s107_archived_elementwise_in106', mode='drop', candidate=CANDIDATES['51db20d07eb73fe522316e9f67354f1aaac5171bc87e2b6cde6ca4fb4ea545d5'])
    session = session.fuse(['s107_archived_elementwise_in106', 's108_archived_elementwise'], via='same_index', name='s108_archived_elementwise_in107', mode='drop', candidate=CANDIDATES['9fa7e2bde6f49c90a1fbb44e077d6545a672757e1346031d071826f124bdaec6'])
    session = session.lower('s108_archived_elementwise_in107', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.fuse(['s139_archived_elementwise', 's140_archived_elementwise'], via='same_index', name='s140_archived_elementwise_in139', mode='drop', candidate=CANDIDATES['fc9b9dbe101a636fe1d069ad922ec4eae9ae982d7bd96a0a9d70a2b819c1d978'])
    session = session.reorder('s140_archived_elementwise_in139', 's141_archived_reduce')
    session = session.reorder('s140_archived_elementwise_in139', 's142_archived_elementwise')
    session = session.reorder('s140_archived_elementwise_in139', 's143_archived_elementwise')
    session = session.fuse(['s140_archived_elementwise_in139', 's144_archived_elementwise'], via='same_index', name='s144_archived_elementwise_in140', mode='drop', candidate=CANDIDATES['2a60df402aacbf7668472e6ed336dae229906e833d9f92e882880c7e0a1811d3'])
    session = session.fuse(['s142_archived_elementwise', 's143_archived_elementwise'], via='same_index', name='s143_archived_elementwise_in142', mode='drop', candidate=CANDIDATES['eb0aa7f9f514565d3400b4b98dd8efd826f451c4a6b52817746e84cacc628c0b'])
    session = session.lower('s144_archived_elementwise_in140', 'loop.parallelize', at=[25], integers=[864, 256])
    session = session.lower('s143_archived_elementwise_in142', 'loop.parallelize', at=[15], integers=[1728, 512])
    session = session.fuse(['s147_archived_elementwise', 's148_archived_elementwise'], via='same_index', name='s148_archived_elementwise_in147', mode='drop', candidate=CANDIDATES['2fa20cb1f79169b1eeae76a2c563be1cfa8f64555bb26b417295984c59dbf81f'])
    session = session.fuse(['s148_archived_elementwise_in147', 's149_archived_elementwise'], via='same_index', name='s149_archived_elementwise_in148', mode='drop', candidate=CANDIDATES['9db0c651301c08ff8998c3082ac50b281bec6589de6e63d2664c8faac605c721'])
    session = session.fuse(['s149_archived_elementwise_in148', 's150_archived_elementwise'], via='same_index', name='s150_archived_elementwise_in149', mode='drop', candidate=CANDIDATES['7e04f298aec02983a700a2a2f2becb48bf784f4b2a45c30c9d4e0d75ed97e13e'])
    session = session.lower('s150_archived_elementwise_in149', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.fuse(['s157_archived_elementwise', 's158_archived_elementwise'], via='same_index', name='s158_archived_elementwise_in157', mode='drop', candidate=CANDIDATES['fcd5b45e9e8074a09110b2fc505540ec209a5c46f8d6fa61445805aa534f37d3'])
    session = session.fuse(['s158_archived_elementwise_in157', 's159_archived_elementwise'], via='same_index', name='s159_archived_elementwise_in158', mode='drop', candidate=CANDIDATES['7c95448de9af26e2527efd548c4701d2eaa9f4ffe005bdafbc99affa22158fc1'])
    session = session.lower('s159_archived_elementwise_in158', 'loop.parallelize', at=[16], integers=[1728, 128])
    session = session.fuse(['s166_archived_elementwise', 's167_archived_misc'], via='same_index', name='s167_archived_misc_in166', mode='drop', candidate=CANDIDATES['8b04bdfb09a77ee3fe0acd655b52d01dd788a729424bbb318891d199136b7d08'])
    session = session.lower('s167_archived_misc_in166', 'loop.parallelize', at=[20], integers=[5880, 256])
    session = session.fuse(['s186_archived_elementwise', 's187_archived_elementwise'], via='same_index', name='s187_archived_elementwise_in186', mode='drop', candidate=CANDIDATES['f73c71f7f09605687000683516c135097d730f3722851de594f33783a0ae0d54'])
    session = session.reorder('s187_archived_elementwise_in186', 's188_archived_reduce')
    session = session.reorder('s187_archived_elementwise_in186', 's189_archived_elementwise')
    session = session.reorder('s187_archived_elementwise_in186', 's190_archived_elementwise')
    session = session.fuse(['s187_archived_elementwise_in186', 's191_archived_elementwise'], via='same_index', name='s191_archived_elementwise_in187', mode='drop', candidate=CANDIDATES['d4f4f3ecbeda174ff969337b2ba9857892bbe81f22f7066a86c1c7344c9f7501'])
    session = session.fuse(['s189_archived_elementwise', 's190_archived_elementwise'], via='same_index', name='s190_archived_elementwise_in189', mode='drop', candidate=CANDIDATES['be3bf65063fa9d14b436976cec0452bc6a684c4b9697a6b5d84ecfa031486cb6'])
    session = session.lower('s191_archived_elementwise_in187', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s190_archived_elementwise_in189', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s194_archived_elementwise', 's195_archived_elementwise'], via='same_index', name='s195_archived_elementwise_in194', mode='drop', candidate=CANDIDATES['978f847e94aeddfa0a9039ec2cecfc4faaa67fb7cb0fb23a156cbe572a059dae'])
    session = session.fuse(['s195_archived_elementwise_in194', 's196_archived_elementwise'], via='same_index', name='s196_archived_elementwise_in195', mode='drop', candidate=CANDIDATES['f5f1808bbc00d422fefcb68bf00c00a161504e3c38d7a27e04ca0847afb9a0b6'])
    session = session.fuse(['s196_archived_elementwise_in195', 's197_archived_elementwise'], via='same_index', name='s197_archived_elementwise_in196', mode='drop', candidate=CANDIDATES['8594bcd8943543e0948398bbea507f2889800dd9b7e12a6b8c0ed72a3033ef3d'])
    session = session.lower('s197_archived_elementwise_in196', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s228_archived_elementwise', 's229_archived_elementwise'], via='same_index', name='s229_archived_elementwise_in228', mode='drop', candidate=CANDIDATES['e9c2bce77346de5ea021ff86fc29cece95c83263381c74761f6b63969bdcaef9'])
    session = session.reorder('s229_archived_elementwise_in228', 's230_archived_reduce')
    session = session.reorder('s229_archived_elementwise_in228', 's231_archived_elementwise')
    session = session.reorder('s229_archived_elementwise_in228', 's232_archived_elementwise')
    session = session.fuse(['s229_archived_elementwise_in228', 's233_archived_elementwise'], via='same_index', name='s233_archived_elementwise_in229', mode='drop', candidate=CANDIDATES['f8970ff86f9e4d3495b19aa98d6a52cce5243c6aa5a73f0cf814a5e2239f9fe0'])
    session = session.fuse(['s231_archived_elementwise', 's232_archived_elementwise'], via='same_index', name='s232_archived_elementwise_in231', mode='drop', candidate=CANDIDATES['f3e85843d02a01957d3989aedb12274196143d813167a05c3b610bba82ce0577'])
    session = session.lower('s233_archived_elementwise_in229', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s232_archived_elementwise_in231', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s236_archived_elementwise', 's237_archived_elementwise'], via='same_index', name='s237_archived_elementwise_in236', mode='drop', candidate=CANDIDATES['e40e5cb2cb20ec29d3ebd42906a649ffa0843a4ee6f5ce153b845b5c82685d8c'])
    session = session.fuse(['s237_archived_elementwise_in236', 's238_archived_elementwise'], via='same_index', name='s238_archived_elementwise_in237', mode='drop', candidate=CANDIDATES['4fd4ef1f6fcd9ebd95cdf488093060cac829c87399d5a11f519a993319d806e2'])
    session = session.fuse(['s238_archived_elementwise_in237', 's239_archived_elementwise'], via='same_index', name='s239_archived_elementwise_in238', mode='drop', candidate=CANDIDATES['511ef844283ea130b555d1012efb45746797206379cc264c7608c1710c671c8f'])
    session = session.lower('s239_archived_elementwise_in238', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s255_archived_elementwise', 's256_archived_misc'], via='same_index', name='s256_archived_misc_in255', mode='drop', candidate=CANDIDATES['25d2387939c4615feb6fd4da952012f8fbcab3973d46e65a8c34b670914255bc'])
    session = session.lower('s256_archived_misc_in255', 'loop.parallelize', at=[20], integers=[2940, 256])
    session = session.fuse(['s271_archived_elementwise', 's272_archived_elementwise'], via='same_index', name='s272_archived_elementwise_in271', mode='drop', candidate=CANDIDATES['7b167be35f1370d32a2ef2c2a97cd56eea90daca9d15a6d2196c9c6cafbbede5'])
    session = session.reorder('s272_archived_elementwise_in271', 's273_archived_reduce')
    session = session.reorder('s272_archived_elementwise_in271', 's274_archived_elementwise')
    session = session.reorder('s272_archived_elementwise_in271', 's275_archived_elementwise')
    session = session.fuse(['s272_archived_elementwise_in271', 's276_archived_elementwise'], via='same_index', name='s276_archived_elementwise_in272', mode='drop', candidate=CANDIDATES['a5115d4afb1f154b6bfc62361272b2b0bd7f10f906a437ebd9ea94c7328bcd4c'])
    session = session.fuse(['s274_archived_elementwise', 's275_archived_elementwise'], via='same_index', name='s275_archived_elementwise_in274', mode='drop', candidate=CANDIDATES['9569604e8ce442ea92c5e151d7bd347009fee09ebb14a7b435ebc5a7e9b30367'])
    session = session.lower('s276_archived_elementwise_in272', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s275_archived_elementwise_in274', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s279_archived_elementwise', 's280_archived_elementwise'], via='same_index', name='s280_archived_elementwise_in279', mode='drop', candidate=CANDIDATES['d30929563e5283574bc3d16da2c937b91cf5cd3e7a32fc7115afa8d0be5b5fcd'])
    session = session.fuse(['s280_archived_elementwise_in279', 's281_archived_elementwise'], via='same_index', name='s281_archived_elementwise_in280', mode='drop', candidate=CANDIDATES['8ec50a0686e1b906ddd5fa77d2175927d850c819081f388bbc3dd34751739728'])
    session = session.fuse(['s281_archived_elementwise_in280', 's282_archived_elementwise'], via='same_index', name='s282_archived_elementwise_in281', mode='drop', candidate=CANDIDATES['584089772d481e68cf69010808d13b1329102fdd818e6be27561a411981d2ff9'])
    session = session.lower('s282_archived_elementwise_in281', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s313_archived_elementwise', 's314_archived_elementwise'], via='same_index', name='s314_archived_elementwise_in313', mode='drop', candidate=CANDIDATES['e1d12ab9dd42b9c8def973dd5b35396099c57ffe6c69b405ea35f95e57ed2465'])
    session = session.reorder('s314_archived_elementwise_in313', 's315_archived_reduce')
    session = session.reorder('s314_archived_elementwise_in313', 's316_archived_elementwise')
    session = session.reorder('s314_archived_elementwise_in313', 's317_archived_elementwise')
    session = session.fuse(['s314_archived_elementwise_in313', 's318_archived_elementwise'], via='same_index', name='s318_archived_elementwise_in314', mode='drop', candidate=CANDIDATES['18a926651b2dd9f52b12a8b7192dc5efa385b463da503fd050fdba664b3ae013'])
    session = session.fuse(['s316_archived_elementwise', 's317_archived_elementwise'], via='same_index', name='s317_archived_elementwise_in316', mode='drop', candidate=CANDIDATES['cb6879e4c2999d95540321afced5ab37b52a4c3c23cd2e696ff9a3feb0bff0e6'])
    session = session.lower('s318_archived_elementwise_in314', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s317_archived_elementwise_in316', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s321_archived_elementwise', 's322_archived_elementwise'], via='same_index', name='s322_archived_elementwise_in321', mode='drop', candidate=CANDIDATES['fc983d98bdf1b5d05bc5539e9fa016bf60d60c037fd2adec06e55162dfea333a'])
    session = session.fuse(['s322_archived_elementwise_in321', 's323_archived_elementwise'], via='same_index', name='s323_archived_elementwise_in322', mode='drop', candidate=CANDIDATES['11dc569933407e109e6b6e84dc03079ffd1ca05666b757f2c0a01552a6095d43'])
    session = session.fuse(['s323_archived_elementwise_in322', 's324_archived_elementwise'], via='same_index', name='s324_archived_elementwise_in323', mode='drop', candidate=CANDIDATES['3ca68a8d5ee6ec1af4b4aeaf67c65025b3f9872bc2f1e9b09fe3c2cc794ec22a'])
    session = session.lower('s324_archived_elementwise_in323', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s340_archived_elementwise', 's341_archived_misc'], via='same_index', name='s341_archived_misc_in340', mode='drop', candidate=CANDIDATES['c48937c0d49d13d4cfa16aa4df316f73934bc5f9f298896eba665a555649fa33'])
    session = session.lower('s341_archived_misc_in340', 'loop.parallelize', at=[20], integers=[2940, 256])
    session = session.fuse(['s356_archived_elementwise', 's357_archived_elementwise'], via='same_index', name='s357_archived_elementwise_in356', mode='drop', candidate=CANDIDATES['cf1a60693d7cdce2a1d908ce7c384e0f466ef7d1d58dbd82057edc361f6577d7'])
    session = session.reorder('s357_archived_elementwise_in356', 's358_archived_reduce')
    session = session.reorder('s357_archived_elementwise_in356', 's359_archived_elementwise')
    session = session.reorder('s357_archived_elementwise_in356', 's360_archived_elementwise')
    session = session.fuse(['s357_archived_elementwise_in356', 's361_archived_elementwise'], via='same_index', name='s361_archived_elementwise_in357', mode='drop', candidate=CANDIDATES['01747ad5869c7efd0df4ec97df6271590afe54c6cf7cda2c655331ae873c34ed'])
    session = session.fuse(['s359_archived_elementwise', 's360_archived_elementwise'], via='same_index', name='s360_archived_elementwise_in359', mode='drop', candidate=CANDIDATES['0a6e4d7a0d571c8bb0061227b01d0dc1d9955c3cb78cd8db52f5bdb235fe7d8c'])
    session = session.lower('s361_archived_elementwise_in357', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s360_archived_elementwise_in359', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s364_archived_elementwise', 's365_archived_elementwise'], via='same_index', name='s365_archived_elementwise_in364', mode='drop', candidate=CANDIDATES['c8aa0c6119fb249e560e2441f626b5b5091729a427ad378f8ecd1a4643f2cd8c'])
    session = session.fuse(['s365_archived_elementwise_in364', 's366_archived_elementwise'], via='same_index', name='s366_archived_elementwise_in365', mode='drop', candidate=CANDIDATES['003b88ef09c0fd48e0150806764f9ae1ad0b118e101070b95641581d80f1fe73'])
    session = session.fuse(['s366_archived_elementwise_in365', 's367_archived_elementwise'], via='same_index', name='s367_archived_elementwise_in366', mode='drop', candidate=CANDIDATES['2c09ef0a66802364c3e1259e4a9d6170ad68339c0ba4576d75c2b15a5fca5aca'])
    session = session.lower('s367_archived_elementwise_in366', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s398_archived_elementwise', 's399_archived_elementwise'], via='same_index', name='s399_archived_elementwise_in398', mode='drop', candidate=CANDIDATES['2aebc93d88206da8933384b297b3aefbb3a9e3a982464bc7a5198cac2a16d367'])
    session = session.reorder('s399_archived_elementwise_in398', 's400_archived_reduce')
    session = session.reorder('s399_archived_elementwise_in398', 's401_archived_elementwise')
    session = session.reorder('s399_archived_elementwise_in398', 's402_archived_elementwise')
    session = session.fuse(['s399_archived_elementwise_in398', 's403_archived_elementwise'], via='same_index', name='s403_archived_elementwise_in399', mode='drop', candidate=CANDIDATES['3296c7823d11e487b6cb5803d66a705ea1534acb8e9fb8fb39fc6c82242f1830'])
    session = session.fuse(['s401_archived_elementwise', 's402_archived_elementwise'], via='same_index', name='s402_archived_elementwise_in401', mode='drop', candidate=CANDIDATES['119bbd0a62a3c72ee773a5b3a1ee2c5a70487622695e14d45fdcb0f87568d663'])
    session = session.lower('s403_archived_elementwise_in399', 'loop.parallelize', at=[25], integers=[1728, 128])
    session = session.lower('s402_archived_elementwise_in401', 'loop.parallelize', at=[15], integers=[2940, 256])
    session = session.fuse(['s406_archived_elementwise', 's407_archived_elementwise'], via='same_index', name='s407_archived_elementwise_in406', mode='drop', candidate=CANDIDATES['55c4efd5687b08b4a9590b3f3b53618231de27dc6df22687a370fc5afc145a08'])
    session = session.fuse(['s407_archived_elementwise_in406', 's408_archived_elementwise'], via='same_index', name='s408_archived_elementwise_in407', mode='drop', candidate=CANDIDATES['051cdd1adc257b9b1edcdace6b368acad5365650c47e1521b9f1b2222ea1bdcd'])
    session = session.fuse(['s408_archived_elementwise_in407', 's409_archived_elementwise'], via='same_index', name='s409_archived_elementwise_in408', mode='drop', candidate=CANDIDATES['d5d3470debacfeb5e7a6953e0d1f7771b4060fe855888a6844b01b63a434365d'])
    session = session.lower('s409_archived_elementwise_in408', 'loop.parallelize', at=[11], integers=[4502, 256])
    session = session.fuse(['s425_archived_elementwise', 's426_archived_misc'], via='same_index', name='s426_archived_misc_in425', mode='drop', candidate=CANDIDATES['44bc73e19e9418701d58942097466a31cd1e976764a000a3917310822ba63ac0'])
    session = session.lower('s426_archived_misc_in425', 'loop.parallelize', at=[20], integers=[2940, 256])
    session = session.fuse(['s444_archived_elementwise', 's445_archived_elementwise'], via='same_index', name='s445_archived_elementwise_in444', mode='drop', candidate=CANDIDATES['87cb2e68dcb56d2abf86f67ff1e07bdca29c0434ebd686c70d6b3cc1b9a60a31'])
    session = session.reorder('s445_archived_elementwise_in444', 's446_archived_reduce')
    session = session.reorder('s445_archived_elementwise_in444', 's447_archived_elementwise')
    session = session.reorder('s445_archived_elementwise_in444', 's448_archived_elementwise')
    session = session.fuse(['s445_archived_elementwise_in444', 's449_archived_elementwise'], via='same_index', name='s449_archived_elementwise_in445', mode='drop', candidate=CANDIDATES['736e15ec07dcca5453010bb2580d8b8487656de80202230b3c1757e62561a96d'])
    session = session.fuse(['s447_archived_elementwise', 's448_archived_elementwise'], via='same_index', name='s448_archived_elementwise_in447', mode='drop', candidate=CANDIDATES['e6e4627311539e3ed4b74860daaa01205529de69afda100644406c324b17558f'])
    session = session.lower('s449_archived_elementwise_in445', 'loop.parallelize', at=[25], integers=[432, 256])
    session = session.lower('s448_archived_elementwise_in447', 'loop.parallelize', at=[15], integers=[1728, 128])
    session = session.fuse(['s452_archived_elementwise', 's453_archived_elementwise'], via='same_index', name='s453_archived_elementwise_in452', mode='drop', candidate=CANDIDATES['c84327e05f627cd678ce4cded538cb487c7c8d02139bc76bbf648ed7188c1da8'])
    session = session.fuse(['s453_archived_elementwise_in452', 's454_archived_elementwise'], via='same_index', name='s454_archived_elementwise_in453', mode='drop', candidate=CANDIDATES['660286ca8aff0372c4ebf88eabe4ef35c33deee16ce6556ea5dc6a67c674e86e'])
    session = session.fuse(['s454_archived_elementwise_in453', 's455_archived_elementwise'], via='same_index', name='s455_archived_elementwise_in454', mode='drop', candidate=CANDIDATES['f8bf19aa0d286182816c80b4dceeebaf71144f2bd1f082443a144227849b9631'])
    session = session.lower('s455_archived_elementwise_in454', 'loop.parallelize', at=[11], integers=[2251, 256])
    session = session.fuse(['s483_archived_elementwise', 's484_archived_elementwise'], via='same_index', name='s484_archived_elementwise_in483', mode='drop', candidate=CANDIDATES['42d78850c1638508a3b96e4e20f2e7ad97fb4981738f1b9829eafead6d71664b'])
    session = session.reorder('s484_archived_elementwise_in483', 's485_archived_reduce')
    session = session.reorder('s484_archived_elementwise_in483', 's486_archived_elementwise')
    session = session.reorder('s484_archived_elementwise_in483', 's487_archived_elementwise')
    session = session.fuse(['s484_archived_elementwise_in483', 's488_archived_elementwise'], via='same_index', name='s488_archived_elementwise_in484', mode='drop', candidate=CANDIDATES['e6e018bde782d23294331f91239b58ffd6aaaae72e678f09cb5bd691fff88a17'])
    session = session.fuse(['s486_archived_elementwise', 's487_archived_elementwise'], via='same_index', name='s487_archived_elementwise_in486', mode='drop', candidate=CANDIDATES['c472802a2d4567717882f031ae20f872491124d1e65eae34842d7fb416096582'])
    session = session.lower('s488_archived_elementwise_in484', 'loop.parallelize', at=[25], integers=[432, 256])
    session = session.lower('s487_archived_elementwise_in486', 'loop.parallelize', at=[15], integers=[1728, 128])
    session = session.fuse(['s491_archived_elementwise', 's492_archived_elementwise'], via='same_index', name='s492_archived_elementwise_in491', mode='drop', candidate=CANDIDATES['3d0f6f20a855e69a963af78d77542623e968f4c101f56632b6003d73db1f267e'])
    session = session.fuse(['s492_archived_elementwise_in491', 's493_archived_elementwise'], via='same_index', name='s493_archived_elementwise_in492', mode='drop', candidate=CANDIDATES['8d14edf38a2d5055679d3629871637e73fb67500500a48cc683222ed27216348'])
    session = session.fuse(['s493_archived_elementwise_in492', 's494_archived_elementwise'], via='same_index', name='s494_archived_elementwise_in493', mode='drop', candidate=CANDIDATES['256186d25619f25c746a67a44319ab3ac1274d902541f558ad4d3078b0158659'])
    session = session.lower('s494_archived_elementwise_in493', 'loop.parallelize', at=[11], integers=[2251, 256])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[2940, 512])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[5880, 512])
    session = session.lower('s1_archived_layernorm_stats_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_1', 'loop.map_output_folds', at=[7], integers=[980, 32])
    session = session.lower('s2_archived_layernorm_apply_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.parallelize', at=[3], integers=[2940, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s4_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s5_archived_cat', 'loop.parallelize', at=[6], integers=[3, 128])
    session = session.lower('s6_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s7_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s10_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s14_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s15_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 49])
    session = session.lower('s20_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s22_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[17, 1, 10, 3])
    session = session.lower('s23_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s24_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 512])
    session = session.lower('s26_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s27_archived_elementwise', 'loop.parallelize', at=[6], integers=[1728, 256])
    session = session.lower('s28_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s28_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 36, 7])
    session = session.lower('s28_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s28_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s29_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 256])
    session = session.lower('s29_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s30_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
    session = session.lower('s31_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s31_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 32])
    session = session.lower('s32_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 512])
    session = session.lower('s33_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 256])
    session = session.lower('s35_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s37_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s38_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s39_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 1024])
    session = session.lower('s40_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s41_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s43_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s44_archived_misc', 'loop.parallelize', at=[8], integers=[11760, 256])
    session = session.lower('s45_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 256])
    session = session.lower('s46_archived_misc', 'loop.parallelize', at=[2], integers=[1, 128])
    session = session.lower('s47_archived_cat', 'loop.parallelize', at=[6], integers=[2, 256])
    session = session.lower('s48_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s49_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s52_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 64], strings=['static_launch'])
    session = session.lower('s56_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s57_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 49])
    session = session.lower('s62_archived_gemm_folds', 'loop.map_output_folds', at=[7], integers=[338, 256])
    session = session.lower('s64_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[17, 1, 10, 3])
    session = session.lower('s65_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 512])
    session = session.lower('s68_archived_elementwise', 'loop.parallelize', at=[3], integers=[216, 1024])
    session = session.lower('s69_archived_elementwise', 'loop.parallelize', at=[6], integers=[1728, 256])
    session = session.lower('s70_archived_elementwise', 'loop.parallelize', at=[7], integers=[1728, 256])
    session = session.lower('s71_archived_softmax_online_0', 'index.narrow_readonly', at=[16, 2, 1], integers=[32])
    session = session.lower('s71_archived_softmax_online_0', 'loop.map_output_folds_lanes', at=[16], integers=[2614, 1, 36, 7])
    session = session.lower('s71_archived_softmax_online_1', 'index.narrow_readonly', at=[6, 1, 0], integers=[32])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 0], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.unroll_hint', at=[6, 1, 5], integers=[7])
    session = session.lower('s71_archived_softmax_online_1', 'loop.map_output_folds_lanes', at=[6], integers=[735, 1, 128, 1])
    session = session.lower('s72_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 256])
    session = session.lower('s72_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s73_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s74_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s74_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[65535, 1, 1, 32])
    session = session.lower('s75_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s76_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s81_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s82_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s83_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 1024])
    session = session.lower('s84_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s87_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 512])
    session = session.lower('s88_archived_cat', 'loop.parallelize', at=[9], integers=[11760, 256])
    session = session.lower('s89_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s90_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s92_archived_elementwise', 'loop.parallelize', at=[12], integers=[5880, 256])
    session = session.lower('s93_archived_misc', 'loop.parallelize', at=[2], integers=[1, 256])
    session = session.lower('s94_archived_cat', 'loop.parallelize', at=[6], integers=[1728, 256])
    session = session.lower('s95_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s96_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s99_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s103_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s104_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s104_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[32767, 2, 1, 32])
    session = session.lower('s109_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s111_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s112_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s113_archived_elementwise', 'loop.parallelize', at=[10], integers=[57, 256])
    session = session.lower('s115_archived_elementwise', 'loop.parallelize', at=[3], integers=[57, 256])
    session = session.lower('s116_archived_elementwise', 'loop.parallelize', at=[6], integers=[1728, 128])
    session = session.lower('s117_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 64, 1])
    session = session.lower('s118_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[2251, 256])
    session = session.lower('s118_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s119_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s120_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s120_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[47040, 1, 1, 32])
    session = session.lower('s121_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s122_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s123_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s124_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s126_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s127_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s128_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 128])
    session = session.lower('s129_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s130_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s132_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s133_archived_misc', 'loop.parallelize', at=[8], integers=[5880, 256])
    session = session.lower('s134_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 256])
    session = session.lower('s135_archived_misc', 'loop.parallelize', at=[2], integers=[1, 512])
    session = session.lower('s136_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s137_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s138_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s141_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 64], strings=['static_launch'])
    session = session.lower('s145_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s146_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s146_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[32767, 2, 1, 32])
    session = session.lower('s151_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 128, 16, 32, 64, 4, 1])
    session = session.lower('s153_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[34, 1, 5, 6])
    session = session.lower('s154_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s155_archived_elementwise', 'loop.parallelize', at=[10], integers=[57, 256])
    session = session.lower('s160_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[368, 1, 128, 1])
    session = session.lower('s161_archived_softmax_apply', 'loop.parallelize', at=[4], integers=[4502, 128])
    session = session.lower('s161_archived_softmax_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s162_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s163_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s163_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[47040, 1, 1, 32])
    session = session.lower('s164_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s165_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s168_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s170_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s171_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s172_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s173_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s174_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s176_archived_elementwise', 'loop.parallelize', at=[2], integers=[5880, 256])
    session = session.lower('s177_archived_cat', 'loop.parallelize', at=[9], integers=[2940, 512])
    session = session.lower('s178_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 48, 16, 32, 48, 8, 1])
    session = session.lower('s179_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s181_archived_elementwise', 'loop.parallelize', at=[12], integers=[216, 1024])
    session = session.lower('s182_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s183_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s184_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s185_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s188_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s192_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s193_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s193_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[4704, 1, 5, 49])
    session = session.lower('s198_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s200_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s200_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s201_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s202_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s204_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s205_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s206_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s207_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s207_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s208_archived_elementwise', 'loop.parallelize', at=[11], integers=[1470, 512])
    session = session.lower('s209_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s209_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s210_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 1024])
    session = session.lower('s211_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s212_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 1024])
    session = session.lower('s213_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s215_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s216_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s217_archived_elementwise', 'loop.parallelize', at=[5], integers=[432, 1024])
    session = session.lower('s218_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s219_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s221_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 512])
    session = session.lower('s222_archived_misc', 'loop.parallelize', at=[8], integers=[1470, 512])
    session = session.lower('s223_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s224_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s225_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s226_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s227_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 512, 46], strings=['static_launch'])
    session = session.lower('s230_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s234_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s235_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 2, 49])
    session = session.lower('s240_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s242_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s242_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s243_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s244_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s246_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s247_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s248_archived_elementwise', 'loop.parallelize', at=[7], integers=[432, 1024])
    session = session.lower('s249_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s250_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s250_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s251_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 1024])
    session = session.lower('s252_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s252_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s253_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 512])
    session = session.lower('s254_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s257_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s259_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s260_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s261_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 512])
    session = session.lower('s262_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s263_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s265_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s266_archived_elementwise', 'loop.parallelize', at=[12], integers=[864, 1024])
    session = session.lower('s267_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s268_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s269_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s270_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s273_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s277_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s278_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 2, 49])
    session = session.lower('s283_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s285_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s285_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s286_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s287_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s289_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s290_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s291_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s292_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s292_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s293_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 1024])
    session = session.lower('s294_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s294_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s295_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 1024])
    session = session.lower('s296_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s297_archived_elementwise', 'loop.parallelize', at=[12], integers=[5880, 128])
    session = session.lower('s298_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s300_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s301_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s302_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s303_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s304_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s306_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 512])
    session = session.lower('s307_archived_misc', 'loop.parallelize', at=[8], integers=[1470, 512])
    session = session.lower('s308_archived_elementwise', 'loop.parallelize', at=[12], integers=[2940, 256])
    session = session.lower('s309_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s310_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s311_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s312_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s315_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s319_archived_elementwise', 'loop.parallelize', at=[10], integers=[2940, 256])
    session = session.lower('s320_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[4])
    session = session.lower('s320_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[4704, 1, 5, 49])
    session = session.lower('s325_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s327_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s327_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s328_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s329_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s331_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s332_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s333_archived_elementwise', 'loop.parallelize', at=[7], integers=[432, 1024])
    session = session.lower('s334_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s335_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s335_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s336_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 512])
    session = session.lower('s337_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s337_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s338_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 1024])
    session = session.lower('s339_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s342_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s344_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s345_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s346_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s347_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s348_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s350_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s351_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s352_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s353_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s354_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s355_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s358_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s362_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 256])
    session = session.lower('s363_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 2, 2, 32])
    session = session.lower('s368_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 128, 16, 32, 64, 4, 1])
    session = session.lower('s370_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s370_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s371_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s372_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s374_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s375_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s376_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s377_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s377_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s378_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 512])
    session = session.lower('s379_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s379_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s380_archived_elementwise', 'loop.parallelize', at=[10], integers=[864, 1024])
    session = session.lower('s381_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s382_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 512])
    session = session.lower('s383_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s385_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 256])
    session = session.lower('s386_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s387_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s388_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s389_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s391_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s392_archived_misc', 'loop.parallelize', at=[8], integers=[1470, 512])
    session = session.lower('s393_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 1024])
    session = session.lower('s394_archived_misc', 'loop.parallelize', at=[2], integers=[3, 128])
    session = session.lower('s395_archived_cat', 'loop.parallelize', at=[6], integers=[864, 256])
    session = session.lower('s396_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s397_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s400_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 128, 64], strings=['static_launch'])
    session = session.lower('s404_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s405_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 2, 49])
    session = session.lower('s410_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s412_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[16])
    session = session.lower('s412_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[85, 1, 2, 12])
    session = session.lower('s413_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s414_archived_elementwise', 'loop.parallelize', at=[10], integers=[113, 256])
    session = session.lower('s416_archived_elementwise', 'loop.parallelize', at=[3], integers=[113, 256])
    session = session.lower('s417_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 1024])
    session = session.lower('s418_archived_elementwise', 'loop.parallelize', at=[7], integers=[432, 1024])
    session = session.lower('s419_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[735, 1, 32, 1])
    session = session.lower('s420_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[2251, 128])
    session = session.lower('s420_archived_softmax_apply', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s421_archived_elementwise', 'loop.parallelize', at=[11], integers=[216, 1024])
    session = session.lower('s422_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s422_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[23520, 1, 1, 32])
    session = session.lower('s423_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 512])
    session = session.lower('s424_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s427_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s429_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 512])
    session = session.lower('s430_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s431_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 256])
    session = session.lower('s432_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s433_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s435_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 512])
    session = session.lower('s436_archived_cat', 'loop.parallelize', at=[9], integers=[5880, 128])
    session = session.lower('s437_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s438_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s440_archived_misc', 'loop.parallelize', at=[2], integers=[2, 512])
    session = session.lower('s441_archived_cat', 'loop.parallelize', at=[6], integers=[432, 512])
    session = session.lower('s442_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s443_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s446_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s450_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s451_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 1, 2, 49])
    session = session.lower('s456_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s458_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[169, 1, 1, 24])
    session = session.lower('s459_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s460_archived_elementwise', 'loop.parallelize', at=[10], integers=[226, 256])
    session = session.lower('s462_archived_elementwise', 'loop.parallelize', at=[3], integers=[226, 256])
    session = session.lower('s463_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 512])
    session = session.lower('s464_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[92, 1, 128, 1])
    session = session.lower('s465_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[1728, 256])
    session = session.lower('s466_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 256])
    session = session.lower('s467_archived_bmm_lanes', 'loop.unroll_hint', at=[7, 4, 0], integers=[16])
    session = session.lower('s467_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 1, 32])
    session = session.lower('s468_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s469_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s470_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s472_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 1024])
    session = session.lower('s473_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s474_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 256])
    session = session.lower('s475_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 32, 32, 32, 4, 1])
    session = session.lower('s476_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s478_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 1024])
    session = session.lower('s479_archived_misc', 'loop.parallelize', at=[2], integers=[3, 256])
    session = session.lower('s480_archived_cat', 'loop.parallelize', at=[6], integers=[5, 512])
    session = session.lower('s481_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s482_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s485_archived_reduce', 'loop.map_output_folds_tiled', at=[12], integers=[1, 256, 46], strings=['static_launch'])
    session = session.lower('s489_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s490_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[5880, 1, 2, 49])
    session = session.lower('s495_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s497_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[169, 1, 1, 24])
    session = session.lower('s498_archived_misc', 'loop.map_output_folds', at=[7], integers=[2401, 32])
    session = session.lower('s499_archived_elementwise', 'loop.parallelize', at=[10], integers=[226, 256])
    session = session.lower('s501_archived_elementwise', 'loop.parallelize', at=[3], integers=[226, 256])
    session = session.lower('s502_archived_elementwise', 'loop.parallelize', at=[6], integers=[432, 512])
    session = session.lower('s503_archived_softmax_stats', 'loop.map_output_folds_lanes', at=[5], integers=[92, 1, 128, 1])
    session = session.lower('s504_archived_softmax_apply', 'loop.parallelize', at=[3], integers=[1728, 256])
    session = session.lower('s505_archived_elementwise', 'loop.parallelize', at=[11], integers=[432, 256])
    session = session.lower('s506_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[7], integers=[11760, 1, 1, 32])
    session = session.lower('s507_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s508_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s509_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s511_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s512_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s513_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 128])
    session = session.lower('s514_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 32, 32, 32, 4, 1])
    session = session.lower('s515_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s517_archived_elementwise', 'loop.parallelize', at=[2], integers=[432, 1024])
    session = session.lower('s518_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s520_archived_reduce', 'loop.map_output_folds_tiled', at=[11], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s521_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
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
