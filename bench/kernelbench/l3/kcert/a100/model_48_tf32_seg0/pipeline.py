"""KCert pass schedule for l3_model_48 (a100@v0, model_48_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    '0151a5a462f1f2ce58d36d920c76f555b2e75eedb42848bc059dc53c16a2a137': """\
module {
  func.func @s6_archived_elementwise_in2(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: memref<134217728xf32>, %v3: index, %v4: memref<134217728xf32>, %v5: memref<4096xi8>, %v6: memref<134217728xf32>, %v7: index) {
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 2 : index
    %v12 = arith.constant 8 : index
    %v13 = arith.constant 64 : index
    %v14 = arith.constant 128 : index
    %v15 = arith.constant 1024 : index
    %v16 = arith.constant 2048 : index
    %v17 = arith.constant 4096 : index
    %v18 = arith.constant 8192 : index
    %v19 = arith.constant 65536 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 64 : index
    %v24 = arith.constant 0xFF800000 : f32
    %v25 = arith.constant 0 : i8
    scf.for %v26 = %v20 to %v7 step %v21 {
      %v27 = arith.divui %v26, %v13 : index
      %v28 = arith.remui %v27, %v13 : index
      %v29 = arith.muli %v28, %v10 : index
      %v30 = arith.divui %v26, %v17 : index
      %v31 = arith.remui %v30, %v11 : index
      %v32 = arith.muli %v31, %v13 : index
      %v33 = arith.divui %v26, %v18 : index
      %v34 = arith.remui %v33, %v12 : index
      %v35 = arith.muli %v34, %v14 : index
      %v36 = arith.divui %v26, %v19 : index
      %v37 = arith.remui %v36, %v16 : index
      %v38 = arith.muli %v37, %v15 : index
      %v39 = arith.addi %v29, %v32 : index
      %v40 = arith.addi %v39, %v35 : index
      %v41 = arith.addi %v40, %v38 : index
      %v42 = memref.load %v0[%v41] : memref<2097152xf32>
      %v43 = arith.addi %v26, %v8 : index
      %v44 = arith.remui %v43, %v13 : index
      %v45 = arith.muli %v44, %v10 : index
      %v46 = arith.divui %v26, %v17 : index
      %v47 = arith.remui %v46, %v11 : index
      %v48 = arith.muli %v47, %v13 : index
      %v49 = arith.divui %v26, %v18 : index
      %v50 = arith.remui %v49, %v12 : index
      %v51 = arith.muli %v50, %v14 : index
      %v52 = arith.divui %v26, %v19 : index
      %v53 = arith.remui %v52, %v16 : index
      %v54 = arith.muli %v53, %v15 : index
      %v55 = arith.addi %v45, %v48 : index
      %v56 = arith.addi %v55, %v51 : index
      %v57 = arith.addi %v56, %v54 : index
      %v58 = memref.load %v1[%v57] : memref<2097152xf32>
      %v59 = arith.subf %v42, %v58 : f32
      %v60 = arith.addi %v26, %v20 : index
      %v61 = arith.remui %v60, %v23 : index
      %v62 = arith.muli %v61, %v22 : index
      %v63 = arith.divui %v26, %v23 : index
      %v64 = arith.remui %v63, %v23 : index
      %v65 = arith.muli %v64, %v23 : index
      %v66 = arith.addi %v62, %v65 : index
      %v67 = memref.load %v5[%v66] : memref<4096xi8>
      %v68 = arith.cmpi ne, %v67, %v25 : i8
      %v69 = arith.select %v68, %v24, %v59 : f32
      memref.store %v69, %v6[%v26] : memref<134217728xf32>
    }
    return
  }
}
""",
    '8f1bbd53148fd7b6fd897708b9af9d591c448ef44553c3ad4cbb430ec386fd38': """\
module {
  func.func @s7_archived_elementwise_in6(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: memref<134217728xf32>, %v3: index, %v4: memref<134217728xf32>, %v5: memref<4096xi8>, %v6: memref<134217728xf32>, %v7: index, %v8: memref<134217728xf32>, %v9: memref<134217728xf32>, %v10: index) {
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 8 : index
    %v16 = arith.constant 64 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 1024 : index
    %v19 = arith.constant 2048 : index
    %v20 = arith.constant 4096 : index
    %v21 = arith.constant 8192 : index
    %v22 = arith.constant 65536 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 64 : index
    %v27 = arith.constant 0xFF800000 : f32
    %v28 = arith.constant 0 : i8
    %v29 = arith.constant 0 : index
    %v30 = arith.constant 1 : index
    scf.for %v31 = %v29 to %v10 step %v30 {
      %v32 = arith.divui %v31, %v16 : index
      %v33 = arith.remui %v32, %v16 : index
      %v34 = arith.muli %v33, %v13 : index
      %v35 = arith.divui %v31, %v20 : index
      %v36 = arith.remui %v35, %v14 : index
      %v37 = arith.muli %v36, %v16 : index
      %v38 = arith.divui %v31, %v21 : index
      %v39 = arith.remui %v38, %v15 : index
      %v40 = arith.muli %v39, %v17 : index
      %v41 = arith.divui %v31, %v22 : index
      %v42 = arith.remui %v41, %v19 : index
      %v43 = arith.muli %v42, %v18 : index
      %v44 = arith.addi %v34, %v37 : index
      %v45 = arith.addi %v44, %v40 : index
      %v46 = arith.addi %v45, %v43 : index
      %v47 = memref.load %v0[%v46] : memref<2097152xf32>
      %v48 = arith.addi %v31, %v11 : index
      %v49 = arith.remui %v48, %v16 : index
      %v50 = arith.muli %v49, %v13 : index
      %v51 = arith.divui %v31, %v20 : index
      %v52 = arith.remui %v51, %v14 : index
      %v53 = arith.muli %v52, %v16 : index
      %v54 = arith.divui %v31, %v21 : index
      %v55 = arith.remui %v54, %v15 : index
      %v56 = arith.muli %v55, %v17 : index
      %v57 = arith.divui %v31, %v22 : index
      %v58 = arith.remui %v57, %v19 : index
      %v59 = arith.muli %v58, %v18 : index
      %v60 = arith.addi %v50, %v53 : index
      %v61 = arith.addi %v60, %v56 : index
      %v62 = arith.addi %v61, %v59 : index
      %v63 = memref.load %v1[%v62] : memref<2097152xf32>
      %v64 = arith.subf %v47, %v63 : f32
      %v65 = arith.addi %v31, %v23 : index
      %v66 = arith.remui %v65, %v26 : index
      %v67 = arith.muli %v66, %v25 : index
      %v68 = arith.divui %v31, %v26 : index
      %v69 = arith.remui %v68, %v26 : index
      %v70 = arith.muli %v69, %v26 : index
      %v71 = arith.addi %v67, %v70 : index
      %v72 = memref.load %v5[%v71] : memref<4096xi8>
      %v73 = arith.cmpi ne, %v72, %v28 : i8
      %v74 = arith.select %v73, %v27, %v64 : f32
      %v75 = math.exp %v74 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %v75, %v9[%v31] : memref<134217728xf32>
    }
    return
  }
}
""",
    '6546c23087a0eb98617ab9fb1fed35a6b8d2c70d576fa3d0be4d6e99d00c3eb2': """\
module {
  func.func @s13_archived_elementwise_in11(%v0: memref<134217728xf32>, %v1: memref<134217728xf32>, %v2: memref<134217728xf32>, %v3: index, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 2 : index
    %v11 = arith.constant 8 : index
    %v12 = arith.constant 64 : index
    %v13 = arith.constant 2048 : index
    %v14 = arith.constant 4096 : index
    %v15 = arith.constant 8192 : index
    %v16 = arith.constant 32768 : index
    %v17 = arith.constant 65536 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 2 : index
    %v22 = arith.constant 8 : index
    %v23 = arith.constant 64 : index
    %v24 = arith.constant 2048 : index
    %v25 = arith.constant 4096 : index
    %v26 = arith.constant 8192 : index
    %v27 = arith.constant 32768 : index
    %v28 = arith.constant 65536 : index
    scf.for %v29 = %v18 to %v6 step %v19 {
      %v30 = arith.addi %v29, %v18 : index
      %v31 = arith.remui %v30, %v23 : index
      %v32 = arith.muli %v31, %v23 : index
      %v33 = arith.divui %v29, %v23 : index
      %v34 = arith.remui %v33, %v23 : index
      %v35 = arith.muli %v34, %v20 : index
      %v36 = arith.divui %v29, %v25 : index
      %v37 = arith.remui %v36, %v22 : index
      %v38 = arith.muli %v37, %v26 : index
      %v39 = arith.divui %v29, %v27 : index
      %v40 = arith.remui %v39, %v21 : index
      %v41 = arith.muli %v40, %v25 : index
      %v42 = arith.divui %v29, %v28 : index
      %v43 = arith.remui %v42, %v24 : index
      %v44 = arith.muli %v43, %v28 : index
      %v45 = arith.addi %v32, %v35 : index
      %v46 = arith.addi %v45, %v38 : index
      %v47 = arith.addi %v46, %v41 : index
      %v48 = arith.addi %v47, %v44 : index
      %v49 = memref.load %v0[%v48] : memref<134217728xf32>
      %v50 = arith.addi %v48, %v7 : index
      %v51 = arith.remui %v50, %v12 : index
      %v52 = arith.muli %v51, %v9 : index
      %v53 = arith.divui %v48, %v12 : index
      %v54 = arith.remui %v53, %v12 : index
      %v55 = arith.muli %v54, %v12 : index
      %v56 = arith.divui %v48, %v14 : index
      %v57 = arith.remui %v56, %v10 : index
      %v58 = arith.muli %v57, %v16 : index
      %v59 = arith.divui %v48, %v15 : index
      %v60 = arith.remui %v59, %v11 : index
      %v61 = arith.muli %v60, %v14 : index
      %v62 = arith.divui %v48, %v17 : index
      %v63 = arith.remui %v62, %v13 : index
      %v64 = arith.muli %v63, %v17 : index
      %v65 = arith.addi %v52, %v55 : index
      %v66 = arith.addi %v65, %v58 : index
      %v67 = arith.addi %v66, %v61 : index
      %v68 = arith.addi %v67, %v64 : index
      %v69 = memref.load %v1[%v68] : memref<134217728xf32>
      %v70 = arith.mulf %v49, %v69 : f32
      memref.store %v70, %v5[%v29] : memref<134217728xf32>
    }
    return
  }
}
""",
    '4494b3b6c6ab306f14515516dad0cc117ccb28c0013b263baee25ea4066d4a91': """\
module {
  func.func @s17_archived_elementwise_in16(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<2097152xf32>, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index) {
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
    '5c66017aa5b68c9451c383832fe397e0835143f5e41354d0293813ba67bb0951': """\
module {
  func.func @s18_archived_elementwise_in17(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<2097152xf32>, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index, %v7: memref<134217728xf32>, %v8: memref<134217728xf32>, %v9: index) {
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
    '2ef87dc93bc6d18caa23399b935afd933318d459d87a5464f0ca90c69b6eed97': """\
module {
  func.func @s29_archived_elementwise_in25(%v0: memref<49152xf32>, %v1: memref<49152xf32>, %v2: memref<147456xf32>, %v3: index, %v4: memref<147456xf32>, %v5: memref<9xi8>, %v6: memref<147456xf32>, %v7: index) {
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
    '1b2487bb27b0242a0a3a501df8c3959136287d7811236c1eaa28088cf7d91668': """\
module {
  func.func @s30_archived_elementwise_in29(%v0: memref<49152xf32>, %v1: memref<49152xf32>, %v2: memref<147456xf32>, %v3: index, %v4: memref<147456xf32>, %v5: memref<9xi8>, %v6: memref<147456xf32>, %v7: index, %v8: memref<147456xf32>, %v9: memref<147456xf32>, %v10: index) {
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
    '3de1e570ce858daab7ffa09e45ea47c1da5c1c2c4c1a99fcd8580a161f76a744': """\
module {
  func.func @s34_archived_elementwise_in33(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<33554432xf32>, %v4: memref<2097152xf32>, %v5: memref<33554432xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 8 : index
    %v14 = arith.constant 16 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 128 : index
    %v17 = arith.constant 1024 : index
    %v18 = arith.constant 2048 : index
    %v19 = arith.constant 8192 : index
    %v20 = arith.constant 16384 : index
    scf.for %v21 = %v9 to %v6 step %v10 {
      %v22 = memref.load %v3[%v21] : memref<33554432xf32>
      %v23 = arith.divui %v21, %v14 : index
      %v24 = arith.remui %v23, %v13 : index
      %v25 = arith.muli %v24, %v16 : index
      %v26 = arith.divui %v21, %v16 : index
      %v27 = arith.remui %v26, %v15 : index
      %v28 = arith.muli %v27, %v11 : index
      %v29 = arith.divui %v21, %v19 : index
      %v30 = arith.remui %v29, %v12 : index
      %v31 = arith.muli %v30, %v15 : index
      %v32 = arith.divui %v21, %v20 : index
      %v33 = arith.remui %v32, %v18 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<2097152xf32>
      %v39 = math.exp %v38 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v40 = arith.mulf %v22, %v39 : f32
      memref.store %v40, %v5[%v21] : memref<33554432xf32>
    }
    return
  }
}
""",
    'c304d0cf6d50a5471abe64225bd53348c29191a119584fee0fc1602d6c0491ef': """\
module {
  func.func @s35_archived_elementwise_in34(%v0: memref<2097152xf32>, %v1: memref<2097152xf32>, %v2: index, %v3: memref<33554432xf32>, %v4: memref<2097152xf32>, %v5: memref<33554432xf32>, %v6: index, %v7: memref<33554432xf32>, %v8: memref<33554432xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 2 : index
    %v16 = arith.constant 8 : index
    %v17 = arith.constant 16 : index
    %v18 = arith.constant 64 : index
    %v19 = arith.constant 128 : index
    %v20 = arith.constant 1024 : index
    %v21 = arith.constant 2048 : index
    %v22 = arith.constant 8192 : index
    %v23 = arith.constant 16384 : index
    %v24 = arith.constant 0 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 2 : index
    %v28 = arith.constant 8 : index
    %v29 = arith.constant 16 : index
    %v30 = arith.constant 64 : index
    %v31 = arith.constant 128 : index
    %v32 = arith.constant 1024 : index
    %v33 = arith.constant 2048 : index
    %v34 = arith.constant 8192 : index
    %v35 = arith.constant 16384 : index
    scf.for %v36 = %v24 to %v9 step %v25 {
      %v37 = arith.addi %v36, %v24 : index
      %v38 = arith.remui %v37, %v29 : index
      %v39 = arith.muli %v38, %v26 : index
      %v40 = arith.divui %v36, %v29 : index
      %v41 = arith.remui %v40, %v30 : index
      %v42 = arith.muli %v41, %v31 : index
      %v43 = arith.divui %v36, %v32 : index
      %v44 = arith.remui %v43, %v28 : index
      %v45 = arith.muli %v44, %v29 : index
      %v46 = arith.divui %v36, %v34 : index
      %v47 = arith.remui %v46, %v27 : index
      %v48 = arith.muli %v47, %v34 : index
      %v49 = arith.divui %v36, %v35 : index
      %v50 = arith.remui %v49, %v33 : index
      %v51 = arith.muli %v50, %v35 : index
      %v52 = arith.addi %v39, %v42 : index
      %v53 = arith.addi %v52, %v45 : index
      %v54 = arith.addi %v53, %v48 : index
      %v55 = arith.addi %v54, %v51 : index
      %v56 = memref.load %v3[%v55] : memref<33554432xf32>
      %v57 = arith.divui %v55, %v17 : index
      %v58 = arith.remui %v57, %v16 : index
      %v59 = arith.muli %v58, %v19 : index
      %v60 = arith.divui %v55, %v19 : index
      %v61 = arith.remui %v60, %v18 : index
      %v62 = arith.muli %v61, %v14 : index
      %v63 = arith.divui %v55, %v22 : index
      %v64 = arith.remui %v63, %v15 : index
      %v65 = arith.muli %v64, %v18 : index
      %v66 = arith.divui %v55, %v23 : index
      %v67 = arith.remui %v66, %v21 : index
      %v68 = arith.muli %v67, %v20 : index
      %v69 = arith.addi %v59, %v62 : index
      %v70 = arith.addi %v69, %v65 : index
      %v71 = arith.addi %v70, %v68 : index
      %v72 = memref.load %v0[%v71] : memref<2097152xf32>
      %v73 = math.exp %v72 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v74 = arith.mulf %v56, %v73 : f32
      memref.store %v74, %v8[%v36] : memref<33554432xf32>
    }
    return
  }
}
""",
    '45be529ae97c538e6ee5d8b7b16922d56a44aeb03ac2cbf4938ce37d3bd355fd': """\
module {
  func.func @s39_archived_elementwise_in38(%v0: memref<134217728xf32>, %v1: memref<134217728xf32>, %v2: memref<134217728xf32>, %v3: index, %v4: memref<134217728xf32>, %v5: memref<134217728xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 2 : index
    %v11 = arith.constant 8 : index
    %v12 = arith.constant 64 : index
    %v13 = arith.constant 2048 : index
    %v14 = arith.constant 4096 : index
    %v15 = arith.constant 32768 : index
    %v16 = arith.constant 65536 : index
    %v17 = arith.constant 0 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 2 : index
    %v21 = arith.constant 8 : index
    %v22 = arith.constant 64 : index
    %v23 = arith.constant 512 : index
    %v24 = arith.constant 2048 : index
    %v25 = arith.constant 4096 : index
    %v26 = arith.constant 32768 : index
    %v27 = arith.constant 65536 : index
    scf.for %v28 = %v17 to %v6 step %v18 {
      %v29 = arith.addi %v28, %v17 : index
      %v30 = arith.remui %v29, %v22 : index
      %v31 = arith.muli %v30, %v22 : index
      %v32 = arith.divui %v28, %v22 : index
      %v33 = arith.remui %v32, %v21 : index
      %v34 = arith.muli %v33, %v25 : index
      %v35 = arith.divui %v28, %v23 : index
      %v36 = arith.remui %v35, %v22 : index
      %v37 = arith.muli %v36, %v19 : index
      %v38 = arith.divui %v28, %v26 : index
      %v39 = arith.remui %v38, %v20 : index
      %v40 = arith.muli %v39, %v26 : index
      %v41 = arith.divui %v28, %v27 : index
      %v42 = arith.remui %v41, %v24 : index
      %v43 = arith.muli %v42, %v27 : index
      %v44 = arith.addi %v31, %v34 : index
      %v45 = arith.addi %v44, %v37 : index
      %v46 = arith.addi %v45, %v40 : index
      %v47 = arith.addi %v46, %v43 : index
      %v48 = memref.load %v0[%v47] : memref<134217728xf32>
      %v49 = arith.addi %v47, %v7 : index
      %v50 = arith.remui %v49, %v12 : index
      %v51 = arith.muli %v50, %v12 : index
      %v52 = arith.divui %v47, %v12 : index
      %v53 = arith.remui %v52, %v12 : index
      %v54 = arith.muli %v53, %v9 : index
      %v55 = arith.divui %v47, %v14 : index
      %v56 = arith.remui %v55, %v11 : index
      %v57 = arith.muli %v56, %v14 : index
      %v58 = arith.divui %v47, %v15 : index
      %v59 = arith.remui %v58, %v10 : index
      %v60 = arith.muli %v59, %v15 : index
      %v61 = arith.divui %v47, %v16 : index
      %v62 = arith.remui %v61, %v13 : index
      %v63 = arith.muli %v62, %v16 : index
      %v64 = arith.addi %v51, %v54 : index
      %v65 = arith.addi %v64, %v57 : index
      %v66 = arith.addi %v65, %v60 : index
      %v67 = arith.addi %v66, %v63 : index
      %v68 = memref.load %v1[%v67] : memref<134217728xf32>
      %v69 = arith.addf %v48, %v68 : f32
      memref.store %v69, %v5[%v28] : memref<134217728xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.reorder('s2_archived_elementwise', 's3_archived_misc')
    session = session.reorder('s2_archived_elementwise', 's4_archived_misc')
    session = session.reorder('s2_archived_elementwise', 's5_archived_misc')
    session = session.fuse(['s2_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in2', mode='drop', candidate=CANDIDATES['0151a5a462f1f2ce58d36d920c76f555b2e75eedb42848bc059dc53c16a2a137'])
    session = session.fuse(['s6_archived_elementwise_in2', 's7_archived_elementwise'], via='same_index', name='s7_archived_elementwise_in6', mode='drop', candidate=CANDIDATES['8f1bbd53148fd7b6fd897708b9af9d591c448ef44553c3ad4cbb430ec386fd38'])
    session = session.lower('s7_archived_elementwise_in6', 'loop.parallelize', at=[20], integers=[65535, 256])
    session = session.reorder('s11_archived_elementwise', 's12_archived_elementwise')
    session = session.fuse(['s11_archived_elementwise', 's13_archived_elementwise'], via='same_index', name='s13_archived_elementwise_in11', mode='drop', candidate=CANDIDATES['6546c23087a0eb98617ab9fb1fed35a6b8d2c70d576fa3d0be4d6e99d00c3eb2'])
    session = session.lower('s13_archived_elementwise_in11', 'loop.parallelize', at=[22], integers=[864, 1024])
    session = session.lower('s13_archived_elementwise_in11', 'loop.vectorize', at=[29], integers=[4])
    session = session.fuse(['s16_archived_elementwise', 's17_archived_elementwise'], via='same_index', name='s17_archived_elementwise_in16', mode='drop', candidate=CANDIDATES['4494b3b6c6ab306f14515516dad0cc117ccb28c0013b263baee25ea4066d4a91'])
    session = session.fuse(['s17_archived_elementwise_in16', 's18_archived_elementwise'], via='same_index', name='s18_archived_elementwise_in17', mode='drop', candidate=CANDIDATES['5c66017aa5b68c9451c383832fe397e0835143f5e41354d0293813ba67bb0951'])
    session = session.lower('s18_archived_elementwise_in17', 'loop.parallelize', at=[27], integers=[65535, 256])
    session = session.lower('s18_archived_elementwise_in17', 'loop.vectorize', at=[34], integers=[4])
    session = session.reorder('s25_archived_elementwise', 's26_archived_misc')
    session = session.reorder('s25_archived_elementwise', 's27_archived_misc')
    session = session.reorder('s25_archived_elementwise', 's28_archived_misc')
    session = session.fuse(['s25_archived_elementwise', 's29_archived_elementwise'], via='same_index', name='s29_archived_elementwise_in25', mode='drop', candidate=CANDIDATES['2ef87dc93bc6d18caa23399b935afd933318d459d87a5464f0ca90c69b6eed97'])
    session = session.fuse(['s29_archived_elementwise_in25', 's30_archived_elementwise'], via='same_index', name='s30_archived_elementwise_in29', mode='drop', candidate=CANDIDATES['1b2487bb27b0242a0a3a501df8c3959136287d7811236c1eaa28088cf7d91668'])
    session = session.lower('s30_archived_elementwise_in29', 'loop.parallelize', at=[17], integers=[576, 256])
    session = session.fuse(['s33_archived_elementwise', 's34_archived_elementwise'], via='same_index', name='s34_archived_elementwise_in33', mode='drop', candidate=CANDIDATES['3de1e570ce858daab7ffa09e45ea47c1da5c1c2c4c1a99fcd8580a161f76a744'])
    session = session.fuse(['s34_archived_elementwise_in33', 's35_archived_elementwise'], via='same_index', name='s35_archived_elementwise_in34', mode='drop', candidate=CANDIDATES['c304d0cf6d50a5471abe64225bd53348c29191a119584fee0fc1602d6c0491ef'])
    session = session.lower('s35_archived_elementwise_in34', 'loop.parallelize', at=[26], integers=[65535, 256])
    session = session.lower('s35_archived_elementwise_in34', 'loop.vectorize', at=[33], integers=[4])
    session = session.fuse(['s38_archived_elementwise', 's39_archived_elementwise'], via='same_index', name='s39_archived_elementwise_in38', mode='drop', candidate=CANDIDATES['45be529ae97c538e6ee5d8b7b16922d56a44aeb03ac2cbf4938ce37d3bd355fd'])
    session = session.lower('s39_archived_elementwise_in38', 'loop.parallelize', at=[21], integers=[1728, 1024])
    session = session.lower('s39_archived_elementwise_in38', 'loop.vectorize', at=[28], integers=[4])
    session = session.lower('s0_archived_scan_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s0_archived_scan_1', 'loop.stage_row_scans', at=[4], integers=[8, 2])
    session = session.lower('s1_archived_scan_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s1_archived_scan_1', 'loop.stage_row_scans', at=[4], integers=[8, 2])
    session = session.lower('s3_archived_misc', 'loop.parallelize', at=[3], integers=[8, 512])
    session = session.lower('s4_archived_misc', 'loop.parallelize', at=[4], integers=[16, 256])
    session = session.lower('s5_archived_misc', 'loop.parallelize', at=[4], integers=[16, 256])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s8_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s9_archived_elementwise', 'loop.parallelize', at=[12], integers=[432, 512])
    session = session.lower('s9_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower(['s10_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s10_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s12_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s12_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower(['s14_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s14_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s15_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 256])
    session = session.lower('s15_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s19_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s19_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower(['s20_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s20_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
    session = session.lower('s21_archived_misc', 'loop.parallelize', at=[8], integers=[32768, 512])
    session = session.lower('s22_archived_cat', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s23_archived_misc', 'loop.parallelize', at=[10], integers=[192, 256])
    session = session.lower('s24_archived_misc', 'loop.parallelize', at=[5], integers=[192, 256])
    session = session.lower('s26_archived_misc', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s27_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s28_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s31_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s31_archived_elementwise', 'loop.vectorize', at=[19], integers=[4])
    session = session.lower('s32_archived_bmm_folds', 'loop.map_output_folds', at=[7], integers=[65535, 128])
    session = session.lower('s36_archived_elementwise', 'loop.parallelize', at=[13], integers=[65535, 256])
    session = session.lower('s36_archived_elementwise', 'loop.vectorize', at=[20], integers=[4])
    session = session.lower(['s37_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s37_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'guarded', 'schedule': 'auto'})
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
