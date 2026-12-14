"""KCert pass schedule for l3_model_29 (a100@v0, model_29_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)

CANDIDATES: dict[str, str] = {
    'df72bc72371ef8397d02c642dcc3937c27187109535c1cbe75f87293343ac01d': """\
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
    '93c3a9b0b824342a5254844f6395fd93e47bc5b275389372f4969321372576c2': """\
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
    '1cd03eafdce74c3d130c508df8786047678b3f95c78b73e394774e259eacf436': """\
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
    '1083c8168a7114d7262f4b92023bae6e490a085437f9ca338f6d602562f6b08a': """\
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
    'd90eeef3ebfe4715ed147e6efae515cdf0fb97485400750eb0b289e4f48292c5': """\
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
    '0a50a2ac40232a413c59ef1e9b064e728f8d4560dde0b32b4722a58ae965f0ea': """\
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
    'a1b37338e876044294a722f38a6f810f3b659606426d4ae49afab62d82438d03': """\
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
    'a3ae9cce4ae8ab3005f41bb2688f99ec03233f7a76b1bb280d43fc92b8658962': """\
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
    '70a1b68f3f78189d51093ae61e54e3cd2fb1d7f8a5cf77b46906c1f95c939248': """\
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
    '7e8684368317b977e4a5c5760b058a46acec475671ed9d8b0aa136b897098002': """\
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
    'aea37125c4a8bca2f3ec0870dab9089a571798952d306cbff5e8a7c6b7702279': """\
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
    '2b8040cdad509a7cd944b3c6aa5fdf85fff1d6e420a6243151ad820768b2d515': """\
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
    '6fc0e156db09e9ba7ead7e298b8263114c95b62028aa06ae1b67845bc1bfc2ff': """\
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
    '5410669af2e15fe946ddfa2bdc829dba15748017e0937dea2dd853c71ab97ef9': """\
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
    '203092947c17b55a4395ee87652b17c7400b1ba9bd1f678e48e283807ff5cf79': """\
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
    session = session.fuse(['s5_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in5', mode='drop', candidate=CANDIDATES['df72bc72371ef8397d02c642dcc3937c27187109535c1cbe75f87293343ac01d'])
    session = session.lower('s6_archived_elementwise_in5', 'loop.parallelize', at=[22], integers=[11760, 256])
    session = session.fuse(['s20_archived_elementwise', 's21_archived_elementwise'], via='same_index', name='s21_archived_elementwise_in20', mode='drop', candidate=CANDIDATES['93c3a9b0b824342a5254844f6395fd93e47bc5b275389372f4969321372576c2'])
    session = session.lower('s21_archived_elementwise_in20', 'loop.parallelize', at=[22], integers=[864, 256])
    session = session.fuse(['s23_archived_elementwise', 's24_archived_elementwise'], via='same_index', name='s24_archived_elementwise_in23', mode='drop', candidate=CANDIDATES['1cd03eafdce74c3d130c508df8786047678b3f95c78b73e394774e259eacf436'])
    session = session.lower('s24_archived_elementwise_in23', 'loop.parallelize', at=[22], integers=[864, 256])
    session = session.fuse(['s39_archived_elementwise', 's40_archived_elementwise'], via='same_index', name='s40_archived_elementwise_in39', mode='drop', candidate=CANDIDATES['1083c8168a7114d7262f4b92023bae6e490a085437f9ca338f6d602562f6b08a'])
    session = session.lower('s40_archived_elementwise_in39', 'loop.parallelize', at=[22], integers=[1728, 256])
    session = session.fuse(['s54_archived_elementwise', 's55_archived_elementwise'], via='same_index', name='s55_archived_elementwise_in54', mode='drop', candidate=CANDIDATES['d90eeef3ebfe4715ed147e6efae515cdf0fb97485400750eb0b289e4f48292c5'])
    session = session.lower('s55_archived_elementwise_in54', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.fuse(['s57_archived_elementwise', 's58_archived_elementwise'], via='same_index', name='s58_archived_elementwise_in57', mode='drop', candidate=CANDIDATES['0a50a2ac40232a413c59ef1e9b064e728f8d4560dde0b32b4722a58ae965f0ea'])
    session = session.lower('s58_archived_elementwise_in57', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.fuse(['s73_archived_elementwise', 's74_archived_elementwise'], via='same_index', name='s74_archived_elementwise_in73', mode='drop', candidate=CANDIDATES['a1b37338e876044294a722f38a6f810f3b659606426d4ae49afab62d82438d03'])
    session = session.lower('s74_archived_elementwise_in73', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.fuse(['s88_archived_elementwise', 's89_archived_elementwise'], via='same_index', name='s89_archived_elementwise_in88', mode='drop', candidate=CANDIDATES['a3ae9cce4ae8ab3005f41bb2688f99ec03233f7a76b1bb280d43fc92b8658962'])
    session = session.lower('s89_archived_elementwise_in88', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.fuse(['s91_archived_elementwise', 's92_archived_elementwise'], via='same_index', name='s92_archived_elementwise_in91', mode='drop', candidate=CANDIDATES['70a1b68f3f78189d51093ae61e54e3cd2fb1d7f8a5cf77b46906c1f95c939248'])
    session = session.lower('s92_archived_elementwise_in91', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.fuse(['s103_archived_elementwise', 's104_archived_elementwise'], via='same_index', name='s104_archived_elementwise_in103', mode='drop', candidate=CANDIDATES['7e8684368317b977e4a5c5760b058a46acec475671ed9d8b0aa136b897098002'])
    session = session.lower('s104_archived_elementwise_in103', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.fuse(['s118_archived_elementwise', 's119_archived_elementwise'], via='same_index', name='s119_archived_elementwise_in118', mode='drop', candidate=CANDIDATES['aea37125c4a8bca2f3ec0870dab9089a571798952d306cbff5e8a7c6b7702279'])
    session = session.lower('s119_archived_elementwise_in118', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.fuse(['s121_archived_elementwise', 's122_archived_elementwise'], via='same_index', name='s122_archived_elementwise_in121', mode='drop', candidate=CANDIDATES['2b8040cdad509a7cd944b3c6aa5fdf85fff1d6e420a6243151ad820768b2d515'])
    session = session.lower('s122_archived_elementwise_in121', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.fuse(['s133_archived_elementwise', 's134_archived_elementwise'], via='same_index', name='s134_archived_elementwise_in133', mode='drop', candidate=CANDIDATES['6fc0e156db09e9ba7ead7e298b8263114c95b62028aa06ae1b67845bc1bfc2ff'])
    session = session.lower('s134_archived_elementwise_in133', 'loop.parallelize', at=[22], integers=[1728, 128])
    session = session.fuse(['s148_archived_elementwise', 's149_archived_elementwise'], via='same_index', name='s149_archived_elementwise_in148', mode='drop', candidate=CANDIDATES['5410669af2e15fe946ddfa2bdc829dba15748017e0937dea2dd853c71ab97ef9'])
    session = session.lower('s149_archived_elementwise_in148', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.fuse(['s151_archived_elementwise', 's152_archived_elementwise'], via='same_index', name='s152_archived_elementwise_in151', mode='drop', candidate=CANDIDATES['203092947c17b55a4395ee87652b17c7400b1ba9bd1f678e48e283807ff5cf79'])
    session = session.lower('s152_archived_elementwise_in151', 'loop.parallelize', at=[22], integers=[6615, 256])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[5880, 256])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s1_archived_layernorm_stats_1', 'loop.map_output_folds', at=[7], integers=[980, 32])
    session = session.lower('s2_archived_layernorm_apply_0', 'loop.parallelize', at=[7], integers=[11760, 256])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.parallelize', at=[3], integers=[5880, 128])
    session = session.lower('s2_archived_layernorm_apply_1', 'loop.vectorize', at=[10], integers=[4])
    session = session.lower('s3_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s7_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[47040, 64])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 512])
    session = session.lower('s9_archived_elementwise', 'loop.parallelize', at=[12], integers=[23520, 128])
    session = session.lower('s11_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s13_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s14_archived_elementwise', 'loop.parallelize', at=[5], integers=[47040, 256])
    session = session.lower('s15_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s16_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s17_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s19_archived_misc', 'loop.parallelize', at=[11], integers=[14884, 256])
    session = session.lower('s22_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[59535, 64])
    session = session.lower('s25_archived_elementwise', 'loop.parallelize', at=[10], integers=[23520, 128])
    session = session.lower('s27_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s29_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s30_archived_elementwise', 'loop.parallelize', at=[5], integers=[47040, 256])
    session = session.lower('s31_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s32_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 256])
    session = session.lower('s33_archived_cat', 'loop.parallelize', at=[9], integers=[23520, 128])
    session = session.lower('s34_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s36_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s37_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s41_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[23520, 64])
    session = session.lower('s42_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 256])
    session = session.lower('s43_archived_elementwise', 'loop.parallelize', at=[12], integers=[11760, 128])
    session = session.lower('s45_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s47_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s48_archived_elementwise', 'loop.parallelize', at=[5], integers=[23520, 256])
    session = session.lower('s49_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s50_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 128])
    session = session.lower('s51_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s53_archived_misc', 'loop.parallelize', at=[11], integers=[9188, 256])
    session = session.lower('s56_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[36750, 64])
    session = session.lower('s59_archived_elementwise', 'loop.parallelize', at=[10], integers=[11760, 128])
    session = session.lower('s61_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s63_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s64_archived_elementwise', 'loop.parallelize', at=[5], integers=[23520, 256])
    session = session.lower('s65_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[2], integers=[11760, 128])
    session = session.lower('s67_archived_cat', 'loop.parallelize', at=[9], integers=[5880, 256])
    session = session.lower('s68_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s70_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s71_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s75_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s76_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 1024])
    session = session.lower('s77_archived_elementwise', 'loop.parallelize', at=[12], integers=[5880, 128])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s81_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s82_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s83_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s84_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s87_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s90_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s93_archived_elementwise', 'loop.parallelize', at=[10], integers=[5880, 128])
    session = session.lower('s95_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s97_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s98_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s99_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s100_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s101_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s105_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s106_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 1024])
    session = session.lower('s107_archived_elementwise', 'loop.parallelize', at=[12], integers=[5880, 128])
    session = session.lower('s109_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s111_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s112_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s113_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s114_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s115_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s117_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s120_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s123_archived_elementwise', 'loop.parallelize', at=[10], integers=[5880, 128])
    session = session.lower('s125_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s127_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s128_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s129_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s130_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s131_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s135_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s136_archived_elementwise', 'loop.parallelize', at=[10], integers=[216, 1024])
    session = session.lower('s137_archived_elementwise', 'loop.parallelize', at=[12], integers=[5880, 128])
    session = session.lower('s139_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s141_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s142_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s143_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s144_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s145_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s147_archived_misc', 'loop.parallelize', at=[11], integers=[6615, 256])
    session = session.lower('s150_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s153_archived_elementwise', 'loop.parallelize', at=[10], integers=[5880, 128])
    session = session.lower('s155_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s157_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s158_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 512])
    session = session.lower('s159_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s160_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 128])
    session = session.lower('s161_archived_cat', 'loop.parallelize', at=[9], integers=[2940, 256])
    session = session.lower('s162_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s164_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s165_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s167_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s168_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s169_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s171_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s173_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s174_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 128])
    session = session.lower('s175_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s176_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 256])
    session = session.lower('s177_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s179_archived_elementwise', 'loop.parallelize', at=[10], integers=[1470, 256])
    session = session.lower('s180_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[3456, 64])
    session = session.lower('s181_archived_elementwise', 'loop.parallelize', at=[10], integers=[432, 256])
    session = session.lower('s183_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s185_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s186_archived_elementwise', 'loop.parallelize', at=[5], integers=[1728, 128])
    session = session.lower('s187_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s188_archived_elementwise', 'loop.parallelize', at=[2], integers=[1470, 256])
    session = session.lower('s189_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s191_archived_reduce', 'loop.map_output_folds_tiled', at=[11], integers=[1, 64, 64], strings=['static_launch'])
    session = session.lower('s192_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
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
