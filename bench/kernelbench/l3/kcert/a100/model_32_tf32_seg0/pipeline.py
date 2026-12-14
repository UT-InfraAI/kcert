"""KCert pass schedule for l3_model_32 (a100@v0, model_32_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)

CANDIDATES: dict[str, str] = {
    '8820b1d8656385c55a84f047627419f0edcc346a783c15a09d4826e68a1774ec': """\
module {
  func.func @s6_archived_elementwise_in5(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    'cd787b3ab39806f17e35690c888e603cf633fa8514689b73ee6e9a5e4595c923': """\
module {
  func.func @s9_archived_bmm_lanes_0_in7(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '7e48095e0ce65f1eecc3ee0de248ebdc9f44d17424ec3a78e88890a75fadfa66': """\
module {
  func.func @s9_archived_bmm_lanes_1_in8(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '26fe19546089a96f9bb4dc7e9c2953d43830b94a20a06bdd21c4299232b23025': """\
module {
  func.func @s27_archived_elementwise_in26(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    '9b0ed352c3eb99686b001923481284dd7b6919b53105f90d2de401bdaf05a8b0': """\
module {
  func.func @s30_archived_bmm_lanes_0_in28(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    'ba0bb3622df28566ef5dff7106fe1d370f74414d7cc1cd3979e3e204b592de66': """\
module {
  func.func @s30_archived_bmm_lanes_1_in29(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '9ddb8152e8a196634ac0ec5c54de78ddb4ca1a07a9d183aa3de6eac06474444b': """\
module {
  func.func @s48_archived_elementwise_in47(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    '19ea6a21dd2bc4f92a002d4ca6940cee9adddf5a10e7f0c21276a915c6e92f9f': """\
module {
  func.func @s51_archived_bmm_lanes_0_in49(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '3cfa42b08b443112eaec3a66d04a5e1e633099b81296a30af37c5f1644ad19ff': """\
module {
  func.func @s51_archived_bmm_lanes_1_in50(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '1b0b7519bf1e748f4d0571d06e80efc9af74f47f5f0d3af473aabc0469f7de64': """\
module {
  func.func @s69_archived_elementwise_in68(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    '3bc0402266d27f54e85ebeb7df58d09aa8b762c395a267d07b99df2c7e0dcfc3': """\
module {
  func.func @s72_archived_bmm_lanes_0_in70(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '552c6e6cd7abeade5ce9061398d3ee5c324e27afb54fcf25918833af9abf57b1': """\
module {
  func.func @s72_archived_bmm_lanes_1_in71(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    'd96729035014f48b707a2b12067154ab100c389e68c17884ca4092a9f542e84a': """\
module {
  func.func @s90_archived_elementwise_in89(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    '5261fd0b6da43f8b62085d4b312f5a4ca955d7c7153c9c72fcb9089b3b0454d9': """\
module {
  func.func @s93_archived_bmm_lanes_0_in91(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    'dcc162ddce5dc1c4ab196606e38a96c74639057c09696379e83e5cac1a7ff665': """\
module {
  func.func @s93_archived_bmm_lanes_1_in92(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '65ef7484e278513d0bfc67b93f1f9b8c59a897c66efcf95d044a81bbe0139b8e': """\
module {
  func.func @s111_archived_elementwise_in110(%v0: memref<7680xf32>, %v1: memref<384xf32>, %v2: memref<7680xf32>, %v3: index, %v4: memref<7680xf32>, %v5: memref<7680xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 384 : index
    %v11 = arith.constant 0 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 2 : index
    %v15 = arith.constant 3 : index
    %v16 = arith.constant 10 : index
    %v17 = arith.constant 128 : index
    %v18 = arith.constant 384 : index
    %v19 = arith.constant 1280 : index
    %v20 = arith.constant 2560 : index
    %v21 = arith.constant 3840 : index
    scf.for %v22 = %v11 to %v6 step %v12 {
      %v23 = arith.addi %v22, %v11 : index
      %v24 = arith.remui %v23, %v17 : index
      %v25 = arith.muli %v24, %v13 : index
      %v26 = arith.divui %v22, %v17 : index
      %v27 = arith.remui %v26, %v16 : index
      %v28 = arith.muli %v27, %v18 : index
      %v29 = arith.divui %v22, %v19 : index
      %v30 = arith.remui %v29, %v14 : index
      %v31 = arith.muli %v30, %v21 : index
      %v32 = arith.divui %v22, %v20 : index
      %v33 = arith.remui %v32, %v15 : index
      %v34 = arith.muli %v33, %v17 : index
      %v35 = arith.addi %v25, %v28 : index
      %v36 = arith.addi %v35, %v31 : index
      %v37 = arith.addi %v36, %v34 : index
      %v38 = memref.load %v0[%v37] : memref<7680xf32>
      %v39 = arith.addi %v37, %v7 : index
      %v40 = arith.remui %v39, %v10 : index
      %v41 = arith.muli %v40, %v9 : index
      %v42 = memref.load %v1[%v41] : memref<384xf32>
      %v43 = arith.addf %v38, %v42 : f32
      memref.store %v43, %v5[%v22] : memref<7680xf32>
    }
    return
  }
}
""",
    '34239867bbc1245e93ca38ede99a9df0c62b49d07a4dcaf80ef2577c3ae8a5dd': """\
module {
  func.func @s114_archived_bmm_lanes_0_in112(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v11 : index
      %v21 = arith.divui %v17, %v13 : index
      %v22 = arith.remui %v21, %v12 : index
      %v23 = arith.muli %v22, %v16 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
    '7d0a41dec508c0f815fd8d559bfa4e507362972f59fe39d229e36dfa6941da70': """\
module {
  func.func @s114_archived_bmm_lanes_1_in113(%v0: memref<2560xf32>, %v1: memref<2560xf32>, %v2: index, %v3: memref<2560xf32>, %v4: memref<2560xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0x3ED744FD : f32
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 2 : index
    %v13 = arith.constant 32 : index
    %v14 = arith.constant 40 : index
    %v15 = arith.constant 64 : index
    %v16 = arith.constant 1280 : index
    scf.for %v17 = %v9 to %v5 step %v10 {
      %v18 = arith.addi %v17, %v9 : index
      %v19 = arith.remui %v18, %v12 : index
      %v20 = arith.muli %v19, %v16 : index
      %v21 = arith.divui %v17, %v12 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v11 : index
      %v24 = arith.divui %v17, %v15 : index
      %v25 = arith.remui %v24, %v14 : index
      %v26 = arith.muli %v25, %v13 : index
      %v27 = arith.addi %v20, %v23 : index
      %v28 = arith.addi %v27, %v26 : index
      %v29 = memref.load %v0[%v28] : memref<2560xf32>
      %v30 = arith.mulf %v29, %v8 : f32
      memref.store %v30, %v4[%v17] : memref<2560xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s5_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in5', mode='drop', candidate=CANDIDATES['8820b1d8656385c55a84f047627419f0edcc346a783c15a09d4826e68a1774ec'])
    session = session.lower('s6_archived_elementwise_in5', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s6_archived_elementwise_in5', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s7_archived_elementwise', 's8_archived_elementwise')
    session = session.fuse(['s7_archived_elementwise', 's9_archived_bmm_lanes_0'], via='same_index', name='s9_archived_bmm_lanes_0_in7', mode='drop', candidate=CANDIDATES['cd787b3ab39806f17e35690c888e603cf633fa8514689b73ee6e9a5e4595c923'])
    session = session.reorder('s8_archived_elementwise', 's9_archived_bmm_lanes_0_in7')
    session = session.fuse(['s8_archived_elementwise', 's9_archived_bmm_lanes_1'], via='same_index', name='s9_archived_bmm_lanes_1_in8', mode='drop', candidate=CANDIDATES['7e48095e0ce65f1eecc3ee0de248ebdc9f44d17424ec3a78e88890a75fadfa66'])
    session = session.lower('s9_archived_bmm_lanes_0_in7', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s9_archived_bmm_lanes_1_in8', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s26_archived_elementwise', 's27_archived_elementwise'], via='same_index', name='s27_archived_elementwise_in26', mode='drop', candidate=CANDIDATES['26fe19546089a96f9bb4dc7e9c2953d43830b94a20a06bdd21c4299232b23025'])
    session = session.lower('s27_archived_elementwise_in26', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s27_archived_elementwise_in26', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s28_archived_elementwise', 's29_archived_elementwise')
    session = session.fuse(['s28_archived_elementwise', 's30_archived_bmm_lanes_0'], via='same_index', name='s30_archived_bmm_lanes_0_in28', mode='drop', candidate=CANDIDATES['9b0ed352c3eb99686b001923481284dd7b6919b53105f90d2de401bdaf05a8b0'])
    session = session.reorder('s29_archived_elementwise', 's30_archived_bmm_lanes_0_in28')
    session = session.fuse(['s29_archived_elementwise', 's30_archived_bmm_lanes_1'], via='same_index', name='s30_archived_bmm_lanes_1_in29', mode='drop', candidate=CANDIDATES['ba0bb3622df28566ef5dff7106fe1d370f74414d7cc1cd3979e3e204b592de66'])
    session = session.lower('s30_archived_bmm_lanes_0_in28', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s30_archived_bmm_lanes_1_in29', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s47_archived_elementwise', 's48_archived_elementwise'], via='same_index', name='s48_archived_elementwise_in47', mode='drop', candidate=CANDIDATES['9ddb8152e8a196634ac0ec5c54de78ddb4ca1a07a9d183aa3de6eac06474444b'])
    session = session.lower('s48_archived_elementwise_in47', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s48_archived_elementwise_in47', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s49_archived_elementwise', 's50_archived_elementwise')
    session = session.fuse(['s49_archived_elementwise', 's51_archived_bmm_lanes_0'], via='same_index', name='s51_archived_bmm_lanes_0_in49', mode='drop', candidate=CANDIDATES['19ea6a21dd2bc4f92a002d4ca6940cee9adddf5a10e7f0c21276a915c6e92f9f'])
    session = session.reorder('s50_archived_elementwise', 's51_archived_bmm_lanes_0_in49')
    session = session.fuse(['s50_archived_elementwise', 's51_archived_bmm_lanes_1'], via='same_index', name='s51_archived_bmm_lanes_1_in50', mode='drop', candidate=CANDIDATES['3cfa42b08b443112eaec3a66d04a5e1e633099b81296a30af37c5f1644ad19ff'])
    session = session.lower('s51_archived_bmm_lanes_0_in49', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s51_archived_bmm_lanes_1_in50', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s68_archived_elementwise', 's69_archived_elementwise'], via='same_index', name='s69_archived_elementwise_in68', mode='drop', candidate=CANDIDATES['1b0b7519bf1e748f4d0571d06e80efc9af74f47f5f0d3af473aabc0469f7de64'])
    session = session.lower('s69_archived_elementwise_in68', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s69_archived_elementwise_in68', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s70_archived_elementwise', 's71_archived_elementwise')
    session = session.fuse(['s70_archived_elementwise', 's72_archived_bmm_lanes_0'], via='same_index', name='s72_archived_bmm_lanes_0_in70', mode='drop', candidate=CANDIDATES['3bc0402266d27f54e85ebeb7df58d09aa8b762c395a267d07b99df2c7e0dcfc3'])
    session = session.reorder('s71_archived_elementwise', 's72_archived_bmm_lanes_0_in70')
    session = session.fuse(['s71_archived_elementwise', 's72_archived_bmm_lanes_1'], via='same_index', name='s72_archived_bmm_lanes_1_in71', mode='drop', candidate=CANDIDATES['552c6e6cd7abeade5ce9061398d3ee5c324e27afb54fcf25918833af9abf57b1'])
    session = session.lower('s72_archived_bmm_lanes_0_in70', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s72_archived_bmm_lanes_1_in71', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s89_archived_elementwise', 's90_archived_elementwise'], via='same_index', name='s90_archived_elementwise_in89', mode='drop', candidate=CANDIDATES['d96729035014f48b707a2b12067154ab100c389e68c17884ca4092a9f542e84a'])
    session = session.lower('s90_archived_elementwise_in89', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s90_archived_elementwise_in89', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s91_archived_elementwise', 's92_archived_elementwise')
    session = session.fuse(['s91_archived_elementwise', 's93_archived_bmm_lanes_0'], via='same_index', name='s93_archived_bmm_lanes_0_in91', mode='drop', candidate=CANDIDATES['5261fd0b6da43f8b62085d4b312f5a4ca955d7c7153c9c72fcb9089b3b0454d9'])
    session = session.reorder('s92_archived_elementwise', 's93_archived_bmm_lanes_0_in91')
    session = session.fuse(['s92_archived_elementwise', 's93_archived_bmm_lanes_1'], via='same_index', name='s93_archived_bmm_lanes_1_in92', mode='drop', candidate=CANDIDATES['dcc162ddce5dc1c4ab196606e38a96c74639057c09696379e83e5cac1a7ff665'])
    session = session.lower('s93_archived_bmm_lanes_0_in91', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s93_archived_bmm_lanes_1_in92', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s110_archived_elementwise', 's111_archived_elementwise'], via='same_index', name='s111_archived_elementwise_in110', mode='drop', candidate=CANDIDATES['65ef7484e278513d0bfc67b93f1f9b8c59a897c66efcf95d044a81bbe0139b8e'])
    session = session.lower('s111_archived_elementwise_in110', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s111_archived_elementwise_in110', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s112_archived_elementwise', 's113_archived_elementwise')
    session = session.fuse(['s112_archived_elementwise', 's114_archived_bmm_lanes_0'], via='same_index', name='s114_archived_bmm_lanes_0_in112', mode='drop', candidate=CANDIDATES['34239867bbc1245e93ca38ede99a9df0c62b49d07a4dcaf80ef2577c3ae8a5dd'])
    session = session.reorder('s113_archived_elementwise', 's114_archived_bmm_lanes_0_in112')
    session = session.fuse(['s113_archived_elementwise', 's114_archived_bmm_lanes_1'], via='same_index', name='s114_archived_bmm_lanes_1_in113', mode='drop', candidate=CANDIDATES['7d0a41dec508c0f815fd8d559bfa4e507362972f59fe39d229e36dfa6941da70'])
    session = session.lower('s114_archived_bmm_lanes_0_in112', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s114_archived_bmm_lanes_1_in113', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[240, 128])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 16, 8, 64, 16, 16, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[640, 128])
    session = session.lower('s1_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s1_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 1], strings=['static_launch'])
    session = session.lower('s2_archived_cat', 'loop.parallelize', at=[6], integers=[6912, 128])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s4_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[4])
    session = session.lower('s4_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s9_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s10_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s12_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s12_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s13_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s14_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s14_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s15_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s16_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s18_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s18_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s20_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s20_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s21_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s22_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s24_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s25_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[8])
    session = session.lower('s25_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s30_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[2, 1, 64, 2])
    session = session.lower('s31_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s33_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s33_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s35_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s35_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s36_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s37_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s39_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s39_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s41_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s41_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s42_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s43_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[8, 4])
    session = session.lower('s45_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s46_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[4])
    session = session.lower('s46_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s51_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[5, 1, 16, 2])
    session = session.lower('s52_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s54_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s54_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s55_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s56_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s56_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s57_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s58_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s60_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s60_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s62_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s62_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s63_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s64_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s67_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[8])
    session = session.lower('s67_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s72_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s73_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 4], strings=['single'])
    session = session.lower('s75_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s75_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s76_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s77_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s77_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s78_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s81_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s81_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s83_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s83_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s84_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s87_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s88_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[8])
    session = session.lower('s88_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s93_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s94_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 8], strings=['tree'])
    session = session.lower('s96_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s96_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s97_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s98_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s98_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s99_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s100_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[8, 4])
    session = session.lower('s102_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s102_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s104_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s104_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s105_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s106_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s108_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s109_archived_bmm_lanes', 'loop.unroll_hint', at=[6, 2, 0], integers=[4])
    session = session.lower('s109_archived_bmm_lanes', 'loop.map_output_folds_lanes', at=[6], integers=[20, 12, 1, 32])
    session = session.lower('s114_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[2, 1, 64, 2])
    session = session.lower('s115_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s117_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s117_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s118_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s119_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s119_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s120_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s121_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s123_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s123_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s125_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s125_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s126_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s127_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[8, 4])
    session = session.lower('s129_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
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
