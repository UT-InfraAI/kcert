"""KCert pass schedule for l3_model_32 (a100@v0, model_32_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    '1a15994f1d0d25dc58481cd494a1a7eb662f979e026334df04a6f89d9a2424f4': """\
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
    '1d2ab632f3b5805d5022a5791bc862528fc4195e16092262d30e70b5ae928dc2': """\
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
    '3e7eda6ce8674b95076bb051a705b6d9ff71aca177b609d26e1c0e5a25c95197': """\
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
    'bad5556c93eaffb1d18943139ec6c8caeca5cd1f6f26d07688077f4cee5f535f': """\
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
    'c1bfccb1c83acbf8db9ea3f317c82c6271aaa4404f12dd9cd4646f61d745edc8': """\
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
    '4c65dbdb2cf4fd38c508a0e7c91073ca47483ea8baf8814849ba91abb9dc1a02': """\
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
    'bff27d9aa3b40a9f1cfddb154b342ab40c929ce002295ad721d886c77594ab9b': """\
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
    '1dcf4f6b174ac0589c40af720942144ab6dd33075deda60a7cfcc44f65dd3ca9': """\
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
    '1f4a55858d83bfcea3ccaf528ce8066ab35603984a5ccafe877782dfcf7aecca': """\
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
    '8f11d0c79fd2a5756ed45045c81eae6db5cec98b4c2a54045af814b18a7192de': """\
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
    'e0d659314fca0f1856eda5bf8e01ed045b20be0146c13ff567cc1c99e9e5c089': """\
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
    '8880bdd880a24b3fb78a96199466ff717c40f954e1400f7d51113a0152a1b7bf': """\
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
    '0db16f599f56849f782c4da35c1689cb4c7f0f1300173e9943f858ec42e23618': """\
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
    '5c5b9b5800bcd14027758b54d1468c4e851fbb2d2b12bb1aea5b31a0e7931935': """\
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
    '64d51d3b2779f86a8ee719cacf5aa4d7895e85eb987837ed3ff05a205ce2d2d3': """\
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
    'ae04381de1f30649f1cfd74bc4b15baf1920d0f6e71ef124582c6d0cb67110fd': """\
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
    '1779ed425aafdce7210a414da6bce460093e7a8a5b84f9633ea96726a196ef0c': """\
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
    'a2147436a75a872db830d86d5dcc6c868eab7255f4c1c3730aa6bd9ab5199b65': """\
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
    session = session.fuse(['s5_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in5', mode='drop', candidate=CANDIDATES['1a15994f1d0d25dc58481cd494a1a7eb662f979e026334df04a6f89d9a2424f4'])
    session = session.lower('s6_archived_elementwise_in5', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s6_archived_elementwise_in5', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s7_archived_elementwise', 's8_archived_elementwise')
    session = session.fuse(['s7_archived_elementwise', 's9_archived_bmm_lanes_0'], via='same_index', name='s9_archived_bmm_lanes_0_in7', mode='drop', candidate=CANDIDATES['1d2ab632f3b5805d5022a5791bc862528fc4195e16092262d30e70b5ae928dc2'])
    session = session.reorder('s8_archived_elementwise', 's9_archived_bmm_lanes_0_in7')
    session = session.fuse(['s8_archived_elementwise', 's9_archived_bmm_lanes_1'], via='same_index', name='s9_archived_bmm_lanes_1_in8', mode='drop', candidate=CANDIDATES['3e7eda6ce8674b95076bb051a705b6d9ff71aca177b609d26e1c0e5a25c95197'])
    session = session.lower('s9_archived_bmm_lanes_0_in7', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s9_archived_bmm_lanes_1_in8', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s26_archived_elementwise', 's27_archived_elementwise'], via='same_index', name='s27_archived_elementwise_in26', mode='drop', candidate=CANDIDATES['bad5556c93eaffb1d18943139ec6c8caeca5cd1f6f26d07688077f4cee5f535f'])
    session = session.lower('s27_archived_elementwise_in26', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s27_archived_elementwise_in26', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s28_archived_elementwise', 's29_archived_elementwise')
    session = session.fuse(['s28_archived_elementwise', 's30_archived_bmm_lanes_0'], via='same_index', name='s30_archived_bmm_lanes_0_in28', mode='drop', candidate=CANDIDATES['c1bfccb1c83acbf8db9ea3f317c82c6271aaa4404f12dd9cd4646f61d745edc8'])
    session = session.reorder('s29_archived_elementwise', 's30_archived_bmm_lanes_0_in28')
    session = session.fuse(['s29_archived_elementwise', 's30_archived_bmm_lanes_1'], via='same_index', name='s30_archived_bmm_lanes_1_in29', mode='drop', candidate=CANDIDATES['4c65dbdb2cf4fd38c508a0e7c91073ca47483ea8baf8814849ba91abb9dc1a02'])
    session = session.lower('s30_archived_bmm_lanes_0_in28', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s30_archived_bmm_lanes_1_in29', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s47_archived_elementwise', 's48_archived_elementwise'], via='same_index', name='s48_archived_elementwise_in47', mode='drop', candidate=CANDIDATES['bff27d9aa3b40a9f1cfddb154b342ab40c929ce002295ad721d886c77594ab9b'])
    session = session.lower('s48_archived_elementwise_in47', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s48_archived_elementwise_in47', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s49_archived_elementwise', 's50_archived_elementwise')
    session = session.fuse(['s49_archived_elementwise', 's51_archived_bmm_lanes_0'], via='same_index', name='s51_archived_bmm_lanes_0_in49', mode='drop', candidate=CANDIDATES['1dcf4f6b174ac0589c40af720942144ab6dd33075deda60a7cfcc44f65dd3ca9'])
    session = session.reorder('s50_archived_elementwise', 's51_archived_bmm_lanes_0_in49')
    session = session.fuse(['s50_archived_elementwise', 's51_archived_bmm_lanes_1'], via='same_index', name='s51_archived_bmm_lanes_1_in50', mode='drop', candidate=CANDIDATES['1f4a55858d83bfcea3ccaf528ce8066ab35603984a5ccafe877782dfcf7aecca'])
    session = session.lower('s51_archived_bmm_lanes_0_in49', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s51_archived_bmm_lanes_1_in50', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s68_archived_elementwise', 's69_archived_elementwise'], via='same_index', name='s69_archived_elementwise_in68', mode='drop', candidate=CANDIDATES['8f11d0c79fd2a5756ed45045c81eae6db5cec98b4c2a54045af814b18a7192de'])
    session = session.lower('s69_archived_elementwise_in68', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s69_archived_elementwise_in68', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s70_archived_elementwise', 's71_archived_elementwise')
    session = session.fuse(['s70_archived_elementwise', 's72_archived_bmm_lanes_0'], via='same_index', name='s72_archived_bmm_lanes_0_in70', mode='drop', candidate=CANDIDATES['e0d659314fca0f1856eda5bf8e01ed045b20be0146c13ff567cc1c99e9e5c089'])
    session = session.reorder('s71_archived_elementwise', 's72_archived_bmm_lanes_0_in70')
    session = session.fuse(['s71_archived_elementwise', 's72_archived_bmm_lanes_1'], via='same_index', name='s72_archived_bmm_lanes_1_in71', mode='drop', candidate=CANDIDATES['8880bdd880a24b3fb78a96199466ff717c40f954e1400f7d51113a0152a1b7bf'])
    session = session.lower('s72_archived_bmm_lanes_0_in70', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s72_archived_bmm_lanes_1_in71', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s89_archived_elementwise', 's90_archived_elementwise'], via='same_index', name='s90_archived_elementwise_in89', mode='drop', candidate=CANDIDATES['0db16f599f56849f782c4da35c1689cb4c7f0f1300173e9943f858ec42e23618'])
    session = session.lower('s90_archived_elementwise_in89', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s90_archived_elementwise_in89', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s91_archived_elementwise', 's92_archived_elementwise')
    session = session.fuse(['s91_archived_elementwise', 's93_archived_bmm_lanes_0'], via='same_index', name='s93_archived_bmm_lanes_0_in91', mode='drop', candidate=CANDIDATES['5c5b9b5800bcd14027758b54d1468c4e851fbb2d2b12bb1aea5b31a0e7931935'])
    session = session.reorder('s92_archived_elementwise', 's93_archived_bmm_lanes_0_in91')
    session = session.fuse(['s92_archived_elementwise', 's93_archived_bmm_lanes_1'], via='same_index', name='s93_archived_bmm_lanes_1_in92', mode='drop', candidate=CANDIDATES['64d51d3b2779f86a8ee719cacf5aa4d7895e85eb987837ed3ff05a205ce2d2d3'])
    session = session.lower('s93_archived_bmm_lanes_0_in91', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s93_archived_bmm_lanes_1_in92', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.fuse(['s110_archived_elementwise', 's111_archived_elementwise'], via='same_index', name='s111_archived_elementwise_in110', mode='drop', candidate=CANDIDATES['ae04381de1f30649f1cfd74bc4b15baf1920d0f6e71ef124582c6d0cb67110fd'])
    session = session.lower('s111_archived_elementwise_in110', 'loop.parallelize', at=[15], integers=[30, 256])
    session = session.lower('s111_archived_elementwise_in110', 'loop.vectorize', at=[22], integers=[4])
    session = session.reorder('s112_archived_elementwise', 's113_archived_elementwise')
    session = session.fuse(['s112_archived_elementwise', 's114_archived_bmm_lanes_0'], via='same_index', name='s114_archived_bmm_lanes_0_in112', mode='drop', candidate=CANDIDATES['1779ed425aafdce7210a414da6bce460093e7a8a5b84f9633ea96726a196ef0c'])
    session = session.reorder('s113_archived_elementwise', 's114_archived_bmm_lanes_0_in112')
    session = session.fuse(['s113_archived_elementwise', 's114_archived_bmm_lanes_1'], via='same_index', name='s114_archived_bmm_lanes_1_in113', mode='drop', candidate=CANDIDATES['a2147436a75a872db830d86d5dcc6c868eab7255f4c1c3730aa6bd9ab5199b65'])
    session = session.lower('s114_archived_bmm_lanes_0_in112', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s114_archived_bmm_lanes_1_in113', 'loop.parallelize', at=[11], integers=[10, 256])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[10], integers=[240, 128])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 16, 8, 64, 16, 16, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[640, 128])
    session = session.lower('s1_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s1_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 1], strings=['static_launch'])
    session = session.lower('s2_archived_cat', 'loop.parallelize', at=[6], integers=[6912, 128])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s3_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s4_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s4_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s9_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s10_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s12_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s12_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s13_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s13_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s14_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s14_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s15_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s15_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s16_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s18_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s18_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s20_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s20_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s21_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s21_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s22_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 8])
    session = session.lower('s24_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s24_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s25_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s25_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s30_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[2, 1, 64, 2])
    session = session.lower('s31_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s33_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s33_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s34_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s35_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s35_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s36_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s36_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s37_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s39_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s39_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s41_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s41_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s42_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s42_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s43_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[8, 4])
    session = session.lower('s45_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s45_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s46_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s46_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s51_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[5, 1, 16, 2])
    session = session.lower('s52_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s54_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s54_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s55_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s55_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s56_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s56_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s57_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s57_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s58_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s60_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s60_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s62_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s62_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s63_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s63_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s64_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s66_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s66_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s67_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s67_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s72_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s73_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 4], strings=['single'])
    session = session.lower('s75_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s75_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s76_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s76_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s77_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s77_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s78_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s78_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s79_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 1])
    session = session.lower('s81_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s81_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s83_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s83_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s84_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s84_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s85_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[16, 4])
    session = session.lower('s87_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s87_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s88_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s88_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s93_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[3, 1, 32, 2])
    session = session.lower('s94_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[1, 8], strings=['tree'])
    session = session.lower('s96_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s96_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s97_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s97_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s98_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s98_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s99_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s99_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s100_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[8, 4])
    session = session.lower('s102_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s102_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s104_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s104_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s105_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s105_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
    session = session.lower('s106_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s108_archived_elementwise', 'loop.parallelize', at=[8], integers=[864, 128])
    session = session.lower('s108_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower(['s109_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s109_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s114_archived_bmm_lanes_2', 'loop.map_output_folds_lanes', at=[7], integers=[2, 1, 64, 2])
    session = session.lower('s115_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[2, 8], strings=['single'])
    session = session.lower('s117_archived_bmm_folds_0', 'loop.parallelize', at=[8], integers=[10, 256])
    session = session.lower('s117_archived_bmm_folds_1', 'loop.map_output_folds', at=[7], integers=[20, 128])
    session = session.lower('s118_archived_elementwise', 'loop.parallelize', at=[11], integers=[864, 128])
    session = session.lower('s118_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s119_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s119_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s120_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s120_archived_elementwise', 'loop.vectorize', at=[15], integers=[4])
    session = session.lower('s121_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 4])
    session = session.lower('s123_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s123_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 2], strings=['static_launch'])
    session = session.lower('s125_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s125_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[20, 256, 1], strings=['static_launch'])
    session = session.lower('s126_archived_elementwise', 'loop.parallelize', at=[2], integers=[1728, 128])
    session = session.lower('s126_archived_elementwise', 'loop.vectorize', at=[9], integers=[4])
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
