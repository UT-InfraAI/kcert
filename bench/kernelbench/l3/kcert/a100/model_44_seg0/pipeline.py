"""KCert pass schedule for l3_model_44 (a100@v0, model_44_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)

CANDIDATES: dict[str, str] = {
    '5dc545a8baf2b49ce0cbc7d63f652dfcad8445fa63a2ef592484fd0333ef9e70': """\
module {
  func.func @s8_archived_elementwise_in6(%v0: memref<523776xf32>, %v1: memref<262144xi8>, %v2: index, %v3: memref<268435456xf32>, %v4: memref<262144xi8>, %v5: memref<268435456xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 512 : index
    %v11 = arith.constant 1024 : index
    %v12 = arith.constant 0x00000000 : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 512 : index
    %v17 = arith.constant 0xFF800000 : f32
    %v18 = arith.constant 0 : i8
    scf.for %v19 = %v13 to %v6 step %v14 {
      %v20 = memref.load %v3[%v19] : memref<268435456xf32>
      %v21 = arith.addi %v19, %v13 : index
      %v22 = arith.remui %v21, %v16 : index
      %v23 = arith.muli %v22, %v15 : index
      %v24 = arith.divui %v19, %v16 : index
      %v25 = arith.remui %v24, %v16 : index
      %v26 = arith.muli %v25, %v16 : index
      %v27 = arith.addi %v23, %v26 : index
      %v28 = arith.addi %v27, %v7 : index
      %v29 = arith.remui %v28, %v10 : index
      %v30 = arith.muli %v29, %v9 : index
      %v31 = arith.divui %v27, %v10 : index
      %v32 = arith.remui %v31, %v10 : index
      %v33 = arith.muli %v32, %v11 : index
      %v34 = arith.addi %v30, %v33 : index
      %v35 = memref.load %v0[%v34] : memref<523776xf32>
      %v36 = arith.cmpf ole, %v35, %v12 : f32
      %v37 = arith.cmpf ole, %v12, %v35 : f32
      %v38 = arith.andi %v36, %v37 : i1
      %v39 = arith.extui %v38 : i1 to i8
      %v40 = arith.cmpi ne, %v39, %v18 : i8
      %v41 = arith.select %v40, %v17, %v20 : f32
      memref.store %v41, %v5[%v19] : memref<268435456xf32>
    }
    return
  }
}
""",
    '9faf388247bbf5c1f7a89d701ed830f1942e51bd36103f249f03bc945b24ca76': """\
module {
  func.func @s8_archived_elementwise_in6_in7(%v0: memref<268435456xf32>, %v1: memref<268435456xf32>, %v2: index, %v3: memref<523776xf32>, %v4: memref<262144xi8>, %v5: index, %v6: memref<268435456xf32>, %v7: memref<262144xi8>, %v8: memref<268435456xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x3DD105EC : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 1 : index
    %v16 = arith.constant 512 : index
    %v17 = arith.constant 1024 : index
    %v18 = arith.constant 0x00000000 : f32
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 512 : index
    %v23 = arith.constant 0xFF800000 : f32
    %v24 = arith.constant 0 : i8
    scf.for %v25 = %v19 to %v9 step %v20 {
      %v26 = memref.load %v0[%v25] : memref<268435456xf32>
      %v27 = arith.mulf %v26, %v12 : f32
      %v28 = arith.addi %v25, %v19 : index
      %v29 = arith.remui %v28, %v22 : index
      %v30 = arith.muli %v29, %v21 : index
      %v31 = arith.divui %v25, %v22 : index
      %v32 = arith.remui %v31, %v22 : index
      %v33 = arith.muli %v32, %v22 : index
      %v34 = arith.addi %v30, %v33 : index
      %v35 = arith.addi %v34, %v13 : index
      %v36 = arith.remui %v35, %v16 : index
      %v37 = arith.muli %v36, %v15 : index
      %v38 = arith.divui %v34, %v16 : index
      %v39 = arith.remui %v38, %v16 : index
      %v40 = arith.muli %v39, %v17 : index
      %v41 = arith.addi %v37, %v40 : index
      %v42 = memref.load %v3[%v41] : memref<523776xf32>
      %v43 = arith.cmpf ole, %v42, %v18 : f32
      %v44 = arith.cmpf ole, %v18, %v42 : f32
      %v45 = arith.andi %v43, %v44 : i1
      %v46 = arith.extui %v45 : i1 to i8
      %v47 = arith.cmpi ne, %v46, %v24 : i8
      %v48 = arith.select %v47, %v23, %v27 : f32
      memref.store %v48, %v8[%v25] : memref<268435456xf32>
    }
    return
  }
}
""",
    '89832678ab8304e9492731605346165e54f6c1b1ea759345fea8d75d809cc09c': """\
module {
  func.func @s26_archived_elementwise_in19(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: memref<201326592xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x3F000000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    scf.for %v12 = %v10 to %v6 step %v11 {
      %v13 = memref.load %v0[%v12] : memref<201326592xf32>
      %v14 = arith.mulf %v13, %v9 : f32
      %v15 = memref.load %v4[%v12] : memref<201326592xf32>
      %v16 = arith.mulf %v14, %v15 : f32
      memref.store %v16, %v5[%v12] : memref<201326592xf32>
    }
    return
  }
}
""",
    '226af36f0b1636086590bd4b48fa10e485e010e49f78af051edbd652ad40124d': """\
module {
  func.func @s21_archived_elementwise_in20(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index) {
    %v6 = arith.constant 0 : index
    %v7 = arith.constant 1 : index
    %v8 = arith.constant 0 : index
    %v9 = arith.constant 1 : index
    %v10 = arith.constant 0x3D372713 : f32
    scf.for %v11 = %v8 to %v5 step %v9 {
      %v12 = memref.load %v0[%v11] : memref<201326592xf32>
      %v13 = arith.mulf %v12, %v12 : f32
      %v14 = arith.mulf %v13, %v12 : f32
      %v15 = arith.mulf %v14, %v10 : f32
      memref.store %v15, %v4[%v11] : memref<201326592xf32>
    }
    return
  }
}
""",
    'c2c64727b5a13110755f032160666739cb06af009b1030b02131cf7dae6d79cd': """\
module {
  func.func @s22_archived_elementwise_in21(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<201326592xf32>, %v8: memref<201326592xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 0x3D372713 : f32
    %v15 = arith.constant 0 : index
    %v16 = arith.constant 1 : index
    scf.for %v17 = %v15 to %v9 step %v16 {
      %v18 = memref.load %v6[%v17] : memref<201326592xf32>
      %v19 = memref.load %v0[%v17] : memref<201326592xf32>
      %v20 = arith.mulf %v19, %v19 : f32
      %v21 = arith.mulf %v20, %v19 : f32
      %v22 = arith.mulf %v21, %v14 : f32
      %v23 = arith.addf %v18, %v22 : f32
      memref.store %v23, %v8[%v17] : memref<201326592xf32>
    }
    return
  }
}
""",
    '9767d95a47ac03aa4b4b0ef7ea4d88efd6a259d0edee44bd8b64da38a1e13525': """\
module {
  func.func @s23_archived_elementwise_in22(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<201326592xf32>, %v8: memref<201326592xf32>, %v9: index, %v10: memref<201326592xf32>, %v11: memref<201326592xf32>, %v12: index) {
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 0 : index
    %v16 = arith.constant 1 : index
    %v17 = arith.constant 0x3D372713 : f32
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 0x3F4C422A : f32
    scf.for %v23 = %v20 to %v12 step %v21 {
      %v24 = memref.load %v6[%v23] : memref<201326592xf32>
      %v25 = memref.load %v0[%v23] : memref<201326592xf32>
      %v26 = arith.mulf %v25, %v25 : f32
      %v27 = arith.mulf %v26, %v25 : f32
      %v28 = arith.mulf %v27, %v17 : f32
      %v29 = arith.addf %v24, %v28 : f32
      %v30 = arith.mulf %v29, %v22 : f32
      memref.store %v30, %v11[%v23] : memref<201326592xf32>
    }
    return
  }
}
""",
    '8a6957362336489d01dbabc22f26b92019203bb3557e11c9b0002ef20df9e91d': """\
module {
  func.func @s24_archived_elementwise_in23(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<201326592xf32>, %v8: memref<201326592xf32>, %v9: index, %v10: memref<201326592xf32>, %v11: memref<201326592xf32>, %v12: index, %v13: memref<201326592xf32>, %v14: memref<201326592xf32>, %v15: index) {
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0 : index
    %v19 = arith.constant 1 : index
    %v20 = arith.constant 0x3D372713 : f32
    %v21 = arith.constant 0 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 0 : index
    %v24 = arith.constant 1 : index
    %v25 = arith.constant 0x3F4C422A : f32
    %v26 = arith.constant 0 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 0x00000000 : f32
    %v29 = arith.constant 0x3F800000 : f32
    %v30 = arith.constant 0x40000000 : f32
    %v31 = arith.constant 0xC0000000 : f32
    %v32 = arith.constant 0xBF800000 : f32
    scf.for %v33 = %v26 to %v15 step %v27 {
      %v34 = memref.load %v6[%v33] : memref<201326592xf32>
      %v35 = memref.load %v0[%v33] : memref<201326592xf32>
      %v36 = arith.mulf %v35, %v35 : f32
      %v37 = arith.mulf %v36, %v35 : f32
      %v38 = arith.mulf %v37, %v20 : f32
      %v39 = arith.addf %v34, %v38 : f32
      %v40 = arith.mulf %v39, %v25 : f32
      %v41 = arith.cmpf ogt, %v28, %v40 : f32
      %v42 = arith.mulf %v40, %v30 : f32
      %v43 = arith.mulf %v40, %v31 : f32
      %v44 = arith.select %v41, %v42, %v43 : f32
      %v45 = math.exp %v44 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v46 = arith.subf %v29, %v45 : f32
      %v47 = arith.addf %v29, %v45 : f32
      %v48 = arith.divf %v46, %v47 : f32
      %v49 = arith.mulf %v48, %v32 : f32
      %v50 = arith.select %v41, %v49, %v48 : f32
      memref.store %v50, %v14[%v33] : memref<201326592xf32>
    }
    return
  }
}
""",
    'dd38250e8273c40fdd1597116553b05775ab9513043b5162b61d993b3497f0ca': """\
module {
  func.func @s25_archived_elementwise_in24(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<201326592xf32>, %v8: memref<201326592xf32>, %v9: index, %v10: memref<201326592xf32>, %v11: memref<201326592xf32>, %v12: index, %v13: memref<201326592xf32>, %v14: memref<201326592xf32>, %v15: index, %v16: memref<201326592xf32>, %v17: memref<201326592xf32>, %v18: index) {
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 0 : index
    %v22 = arith.constant 1 : index
    %v23 = arith.constant 0x3D372713 : f32
    %v24 = arith.constant 0 : index
    %v25 = arith.constant 1 : index
    %v26 = arith.constant 0 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 0x3F4C422A : f32
    %v29 = arith.constant 0 : index
    %v30 = arith.constant 1 : index
    %v31 = arith.constant 0x00000000 : f32
    %v32 = arith.constant 0x3F800000 : f32
    %v33 = arith.constant 0x40000000 : f32
    %v34 = arith.constant 0xC0000000 : f32
    %v35 = arith.constant 0xBF800000 : f32
    %v36 = arith.constant 0 : index
    %v37 = arith.constant 1 : index
    %v38 = arith.constant 0x3F800000 : f32
    scf.for %v39 = %v36 to %v18 step %v37 {
      %v40 = memref.load %v6[%v39] : memref<201326592xf32>
      %v41 = memref.load %v0[%v39] : memref<201326592xf32>
      %v42 = arith.mulf %v41, %v41 : f32
      %v43 = arith.mulf %v42, %v41 : f32
      %v44 = arith.mulf %v43, %v23 : f32
      %v45 = arith.addf %v40, %v44 : f32
      %v46 = arith.mulf %v45, %v28 : f32
      %v47 = arith.cmpf ogt, %v31, %v46 : f32
      %v48 = arith.mulf %v46, %v33 : f32
      %v49 = arith.mulf %v46, %v34 : f32
      %v50 = arith.select %v47, %v48, %v49 : f32
      %v51 = math.exp %v50 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v52 = arith.subf %v32, %v51 : f32
      %v53 = arith.addf %v32, %v51 : f32
      %v54 = arith.divf %v52, %v53 : f32
      %v55 = arith.mulf %v54, %v35 : f32
      %v56 = arith.select %v47, %v55, %v54 : f32
      %v57 = arith.addf %v56, %v38 : f32
      memref.store %v57, %v17[%v39] : memref<201326592xf32>
    }
    return
  }
}
""",
    'aed7e2a1ed0365dc0b53aab5cb4b5d62ae85a3cfe866e589557fd0489ca83d9e': """\
module {
  func.func @s26_archived_elementwise_in19_in25(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<201326592xf32>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<201326592xf32>, %v8: memref<201326592xf32>, %v9: index, %v10: memref<201326592xf32>, %v11: memref<201326592xf32>, %v12: index, %v13: memref<201326592xf32>, %v14: memref<201326592xf32>, %v15: index, %v16: memref<201326592xf32>, %v17: memref<201326592xf32>, %v18: index, %v19: memref<201326592xf32>, %v20: memref<201326592xf32>, %v21: index, %v22: memref<201326592xf32>, %v23: memref<201326592xf32>, %v24: memref<201326592xf32>, %v25: index) {
    %v26 = arith.constant 0 : index
    %v27 = arith.constant 1 : index
    %v28 = arith.constant 0 : index
    %v29 = arith.constant 1 : index
    %v30 = arith.constant 0x3D372713 : f32
    %v31 = arith.constant 0 : index
    %v32 = arith.constant 1 : index
    %v33 = arith.constant 0 : index
    %v34 = arith.constant 1 : index
    %v35 = arith.constant 0x3F4C422A : f32
    %v36 = arith.constant 0 : index
    %v37 = arith.constant 1 : index
    %v38 = arith.constant 0x00000000 : f32
    %v39 = arith.constant 0x3F800000 : f32
    %v40 = arith.constant 0x40000000 : f32
    %v41 = arith.constant 0xC0000000 : f32
    %v42 = arith.constant 0xBF800000 : f32
    %v43 = arith.constant 0 : index
    %v44 = arith.constant 1 : index
    %v45 = arith.constant 0x3F800000 : f32
    %v46 = arith.constant 0 : index
    %v47 = arith.constant 1 : index
    %v48 = arith.constant 0x3F000000 : f32
    %v49 = arith.constant 0 : index
    %v50 = arith.constant 1 : index
    scf.for %v51 = %v49 to %v25 step %v50 {
      %v52 = memref.load %v19[%v51] : memref<201326592xf32>
      %v53 = arith.mulf %v52, %v48 : f32
      %v54 = memref.load %v6[%v51] : memref<201326592xf32>
      %v55 = memref.load %v0[%v51] : memref<201326592xf32>
      %v56 = arith.mulf %v55, %v55 : f32
      %v57 = arith.mulf %v56, %v55 : f32
      %v58 = arith.mulf %v57, %v30 : f32
      %v59 = arith.addf %v54, %v58 : f32
      %v60 = arith.mulf %v59, %v35 : f32
      %v61 = arith.cmpf ogt, %v38, %v60 : f32
      %v62 = arith.mulf %v60, %v40 : f32
      %v63 = arith.mulf %v60, %v41 : f32
      %v64 = arith.select %v61, %v62, %v63 : f32
      %v65 = math.exp %v64 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %v66 = arith.subf %v39, %v65 : f32
      %v67 = arith.addf %v39, %v65 : f32
      %v68 = arith.divf %v66, %v67 : f32
      %v69 = arith.mulf %v68, %v42 : f32
      %v70 = arith.select %v61, %v69, %v68 : f32
      %v71 = arith.addf %v70, %v45 : f32
      %v72 = arith.mulf %v53, %v71 : f32
      memref.store %v72, %v24[%v51] : memref<201326592xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.reorder('s6_archived_elementwise', 's7_archived_elementwise')
    session = session.fuse(['s6_archived_elementwise', 's8_archived_elementwise'], via='same_index', name='s8_archived_elementwise_in6', mode='drop', candidate=CANDIDATES['5dc545a8baf2b49ce0cbc7d63f652dfcad8445fa63a2ef592484fd0333ef9e70'])
    session = session.fuse(['s7_archived_elementwise', 's8_archived_elementwise_in6'], via='same_index', name='s8_archived_elementwise_in6_in7', mode='drop', candidate=CANDIDATES['9faf388247bbf5c1f7a89d701ed830f1942e51bd36103f249f03bc945b24ca76'])
    session = session.lower('s8_archived_elementwise_in6_in7', 'loop.parallelize', at=[15], integers=[65535, 256])
    session = session.reorder('s19_archived_elementwise', 's20_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's21_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's22_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's23_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's24_archived_elementwise')
    session = session.reorder('s19_archived_elementwise', 's25_archived_elementwise')
    session = session.fuse(['s19_archived_elementwise', 's26_archived_elementwise'], via='same_index', name='s26_archived_elementwise_in19', mode='drop', candidate=CANDIDATES['89832678ab8304e9492731605346165e54f6c1b1ea759345fea8d75d809cc09c'])
    session = session.fuse(['s20_archived_elementwise', 's21_archived_elementwise'], via='same_index', name='s21_archived_elementwise_in20', mode='drop', candidate=CANDIDATES['226af36f0b1636086590bd4b48fa10e485e010e49f78af051edbd652ad40124d'])
    session = session.fuse(['s21_archived_elementwise_in20', 's22_archived_elementwise'], via='same_index', name='s22_archived_elementwise_in21', mode='drop', candidate=CANDIDATES['c2c64727b5a13110755f032160666739cb06af009b1030b02131cf7dae6d79cd'])
    session = session.fuse(['s22_archived_elementwise_in21', 's23_archived_elementwise'], via='same_index', name='s23_archived_elementwise_in22', mode='drop', candidate=CANDIDATES['9767d95a47ac03aa4b4b0ef7ea4d88efd6a259d0edee44bd8b64da38a1e13525'])
    session = session.fuse(['s23_archived_elementwise_in22', 's24_archived_elementwise'], via='same_index', name='s24_archived_elementwise_in23', mode='drop', candidate=CANDIDATES['8a6957362336489d01dbabc22f26b92019203bb3557e11c9b0002ef20df9e91d'])
    session = session.fuse(['s24_archived_elementwise_in23', 's25_archived_elementwise'], via='same_index', name='s25_archived_elementwise_in24', mode='drop', candidate=CANDIDATES['dd38250e8273c40fdd1597116553b05775ab9513043b5162b61d993b3497f0ca'])
    session = session.fuse(['s25_archived_elementwise_in24', 's26_archived_elementwise_in19'], via='same_index', name='s26_archived_elementwise_in19_in25', mode='drop', candidate=CANDIDATES['aed7e2a1ed0365dc0b53aab5cb4b5d62ae85a3cfe866e589557fd0489ca83d9e'])
    session = session.lower('s26_archived_elementwise_in19_in25', 'loop.parallelize', at=[25], integers=[65535, 256])
    session = session.lower('s26_archived_elementwise_in19_in25', 'loop.vectorize', at=[32], integers=[4])
    session = session.lower('s0_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s2_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s3_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s4_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 1024])
    session = session.lower('s5_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 8, 32, 64, 4, 2])
    session = session.lower('s9_archived_softmax_row', 'loop.warp_row_softmax', at=[], integers=[32, 8], strings=['single'])
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s12_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 48, 8, 32, 48, 8, 1])
    session = session.lower('s13_archived_elementwise', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s14_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s15_archived_elementwise', 'loop.parallelize', at=[2], integers=[49152, 1024])
    session = session.lower('s16_archived_layernorm_row', 'loop.warp_row_layernorm', at=[], integers=[32, 2])
    session = session.lower('s18_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s27_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s28_archived_elementwise', 'loop.parallelize', at=[2], integers=[49152, 1024])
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
