"""KCert pass schedule for l3_model_50 (a100@v0, model_50_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    'cebc42f61724b87417e9c93d3f93380bc76b7d6aee5ec366b9aea2d4f0483f3d': """\
module {
  func.func @s6_archived_elementwise_in4(%v0: memref<1048576xf32>, %v1: memref<1048576xi8>, %v2: index, %v3: memref<201326592xf32>, %v4: memref<1048576xi8>, %v5: memref<201326592xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x00000000 : f32
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 1 : index
    %v13 = arith.constant 1024 : index
    %v14 = arith.constant 0xFF800000 : f32
    %v15 = arith.constant 0 : i8
    scf.for %v16 = %v10 to %v6 step %v11 {
      %v17 = memref.load %v3[%v16] : memref<201326592xf32>
      %v18 = arith.addi %v16, %v10 : index
      %v19 = arith.remui %v18, %v13 : index
      %v20 = arith.muli %v19, %v12 : index
      %v21 = arith.divui %v16, %v13 : index
      %v22 = arith.remui %v21, %v13 : index
      %v23 = arith.muli %v22, %v13 : index
      %v24 = arith.addi %v20, %v23 : index
      %v25 = memref.load %v0[%v24] : memref<1048576xf32>
      %v26 = arith.cmpf ole, %v25, %v9 : f32
      %v27 = arith.cmpf ole, %v9, %v25 : f32
      %v28 = arith.andi %v26, %v27 : i1
      %v29 = arith.extui %v28 : i1 to i8
      %v30 = arith.cmpi ne, %v29, %v15 : i8
      %v31 = arith.select %v30, %v14, %v17 : f32
      memref.store %v31, %v5[%v16] : memref<201326592xf32>
    }
    return
  }
}
""",
    '15323fb94a59ffcbdf7eeb89575e49d244c91fe147683f1a9842af6db7d3605f': """\
module {
  func.func @s6_archived_elementwise_in4_in5(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<1048576xf32>, %v4: memref<1048576xi8>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<1048576xi8>, %v8: memref<201326592xf32>, %v9: index) {
    %v10 = arith.constant 0 : index
    %v11 = arith.constant 1 : index
    %v12 = arith.constant 0x3E000000 : f32
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 0x00000000 : f32
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 1 : index
    %v19 = arith.constant 1024 : index
    %v20 = arith.constant 0xFF800000 : f32
    %v21 = arith.constant 0 : i8
    scf.for %v22 = %v16 to %v9 step %v17 {
      %v23 = memref.load %v0[%v22] : memref<201326592xf32>
      %v24 = arith.mulf %v23, %v12 : f32
      %v25 = arith.addi %v22, %v16 : index
      %v26 = arith.remui %v25, %v19 : index
      %v27 = arith.muli %v26, %v18 : index
      %v28 = arith.divui %v22, %v19 : index
      %v29 = arith.remui %v28, %v19 : index
      %v30 = arith.muli %v29, %v19 : index
      %v31 = arith.addi %v27, %v30 : index
      %v32 = memref.load %v3[%v31] : memref<1048576xf32>
      %v33 = arith.cmpf ole, %v32, %v15 : f32
      %v34 = arith.cmpf ole, %v15, %v32 : f32
      %v35 = arith.andi %v33, %v34 : i1
      %v36 = arith.extui %v35 : i1 to i8
      %v37 = arith.cmpi ne, %v36, %v21 : i8
      %v38 = arith.select %v37, %v20, %v24 : f32
      memref.store %v38, %v8[%v22] : memref<201326592xf32>
    }
    return
  }
}
""",
    '67b4f18320d04927a08eb13e15cc610ca0b65eba2a2cf60bcdb34f4ebce6d1f2': """\
module {
  func.func @s7_archived_elementwise_in6(%v0: memref<201326592xf32>, %v1: memref<201326592xf32>, %v2: index, %v3: memref<1048576xf32>, %v4: memref<1048576xi8>, %v5: index, %v6: memref<201326592xf32>, %v7: memref<1048576xi8>, %v8: memref<201326592xf32>, %v9: index, %v10: memref<201326592xf32>, %v11: memref<201326592xf32>, %v12: index) {
    %v13 = arith.constant 0 : index
    %v14 = arith.constant 1 : index
    %v15 = arith.constant 0x3E000000 : f32
    %v16 = arith.constant 0 : index
    %v17 = arith.constant 1 : index
    %v18 = arith.constant 0x00000000 : f32
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 1 : index
    %v22 = arith.constant 1024 : index
    %v23 = arith.constant 0xFF800000 : f32
    %v24 = arith.constant 0 : i8
    %v25 = arith.constant 0 : index
    %v26 = arith.constant 1 : index
    %v27 = arith.constant 0x00000000 : f32
    scf.for %v28 = %v25 to %v12 step %v26 {
      %v29 = memref.load %v0[%v28] : memref<201326592xf32>
      %v30 = arith.mulf %v29, %v15 : f32
      %v31 = arith.addi %v28, %v19 : index
      %v32 = arith.remui %v31, %v22 : index
      %v33 = arith.muli %v32, %v21 : index
      %v34 = arith.divui %v28, %v22 : index
      %v35 = arith.remui %v34, %v22 : index
      %v36 = arith.muli %v35, %v22 : index
      %v37 = arith.addi %v33, %v36 : index
      %v38 = memref.load %v3[%v37] : memref<1048576xf32>
      %v39 = arith.cmpf ole, %v38, %v18 : f32
      %v40 = arith.cmpf ole, %v18, %v38 : f32
      %v41 = arith.andi %v39, %v40 : i1
      %v42 = arith.extui %v41 : i1 to i8
      %v43 = arith.cmpi ne, %v42, %v24 : i8
      %v44 = arith.select %v43, %v23, %v30 : f32
      %v45 = arith.cmpf ole, %v44, %v27 : f32
      %v46 = arith.select %v45, %v27, %v44 : f32
      memref.store %v46, %v11[%v28] : memref<201326592xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.reorder('s4_archived_elementwise', 's5_archived_elementwise')
    session = session.fuse(['s4_archived_elementwise', 's6_archived_elementwise'], via='same_index', name='s6_archived_elementwise_in4', mode='drop', candidate=CANDIDATES['cebc42f61724b87417e9c93d3f93380bc76b7d6aee5ec366b9aea2d4f0483f3d'])
    session = session.fuse(['s5_archived_elementwise', 's6_archived_elementwise_in4'], via='same_index', name='s6_archived_elementwise_in4_in5', mode='drop', candidate=CANDIDATES['15323fb94a59ffcbdf7eeb89575e49d244c91fe147683f1a9842af6db7d3605f'])
    session = session.fuse(['s6_archived_elementwise_in4_in5', 's7_archived_elementwise'], via='same_index', name='s7_archived_elementwise_in6', mode='drop', candidate=CANDIDATES['67b4f18320d04927a08eb13e15cc610ca0b65eba2a2cf60bcdb34f4ebce6d1f2'])
    session = session.lower('s7_archived_elementwise_in6', 'loop.parallelize', at=[15], integers=[65535, 256])
    session = session.lower('s0_archived_gemm_splitk', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[11], integers=[49152, 256])
    session = session.lower('s1_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s2_archived_elementwise', 'loop.parallelize', at=[11], integers=[49152, 256])
    session = session.lower('s2_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower('s3_archived_bmm_single', 'contraction.tf32_mma_gemm', at=[], integers=[12288], policy='a100-tf32-mma/v1')
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 256])
    session = session.lower('s8_archived_elementwise', 'loop.vectorize', at=[18], integers=[4])
    session = session.lower(['s9_archived_bmm_tf32_sub'], 'contraction.tf32_mma_bmm', names=['s9_archived_bmm_tf32_sub'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s10_archived_elementwise', 'loop.parallelize', at=[10], integers=[1728, 128])
    session = session.lower('s10_archived_elementwise', 'loop.vectorize', at=[17], integers=[4])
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
