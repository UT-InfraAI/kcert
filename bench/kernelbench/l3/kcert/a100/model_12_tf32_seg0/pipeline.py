"""KCert pass schedule for l3_model_12 (a100@v0, model_12_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')

CANDIDATES: dict[str, str] = {
    'd9fbbe5d78e1d0fa5abe01bef9ac1d9eda6ccf722e2311d5910a2327ba1e0eb2': """\
module {
  func.func @s0_convolution_1(%v0: memref<32112640xf32>, %v1: memref<64xf32>, %v2: index, %v3: memref<32112640xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 50176 : index
    %v8 = arith.constant 64 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<32112640xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<64xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<32112640xf32>
    }
    return
  }
}
""",
    '02f7c6218e136203b8b2c0346714ca662d50845eb21caae7099f15f6f0c27b12': """\
module {
  func.func @s2_convolution_1(%v0: memref<32112640xf32>, %v1: memref<64xf32>, %v2: index, %v3: memref<32112640xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 50176 : index
    %v8 = arith.constant 64 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<32112640xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<64xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<32112640xf32>
    }
    return
  }
}
""",
    '26cd5ad64303f4bc63caf17faeae5ad7768c9f94a979116599ea53aade07b07a': """\
module {
  func.func @s5_convolution_1(%v0: memref<16056320xf32>, %v1: memref<128xf32>, %v2: index, %v3: memref<16056320xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 12544 : index
    %v8 = arith.constant 128 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<16056320xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<128xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<16056320xf32>
    }
    return
  }
}
""",
    'ccc3a96391eeab629610b3e2cfc0d3d47d33e59172a49b8fe34edeaec6bd87bb': """\
module {
  func.func @s7_convolution_1(%v0: memref<16056320xf32>, %v1: memref<128xf32>, %v2: index, %v3: memref<16056320xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 12544 : index
    %v8 = arith.constant 128 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<16056320xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<128xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<16056320xf32>
    }
    return
  }
}
""",
    'a6204b49589f93eaada2296f6e547965022de3f336bceecddf72db76f032f944': """\
module {
  func.func @s10_convolution_9(%v0: memref<8028160xf32>, %v1: memref<256xf32>, %v2: index, %v3: memref<8028160xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 3136 : index
    %v8 = arith.constant 256 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<8028160xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<256xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<8028160xf32>
    }
    return
  }
}
""",
    '0a6a5128648be5f73deb30d0739c5c39145795ee56c834fa83bc62bd423c19e1': """\
module {
  func.func @s12_convolution_9(%v0: memref<8028160xf32>, %v1: memref<256xf32>, %v2: index, %v3: memref<8028160xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 3136 : index
    %v8 = arith.constant 256 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<8028160xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<256xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<8028160xf32>
    }
    return
  }
}
""",
    '1939c5b99f57c7d041943b311ca0d184a7333ea76c10c49e17ed58588a77e41d': """\
module {
  func.func @s14_convolution_9(%v0: memref<8028160xf32>, %v1: memref<256xf32>, %v2: index, %v3: memref<8028160xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 3136 : index
    %v8 = arith.constant 256 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<8028160xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<256xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<8028160xf32>
    }
    return
  }
}
""",
    '3ccccc5298fd5488de96010834fb6b9bab0d29b75ccd45fd897c5c5fffa9cb85': """\
module {
  func.func @s16_convolution_9(%v0: memref<8028160xf32>, %v1: memref<256xf32>, %v2: index, %v3: memref<8028160xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 3136 : index
    %v8 = arith.constant 256 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<8028160xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<256xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<8028160xf32>
    }
    return
  }
}
""",
    '04bb42efc2cba0ae9fc2bb95d56b58e982c06e4650b2fabfb375d1f1d2c07ef2': """\
module {
  func.func @s19_convolution_9(%v0: memref<4014080xf32>, %v1: memref<512xf32>, %v2: index, %v3: memref<4014080xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 784 : index
    %v8 = arith.constant 512 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<4014080xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<512xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<4014080xf32>
    }
    return
  }
}
""",
    '2a4e81cb69e64c9a8fc10748a60b34a17649a699ff3ee5fbe9b2a5870f960900': """\
module {
  func.func @s21_convolution_9(%v0: memref<4014080xf32>, %v1: memref<512xf32>, %v2: index, %v3: memref<4014080xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 784 : index
    %v8 = arith.constant 512 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<4014080xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<512xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<4014080xf32>
    }
    return
  }
}
""",
    '86f8af816d3394f4850fa826ee7851b3d0ea80c86bef04bf25346e4631702033': """\
module {
  func.func @s23_convolution_9(%v0: memref<4014080xf32>, %v1: memref<512xf32>, %v2: index, %v3: memref<4014080xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 784 : index
    %v8 = arith.constant 512 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<4014080xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<512xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<4014080xf32>
    }
    return
  }
}
""",
    '6a367154fdc77bed874755b1f9bc662bb594312fe4ef6f6821c6cc3661a9540c': """\
module {
  func.func @s25_convolution_9(%v0: memref<4014080xf32>, %v1: memref<512xf32>, %v2: index, %v3: memref<4014080xf32>, %v4: index) {
    %v5 = arith.constant 0 : index
    %v6 = arith.constant 1 : index
    %v7 = arith.constant 784 : index
    %v8 = arith.constant 512 : index
    %v9 = arith.constant 0 : index
    %v10 = arith.constant 1 : index
    %v11 = arith.constant 0x00000000 : f32
    scf.for %v12 = %v5 to %v2 step %v6 {
      %v13 = memref.load %v0[%v12] : memref<4014080xf32>
      %v14 = arith.divui %v12, %v7 : index
      %v15 = arith.remui %v14, %v8 : index
      %v16 = memref.load %v1[%v15] : memref<512xf32>
      %v17 = arith.addf %v13, %v16 : f32
      %v18 = arith.cmpf ole, %v17, %v11 : f32
      %v19 = arith.select %v18, %v11, %v17 : f32
      memref.store %v19, %v0[%v12] : memref<4014080xf32>
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s0_convolution_1', 's0_convolution_2'], via='same_index', name='s0_convolution_1', mode='inplace', candidate=CANDIDATES['d9fbbe5d78e1d0fa5abe01bef9ac1d9eda6ccf722e2311d5910a2327ba1e0eb2'])
    session = session.lower('s0_convolution_1', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.fuse(['s2_convolution_1', 's2_convolution_2'], via='same_index', name='s2_convolution_1', mode='inplace', candidate=CANDIDATES['02f7c6218e136203b8b2c0346714ca662d50845eb21caae7099f15f6f0c27b12'])
    session = session.lower('s2_convolution_1', 'loop.parallelize', at=[7], integers=[65535, 128])
    session = session.fuse(['s5_convolution_1', 's5_convolution_2'], via='same_index', name='s5_convolution_1', mode='inplace', candidate=CANDIDATES['26cd5ad64303f4bc63caf17faeae5ad7768c9f94a979116599ea53aade07b07a'])
    session = session.lower('s5_convolution_1', 'loop.parallelize', at=[7], integers=[62720, 256])
    session = session.fuse(['s7_convolution_1', 's7_convolution_2'], via='same_index', name='s7_convolution_1', mode='inplace', candidate=CANDIDATES['ccc3a96391eeab629610b3e2cfc0d3d47d33e59172a49b8fe34edeaec6bd87bb'])
    session = session.lower('s7_convolution_1', 'loop.parallelize', at=[7], integers=[62720, 256])
    session = session.fuse(['s10_convolution_9', 's10_convolution_10'], via='same_index', name='s10_convolution_9', mode='inplace', candidate=CANDIDATES['a6204b49589f93eaada2296f6e547965022de3f336bceecddf72db76f032f944'])
    session = session.lower('s10_convolution_9', 'loop.parallelize', at=[7], integers=[31360, 256])
    session = session.fuse(['s12_convolution_9', 's12_convolution_10'], via='same_index', name='s12_convolution_9', mode='inplace', candidate=CANDIDATES['0a6a5128648be5f73deb30d0739c5c39145795ee56c834fa83bc62bd423c19e1'])
    session = session.lower('s12_convolution_9', 'loop.parallelize', at=[7], integers=[31360, 256])
    session = session.fuse(['s14_convolution_9', 's14_convolution_10'], via='same_index', name='s14_convolution_9', mode='inplace', candidate=CANDIDATES['1939c5b99f57c7d041943b311ca0d184a7333ea76c10c49e17ed58588a77e41d'])
    session = session.lower('s14_convolution_9', 'loop.parallelize', at=[7], integers=[31360, 256])
    session = session.fuse(['s16_convolution_9', 's16_convolution_10'], via='same_index', name='s16_convolution_9', mode='inplace', candidate=CANDIDATES['3ccccc5298fd5488de96010834fb6b9bab0d29b75ccd45fd897c5c5fffa9cb85'])
    session = session.lower('s16_convolution_9', 'loop.parallelize', at=[7], integers=[31360, 256])
    session = session.fuse(['s19_convolution_9', 's19_convolution_10'], via='same_index', name='s19_convolution_9', mode='inplace', candidate=CANDIDATES['04bb42efc2cba0ae9fc2bb95d56b58e982c06e4650b2fabfb375d1f1d2c07ef2'])
    session = session.lower('s19_convolution_9', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.fuse(['s21_convolution_9', 's21_convolution_10'], via='same_index', name='s21_convolution_9', mode='inplace', candidate=CANDIDATES['2a4e81cb69e64c9a8fc10748a60b34a17649a699ff3ee5fbe9b2a5870f960900'])
    session = session.lower('s21_convolution_9', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.fuse(['s23_convolution_9', 's23_convolution_10'], via='same_index', name='s23_convolution_9', mode='inplace', candidate=CANDIDATES['86f8af816d3394f4850fa826ee7851b3d0ea80c86bef04bf25346e4631702033'])
    session = session.lower('s23_convolution_9', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.fuse(['s25_convolution_9', 's25_convolution_10'], via='same_index', name='s25_convolution_9', mode='inplace', candidate=CANDIDATES['6a367154fdc77bed874755b1f9bc662bb594312fe4ef6f6821c6cc3661a9540c'])
    session = session.lower('s25_convolution_9', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.lower('s0_convolution_0', 'contraction.tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s2_convolution_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s4_max_pool2d_with_indices', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s4_max_pool2d_with_indices', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s4_max_pool2d_with_indices', 'loop.map_output_folds_tiled', at=[16], integers=[640, 256, 49], strings=['static_launch'])
    session = session.lower('s5_convolution_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s7_convolution_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s9_max_pool2d_with_indices', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s9_max_pool2d_with_indices', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s9_max_pool2d_with_indices', 'loop.map_output_folds_tiled', at=[16], integers=[630, 256, 13], strings=['static_launch'])
    session = session.lower('s10_convolution_0', 'loop.parallelize', at=[267], integers=[62, 256])
    session = session.lower('s10_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s10_convolution_2', 'loop.parallelize', at=[68], integers=[1, 256])
    session = session.lower('s10_convolution_3', 'loop.parallelize', at=[9], integers=[15681, 256])
    session = session.lower('s10_convolution_4', 'loop.parallelize', at=[267], integers=[5, 256])
    session = session.lower('s10_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s10_convolution_6', 'loop.parallelize', at=[11], integers=[1, 256])
    session = session.lower('s10_convolution_7', 'loop.parallelize', at=[9], integers=[1153, 256])
    session = session.lower('s10_convolution_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s12_convolution_0', 'loop.parallelize', at=[267], integers=[123, 256])
    session = session.lower('s12_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s12_convolution_2', 'loop.parallelize', at=[129], integers=[1, 256])
    session = session.lower('s12_convolution_3', 'loop.parallelize', at=[9], integers=[31361, 256])
    session = session.lower('s12_convolution_4', 'loop.parallelize', at=[267], integers=[9, 256])
    session = session.lower('s12_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s12_convolution_6', 'loop.parallelize', at=[15], integers=[1, 256])
    session = session.lower('s12_convolution_7', 'loop.parallelize', at=[9], integers=[2305, 256])
    session = session.lower('s12_convolution_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s14_convolution_0', 'loop.parallelize', at=[267], integers=[123, 256])
    session = session.lower('s14_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s14_convolution_2', 'loop.parallelize', at=[129], integers=[1, 256])
    session = session.lower('s14_convolution_3', 'loop.parallelize', at=[9], integers=[31361, 256])
    session = session.lower('s14_convolution_4', 'loop.parallelize', at=[267], integers=[9, 256])
    session = session.lower('s14_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s14_convolution_6', 'loop.parallelize', at=[15], integers=[1, 256])
    session = session.lower('s14_convolution_7', 'loop.parallelize', at=[9], integers=[2305, 256])
    session = session.lower('s14_convolution_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s16_convolution_0', 'loop.parallelize', at=[267], integers=[123, 256])
    session = session.lower('s16_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s16_convolution_2', 'loop.parallelize', at=[129], integers=[1, 256])
    session = session.lower('s16_convolution_3', 'loop.parallelize', at=[9], integers=[31361, 256])
    session = session.lower('s16_convolution_4', 'loop.parallelize', at=[267], integers=[9, 256])
    session = session.lower('s16_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s16_convolution_6', 'loop.parallelize', at=[15], integers=[1, 256])
    session = session.lower('s16_convolution_7', 'loop.parallelize', at=[9], integers=[2305, 256])
    session = session.lower('s16_convolution_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s18_max_pool2d_with_indices', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s18_max_pool2d_with_indices', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s18_max_pool2d_with_indices', 'loop.map_output_folds_tiled', at=[16], integers=[2048, 512, 2], strings=['static_launch'])
    session = session.lower('s19_convolution_0', 'loop.parallelize', at=[267], integers=[31, 256])
    session = session.lower('s19_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s19_convolution_2', 'loop.parallelize', at=[37], integers=[1, 256])
    session = session.lower('s19_convolution_3', 'loop.parallelize', at=[9], integers=[7841, 256])
    session = session.lower('s19_convolution_4', 'loop.parallelize', at=[267], integers=[18, 256])
    session = session.lower('s19_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s19_convolution_6', 'loop.parallelize', at=[24], integers=[1, 256])
    session = session.lower('s19_convolution_7', 'loop.parallelize', at=[9], integers=[4609, 256])
    session = session.lower('s19_convolution_8', 'contraction.tf32_window_prerounded', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s21_convolution_0', 'loop.parallelize', at=[267], integers=[62, 256])
    session = session.lower('s21_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s21_convolution_2', 'loop.parallelize', at=[68], integers=[1, 256])
    session = session.lower('s21_convolution_3', 'loop.parallelize', at=[9], integers=[15681, 256])
    session = session.lower('s21_convolution_4', 'loop.parallelize', at=[267], integers=[36, 256])
    session = session.lower('s21_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s21_convolution_6', 'loop.parallelize', at=[42], integers=[1, 256])
    session = session.lower('s21_convolution_7', 'loop.parallelize', at=[9], integers=[9217, 256])
    session = session.lower('s21_convolution_8', 'contraction.tf32_window_prerounded_periodic', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s23_convolution_0', 'loop.parallelize', at=[267], integers=[62, 256])
    session = session.lower('s23_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s23_convolution_2', 'loop.parallelize', at=[68], integers=[1, 256])
    session = session.lower('s23_convolution_3', 'loop.parallelize', at=[9], integers=[15681, 256])
    session = session.lower('s23_convolution_4', 'loop.parallelize', at=[267], integers=[36, 256])
    session = session.lower('s23_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s23_convolution_6', 'loop.parallelize', at=[42], integers=[1, 256])
    session = session.lower('s23_convolution_7', 'loop.parallelize', at=[9], integers=[9217, 256])
    session = session.lower('s23_convolution_8', 'contraction.tf32_window_prerounded_periodic', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s25_convolution_0', 'loop.parallelize', at=[267], integers=[62, 256])
    session = session.lower('s25_convolution_1', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s25_convolution_2', 'loop.parallelize', at=[68], integers=[1, 256])
    session = session.lower('s25_convolution_3', 'loop.parallelize', at=[9], integers=[15681, 256])
    session = session.lower('s25_convolution_4', 'loop.parallelize', at=[267], integers=[36, 256])
    session = session.lower('s25_convolution_5', 'loop.parallelize', at=[262], integers=[1, 256])
    session = session.lower('s25_convolution_6', 'loop.parallelize', at=[42], integers=[1, 256])
    session = session.lower('s25_convolution_7', 'loop.parallelize', at=[9], integers=[9217, 256])
    session = session.lower('s25_convolution_8', 'contraction.tf32_window_prerounded_periodic', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s27_max_pool2d_with_indices', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s27_max_pool2d_with_indices', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s27_max_pool2d_with_indices', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s27_max_pool2d_with_indices', 'loop.map_output_folds', at=[16], integers=[5120, 256])
    session = session.lower('s28_convolution_0', 'loop.parallelize', at=[13], integers=[18432, 512])
    session = session.lower('s28_convolution_1', 'contraction.tf32_mma_gemm', at=[], integers=[128], policy='a100-tf32-mma/v1')
    session = session.lower('s28_convolution_2', 'loop.map_output_folds', at=[7], integers=[1960, 512])
    session = session.lower('s30_convolution_0', 'loop.parallelize', at=[13], integers=[18432, 512])
    session = session.lower('s30_convolution_1', 'contraction.tf32_mma_gemm', at=[], integers=[128], policy='a100-tf32-mma/v1')
    session = session.lower('s30_convolution_2', 'loop.map_output_folds', at=[7], integers=[1960, 512])
    session = session.lower('s32_convolution_0', 'loop.parallelize', at=[13], integers=[18432, 512])
    session = session.lower('s32_convolution_1', 'contraction.tf32_mma_gemm', at=[], integers=[128], policy='a100-tf32-mma/v1')
    session = session.lower('s32_convolution_2', 'loop.map_output_folds', at=[7], integers=[1960, 512])
    session = session.lower('s34_convolution_0', 'loop.parallelize', at=[13], integers=[18432, 512])
    session = session.lower('s34_convolution_1', 'contraction.tf32_mma_gemm', at=[], integers=[128], policy='a100-tf32-mma/v1')
    session = session.lower('s34_convolution_2', 'loop.map_output_folds', at=[7], integers=[1960, 512])
    session = session.lower('s36_max_pool2d_with_indices', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s36_max_pool2d_with_indices', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s36_max_pool2d_with_indices', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s36_max_pool2d_with_indices', 'loop.map_output_folds_tiled', at=[16], integers=[10, 768, 33], strings=['static_launch'])
    session = session.lower('s37_addmm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s37_addmm_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s39_addmm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s39_addmm_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s41_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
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
