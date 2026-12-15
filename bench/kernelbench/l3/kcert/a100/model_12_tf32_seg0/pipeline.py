"""KCert pass schedule for l3_model_12 (a100@v0, model_12_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact', 'tf32-rna/v1')

CANDIDATES: dict[str, str] = {
    'f29a7216db9a8148ea62d3eef7363d03b0a8d40ba6d6261988adac17d817234a': """\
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
    'ce7e97ea82041100b3f1ef5f2b16c7e2e4074e10a05e1511fa7cda344dcc31d6': """\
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
    '747216b7131558dd9a2f7109bec30f14a6ca20d25510468de053e3d936baf1a9': """\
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
    '01e43bdd2acc586941ad63c48e163e49338df8fd05428c3e7e2184306044d60f': """\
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
    '121e763fb3a4728d49afddd18a16c4883585374e8b7f0691e0c98d5c32989cba': """\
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
    'cd445d6a5a20d86e7214688fba19ec3640753567194c937b4bb5f7a3bb3f208b': """\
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
    'ff5ee7f3d65da3ce6fa6b54285ec20cb0cc403adcb52cc145606abd1bcbc10c6': """\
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
    'cf2683b84eb7b6dcfe3f3dda609df9fe2f2a82d9ccb9a64b4bc7a862b9ab7c86': """\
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
    '63af7547a684897fc39db3d5ecfb95e5651138460756195bd629a109186d6f85': """\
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
    'f0d68663355d4fc804a2a8d4d9fd79bcd9b76438825163390986c398319b1b9d': """\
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
    '7d5637eb6e1874f4c6ddd886435236eab35a6d956d54c1e3ab041d11cf553c91': """\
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
    '7fa19779c2a4612e621bd31edae71294b5dba4b7b911a4a0c997c2ee303a180a': """\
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
    session = session.fuse(['s0_convolution_1', 's0_convolution_2'], via='same_index', name='s0_convolution_1', mode='inplace', candidate=CANDIDATES['f29a7216db9a8148ea62d3eef7363d03b0a8d40ba6d6261988adac17d817234a'])
    session = session.lower('s0_convolution_1', 'loop.parallelize', at=[7], integers=[31360, 256])
    session = session.lower('s0_convolution_1', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s2_convolution_1', 's2_convolution_2'], via='same_index', name='s2_convolution_1', mode='inplace', candidate=CANDIDATES['ce7e97ea82041100b3f1ef5f2b16c7e2e4074e10a05e1511fa7cda344dcc31d6'])
    session = session.lower('s2_convolution_1', 'loop.parallelize', at=[7], integers=[62720, 128])
    session = session.lower('s2_convolution_1', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s5_convolution_1', 's5_convolution_2'], via='same_index', name='s5_convolution_1', mode='inplace', candidate=CANDIDATES['747216b7131558dd9a2f7109bec30f14a6ca20d25510468de053e3d936baf1a9'])
    session = session.lower('s5_convolution_1', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.lower('s5_convolution_1', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s7_convolution_1', 's7_convolution_2'], via='same_index', name='s7_convolution_1', mode='inplace', candidate=CANDIDATES['01e43bdd2acc586941ad63c48e163e49338df8fd05428c3e7e2184306044d60f'])
    session = session.lower('s7_convolution_1', 'loop.parallelize', at=[7], integers=[15680, 256])
    session = session.lower('s7_convolution_1', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s10_convolution_9', 's10_convolution_10'], via='same_index', name='s10_convolution_9', mode='inplace', candidate=CANDIDATES['121e763fb3a4728d49afddd18a16c4883585374e8b7f0691e0c98d5c32989cba'])
    session = session.lower('s10_convolution_9', 'loop.parallelize', at=[7], integers=[7840, 256])
    session = session.lower('s10_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s12_convolution_9', 's12_convolution_10'], via='same_index', name='s12_convolution_9', mode='inplace', candidate=CANDIDATES['cd445d6a5a20d86e7214688fba19ec3640753567194c937b4bb5f7a3bb3f208b'])
    session = session.lower('s12_convolution_9', 'loop.parallelize', at=[7], integers=[7840, 256])
    session = session.lower('s12_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s14_convolution_9', 's14_convolution_10'], via='same_index', name='s14_convolution_9', mode='inplace', candidate=CANDIDATES['ff5ee7f3d65da3ce6fa6b54285ec20cb0cc403adcb52cc145606abd1bcbc10c6'])
    session = session.lower('s14_convolution_9', 'loop.parallelize', at=[7], integers=[7840, 256])
    session = session.lower('s14_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s16_convolution_9', 's16_convolution_10'], via='same_index', name='s16_convolution_9', mode='inplace', candidate=CANDIDATES['cf2683b84eb7b6dcfe3f3dda609df9fe2f2a82d9ccb9a64b4bc7a862b9ab7c86'])
    session = session.lower('s16_convolution_9', 'loop.parallelize', at=[7], integers=[7840, 256])
    session = session.lower('s16_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s19_convolution_9', 's19_convolution_10'], via='same_index', name='s19_convolution_9', mode='inplace', candidate=CANDIDATES['63af7547a684897fc39db3d5ecfb95e5651138460756195bd629a109186d6f85'])
    session = session.lower('s19_convolution_9', 'loop.parallelize', at=[7], integers=[3920, 256])
    session = session.lower('s19_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s21_convolution_9', 's21_convolution_10'], via='same_index', name='s21_convolution_9', mode='inplace', candidate=CANDIDATES['f0d68663355d4fc804a2a8d4d9fd79bcd9b76438825163390986c398319b1b9d'])
    session = session.lower('s21_convolution_9', 'loop.parallelize', at=[7], integers=[3920, 256])
    session = session.lower('s21_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s23_convolution_9', 's23_convolution_10'], via='same_index', name='s23_convolution_9', mode='inplace', candidate=CANDIDATES['7d5637eb6e1874f4c6ddd886435236eab35a6d956d54c1e3ab041d11cf553c91'])
    session = session.lower('s23_convolution_9', 'loop.parallelize', at=[7], integers=[3920, 256])
    session = session.lower('s23_convolution_9', 'loop.vectorize', at=[14], integers=[4])
    session = session.fuse(['s25_convolution_9', 's25_convolution_10'], via='same_index', name='s25_convolution_9', mode='inplace', candidate=CANDIDATES['7fa19779c2a4612e621bd31edae71294b5dba4b7b911a4a0c997c2ee303a180a'])
    session = session.lower('s25_convolution_9', 'loop.parallelize', at=[7], integers=[3920, 256])
    session = session.lower('s25_convolution_9', 'loop.vectorize', at=[14], integers=[4])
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
    session = session.lower('s37_addmm_0', 'loop.parallelize', at=[7], integers=[392, 256])
    session = session.lower('s37_addmm_0', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower(['s37_addmm_1'], 'contraction.tf32_mma_bmm', names=['s37_addmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s37_addmm_2', 'loop.parallelize', at=[5], integers=[40, 256])
    session = session.lower('s37_addmm_2', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s39_addmm_0', 'loop.parallelize', at=[7], integers=[64, 256])
    session = session.lower('s39_addmm_0', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower(['s39_addmm_1'], 'contraction.tf32_mma_bmm', names=['s39_addmm_1'], policy='a100-tf32-mma/v1', version=1, **{'variant': 'premised', 'schedule': 'auto'})
    session = session.lower('s39_addmm_2', 'loop.parallelize', at=[5], integers=[40, 256])
    session = session.lower('s39_addmm_2', 'loop.vectorize', at=[12], integers=[4])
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
