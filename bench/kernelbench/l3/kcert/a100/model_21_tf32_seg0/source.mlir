module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s0: memref<75264xf32>, %s18: memref<56197120xf32>, %s11: memref<1xi64>, %s14: memref<1xi64>, %s17: memref<1xi64>, %s9: memref<672xf32>, %s10: memref<672xf32>, %s1: memref<672xf32>, %s2: memref<672xf32>, %s3: memref<16800xf32>, %s12: memref<672xf32>, %s13: memref<672xf32>, %s4: memref<672xf32>, %s5: memref<672xf32>, %s26: memref<84295680xf32>, %s6: memref<129024xf32>, %s15: memref<192xf32>, %s16: memref<192xf32>, %s7: memref<192xf32>, %s8: memref<192xf32>, %s31: memref<24084480xf32>) {
    %c0 = arith.constant 0 : index
    %c672 = arith.constant 672 : index
    %c50176 = arith.constant 50176 : index
    %c112 = arith.constant 112 : index
    %c5619712 = arith.constant 5619712 : index
    %c33718272 = arith.constant 33718272 : index
    %c11239424 = arith.constant 11239424 : index
    %c67436544 = arith.constant 67436544 : index
    %c16859136 = arith.constant 16859136 : index
    %c101154816 = arith.constant 101154816 : index
    %c22478848 = arith.constant 22478848 : index
    %c134873088 = arith.constant 134873088 : index
    %c28098560 = arith.constant 28098560 : index
    %c168591360 = arith.constant 168591360 : index
    %c202309632 = arith.constant 202309632 : index
    %c39337984 = arith.constant 39337984 : index
    %c236027904 = arith.constant 236027904 : index
    %c44957696 = arith.constant 44957696 : index
    %c269746176 = arith.constant 269746176 : index
    %c50577408 = arith.constant 50577408 : index
    %c303464448 = arith.constant 303464448 : index
    %c1 = arith.constant 1 : index
    %c337182720 = arith.constant 337182720 : index
    %c6720 = arith.constant 6720 : index
    %c84295680 = arith.constant 84295680 : index
    %c1920 = arith.constant 1920 : index
    %c12544 = arith.constant 12544 : index
    %c192 = arith.constant 192 : index
    %c24084480 = arith.constant 24084480 : index
    %s19 = memref.alloc() : memref<337182720xf32>
    %ws_bn_172032_a_s2 = memref.alloc() : memref<172032xf32>
    %ws_bn_172032_b_s2 = memref.alloc() : memref<172032xf32>
    %s22 = memref.alloc() : memref<672xf32>
    %s23 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s2 = memref.alloc() : memref<672xf32>
    %s21 = memref.alloc() : memref<337182720xf32>
    %s24 = memref.alloc() : memref<84295680xf32>
    %ws_bn_172032_a_s6 = memref.alloc() : memref<172032xf32>
    %ws_bn_172032_b_s6 = memref.alloc() : memref<172032xf32>
    %s27 = memref.alloc() : memref<672xf32>
    %s28 = memref.alloc() : memref<672xf32>
    %ws_bn_672_var_s6 = memref.alloc() : memref<672xf32>
    %s29 = memref.alloc() : memref<24084480xf32>
    %ws_bn_49152_a_s10 = memref.alloc() : memref<49152xf32>
    %ws_bn_49152_b_s10 = memref.alloc() : memref<49152xf32>
    %s32 = memref.alloc() : memref<192xf32>
    %s33 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s10 = memref.alloc() : memref<192xf32>
    %sv_s18_0 = memref.subview %s18[%c0][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_0 = memref.subview %s19[%c0][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_5619712 = memref.subview %s18[%c5619712][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_33718272 = memref.subview %s19[%c33718272][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_11239424 = memref.subview %s18[%c11239424][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_67436544 = memref.subview %s19[%c67436544][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_16859136 = memref.subview %s18[%c16859136][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_101154816 = memref.subview %s19[%c101154816][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_22478848 = memref.subview %s18[%c22478848][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_134873088 = memref.subview %s19[%c134873088][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_28098560 = memref.subview %s18[%c28098560][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_168591360 = memref.subview %s19[%c168591360][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_33718272 = memref.subview %s18[%c33718272][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_202309632 = memref.subview %s19[%c202309632][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_39337984 = memref.subview %s18[%c39337984][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_236027904 = memref.subview %s19[%c236027904][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_44957696 = memref.subview %s18[%c44957696][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_269746176 = memref.subview %s19[%c269746176][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    %sv_s18_50577408 = memref.subview %s18[%c50577408][5619712][1] : memref<56197120xf32> to memref<5619712xf32, strided<[1], offset: ?>>
    %sv_s19_303464448 = memref.subview %s19[%c303464448][33718272][1] : memref<337182720xf32> to memref<33718272xf32, strided<[1], offset: ?>>
    func.call @conv1x1_tf32(%s0, %sv_s18_0, %sv_s19_0, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_0"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_5619712, %sv_s19_33718272, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_1"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_11239424, %sv_s19_67436544, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_2"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_16859136, %sv_s19_101154816, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_3"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_22478848, %sv_s19_134873088, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_4"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_28098560, %sv_s19_168591360, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_5"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_33718272, %sv_s19_202309632, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_6"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_39337984, %sv_s19_236027904, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_7"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_44957696, %sv_s19_269746176, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_8"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @conv1x1_tf32(%s0, %sv_s18_50577408, %sv_s19_303464448, %c672, %c50176, %c112) {kcert.stage = "s0_archived_conv_1x1_tf32_9"} : (memref<75264xf32>, memref<5619712xf32, strided<[1], offset: ?>>, memref<33718272xf32, strided<[1], offset: ?>>, index, index, index) -> ()
    func.call @tensor_op(%s11, %s14, %s17, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s19, %ws_bn_172032_a_s2, %ws_bn_172032_b_s2, %c672) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<337182720xf32>, memref<172032xf32>, memref<172032xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s19, %ws_bn_172032_a_s2, %ws_bn_172032_b_s2, %s22, %s23, %ws_bn_672_var_s2, %c672) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<337182720xf32>, memref<172032xf32>, memref<172032xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_update(%s9, %s10, %s22, %ws_bn_672_var_s2, %c672) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply(%s19, %s22, %s23, %s1, %s2, %s21, %c337182720) {kcert.stage = "s3_archived_bn_apply"} : (memref<337182720xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<337182720xf32>, index) -> ()
    func.call @conv_folds(%s21, %s3, %s24, %c6720) {kcert.stage = "s5_archived_conv_folds"} : (memref<337182720xf32>, memref<16800xf32>, memref<84295680xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s24, %ws_bn_172032_a_s6, %ws_bn_172032_b_s6, %c672) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<84295680xf32>, memref<172032xf32>, memref<172032xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s24, %ws_bn_172032_a_s6, %ws_bn_172032_b_s6, %s27, %s28, %ws_bn_672_var_s6, %c672) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<84295680xf32>, memref<172032xf32>, memref<172032xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_update_0(%s12, %s13, %s27, %ws_bn_672_var_s6, %c672) {kcert.stage = "s6_archived_bn_stats_2"} : (memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, index) -> ()
    func.call @bn_apply_0(%s24, %s27, %s28, %s4, %s5, %s26, %c84295680) {kcert.stage = "s7_archived_bn_apply"} : (memref<84295680xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<672xf32>, memref<84295680xf32>, index) -> ()
    func.call @conv1x1_tf32_batched(%s6, %s26, %s29, %c1920, %c12544, %c672) {kcert.stage = "s9_archived_conv_1x1_tf32"} : (memref<129024xf32>, memref<84295680xf32>, memref<24084480xf32>, index, index, index) -> ()
    func.call @bn_partials_shifted_1(%s29, %ws_bn_49152_a_s10, %ws_bn_49152_b_s10, %c192) {kcert.stage = "s10_archived_bn_stats_0"} : (memref<24084480xf32>, memref<49152xf32>, memref<49152xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s29, %ws_bn_49152_a_s10, %ws_bn_49152_b_s10, %s32, %s33, %ws_bn_192_var_s10, %c192) {kcert.stage = "s10_archived_bn_stats_1"} : (memref<24084480xf32>, memref<49152xf32>, memref<49152xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_update_1(%s15, %s16, %s32, %ws_bn_192_var_s10, %c192) {kcert.stage = "s10_archived_bn_stats_2"} : (memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_1(%s29, %s32, %s33, %s7, %s8, %s31, %c24084480) {kcert.stage = "s11_archived_bn_apply"} : (memref<24084480xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<24084480xf32>, index) -> ()
    return
  }

  func.func @conv1x1_tf32(%a: memref<75264xf32>, %b: memref<5619712xf32, strided<[1], offset: ?>>, %c: memref<33718272xf32, strided<[1], offset: ?>>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 112 : index
    %n = arith.constant 50176 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<75264xf32>
          %bv = memref.load %b[%b_index] : memref<5619712xf32, strided<[1], offset: ?>>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<33718272xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1xi64>
      %r0 = arith.addi %x0, %scalar0 : i64
      memref.store %r0, %buf0[%i] : memref<1xi64>
      %x1 = memref.load %buf1[%i] : memref<1xi64>
      %r1 = arith.addi %x1, %scalar1 : i64
      memref.store %r1, %buf1[%i] : memref<1xi64>
      %x2 = memref.load %buf2[%i] : memref<1xi64>
      %r2 = arith.addi %x2, %scalar2 : i64
      memref.store %r2, %buf2[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<337182720xf32>, %partial: memref<172032xf32>, %partial2: memref<172032xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 33718272 : index
    %chunk = arith.constant 1960 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<337182720xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<337182720xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<172032xf32>
        memref.store %t2, %partial2[%out_index] : memref<172032xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<337182720xf32>, %partial: memref<172032xf32>, %partial2: memref<172032xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<337182720xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<172032xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<172032xf32>
          %r_next2 = arith.addf %acc2, %r_v2 : f32
          scf.yield %r_next, %r_next2 : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u, %fcount : f32
        %second = arith.divf %u2, %fcount : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %fzero : f32
        %var = arith.select %nonpositive, %fzero, %raw : f32
        %mean = arith.addf %shift, %m1 : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<672xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<672xf32>
        memref.store %var, %variance[%slot_index] : memref<672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<672xf32>, %running_var: memref<672xf32>, %save_mean: memref<672xf32>, %variance: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<672xf32>
      %mean = memref.load %save_mean[%i] : memref<672xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<672xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<672xf32>
      %old_var = memref.load %running_var[%i] : memref<672xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<672xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply(%x: memref<337182720xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<337182720xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<337182720xf32>
      %mean = memref.load %save_mean[%channel] : memref<672xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<672xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<672xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<672xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<337182720xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_folds(%input: memref<337182720xf32>, %weight: memref<16800xf32>, %output: memref<84295680xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c672 = arith.constant 672 : index
    %c1 = arith.constant 1 : index
    %c33718272 = arith.constant 33718272 : index
    %c50176 = arith.constant 50176 : index
    %c25 = arith.constant 25 : index
    %c12544 = arith.constant 12544 : index
    %c112 = arith.constant 112 : index
    %c5 = arith.constant 5 : index
    %c2 = arith.constant 2 : index
    %c226 = arith.constant 226 : index
    %c222 = arith.constant 222 : index
    %c224 = arith.constant 224 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %c672 : index
      %channel = arith.remui %r, %c672 : index
      %group = arith.divui %channel, %c1 : index
      %bbase = arith.muli %batch, %c33718272 : index
      %gbase = arith.muli %group, %c50176 : index
      %base = arith.addi %bbase, %gbase : index
      %wbase = arith.muli %channel, %c25 : index
      %obase = arith.muli %r, %c12544 : index
      scf.for %p = %zero to %c12544 step %one {
        %oh = arith.divui %p, %c112 : index
        %ow = arith.remui %p, %c112 : index
        %sum = scf.for %t = %zero to %c25 step %one iter_args(%acc = %f00000000) -> (f32) {
          %icl = arith.divui %t, %c25 : index
          %tap = arith.remui %t, %c25 : index
          %kh = arith.divui %tap, %c5 : index
          %kw = arith.remui %tap, %c5 : index
          %so_h = arith.muli %oh, %c2 : index
          %pc_h = arith.addi %so_h, %kh : index
          %lo_h = arith.cmpi uge, %pc_h, %c2 : index
          %hi_h = arith.cmpi ult, %pc_h, %c226 : index
          %in_h = arith.andi %lo_h, %hi_h : i1
          %sh_h = arith.addi %pc_h, %c222 : index
          %ic_h = arith.remui %sh_h, %c224 : index
          %so_w = arith.muli %ow, %c2 : index
          %pc_w = arith.addi %so_w, %kw : index
          %lo_w = arith.cmpi uge, %pc_w, %c2 : index
          %hi_w = arith.cmpi ult, %pc_w, %c226 : index
          %in_w = arith.andi %lo_w, %hi_w : i1
          %sh_w = arith.addi %pc_w, %c222 : index
          %ic_w = arith.remui %sh_w, %c224 : index
          %inside = arith.andi %in_h, %in_w : i1
          %chan = arith.muli %icl, %c50176 : index
          %rowo = arith.muli %ic_h, %c224 : index
          %a0 = arith.addi %base, %chan : index
          %a1 = arith.addi %a0, %rowo : index
          %address = arith.addi %a1, %ic_w : index
          %xl = memref.load %input[%address] : memref<337182720xf32>
          %x = arith.select %inside, %xl, %f00000000 : f32
          %widx = arith.addi %wbase, %t : index
          %w = memref.load %weight[%widx] : memref<16800xf32>
          %next = math.fma %x, %w, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %sum, %output[%oidx] : memref<84295680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<84295680xf32>, %partial: memref<172032xf32>, %partial2: memref<172032xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 8429568 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<84295680xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<84295680xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<172032xf32>
        memref.store %t2, %partial2[%out_index] : memref<172032xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<84295680xf32>, %partial: memref<172032xf32>, %partial2: memref<172032xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %variance: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<84295680xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<172032xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<172032xf32>
          %r_next2 = arith.addf %acc2, %r_v2 : f32
          scf.yield %r_next, %r_next2 : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u, %fcount : f32
        %second = arith.divf %u2, %fcount : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %fzero : f32
        %var = arith.select %nonpositive, %fzero, %raw : f32
        %mean = arith.addf %shift, %m1 : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<672xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<672xf32>
        memref.store %var, %variance[%slot_index] : memref<672xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_0(%running_mean: memref<672xf32>, %running_var: memref<672xf32>, %save_mean: memref<672xf32>, %variance: memref<672xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<672xf32>
      %mean = memref.load %save_mean[%i] : memref<672xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<672xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<672xf32>
      %old_var = memref.load %running_var[%i] : memref<672xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<672xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_0(%x: memref<84295680xf32>, %save_mean: memref<672xf32>, %save_invstd: memref<672xf32>, %weight: memref<672xf32>, %bias: memref<672xf32>, %y: memref<84295680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 672 : index
    %k0_flo = arith.constant 0x00000000 : f32
    %k0_fhi = arith.constant 0x40C00000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<84295680xf32>
      %mean = memref.load %save_mean[%channel] : memref<672xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<672xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<672xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<672xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_h_p = arith.cmpf ole, %affine, %k0_flo : f32
      %t0_h_l = arith.select %t0_h_p, %k0_flo, %affine : f32
      %t0_h_q = arith.cmpf ole, %k0_fhi, %t0_h_l : f32
      %tail0 = arith.select %t0_h_q, %k0_fhi, %t0_h_l : f32
      memref.store %tail0, %y[%i] : memref<84295680xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv1x1_tf32_batched(%a: memref<129024xf32>, %b: memref<84295680xf32>, %c: memref<24084480xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 672 : index
    %n = arith.constant 12544 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 8429568 : index
    %sa = arith.constant 0 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %k : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<129024xf32>
          %bv = memref.load %b[%b_index] : memref<84295680xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<24084480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<24084480xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 2408448 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<24084480xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<24084480xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<49152xf32>
        memref.store %t2, %partial2[%out_index] : memref<49152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<24084480xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<24084480xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<49152xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<49152xf32>
          %r_next2 = arith.addf %acc2, %r_v2 : f32
          scf.yield %r_next, %r_next2 : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u, %fcount : f32
        %second = arith.divf %u2, %fcount : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %fzero : f32
        %var = arith.select %nonpositive, %fzero, %raw : f32
        %mean = arith.addf %shift, %m1 : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<192xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<192xf32>
        memref.store %var, %variance[%slot_index] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_1(%running_mean: memref<192xf32>, %running_var: memref<192xf32>, %save_mean: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47F50000 : f32
    %fdegrees = arith.constant 0x47F4FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<192xf32>
      %mean = memref.load %save_mean[%i] : memref<192xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<192xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<192xf32>
      %old_var = memref.load %running_var[%i] : memref<192xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_1(%x: memref<24084480xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<24084480xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 192 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<24084480xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<24084480xf32>
    } {kcert.id = "elem"}
    return
  }
}
