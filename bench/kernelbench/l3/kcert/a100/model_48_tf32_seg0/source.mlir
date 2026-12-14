module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s0: memref<2097152xf32>, %s2: memref<33554432xf32>, %s1: memref<33554432xf32>, %s3: memref<134217728xf32>, %s43: memref<134217728xf32>) {
    %c2097152 = arith.constant 2097152 : index
    %c32768 = arith.constant 32768 : index
    %c134217728 = arith.constant 134217728 : index
    %c4096 = arith.constant 4096 : index
    %c33554432 = arith.constant 33554432 : index
    %c63 = arith.constant 63 : index
    %c16777216 = arith.constant 16777216 : index
    %c50331648 = arith.constant 50331648 : index
    %c49152 = arith.constant 49152 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c147456 = arith.constant 147456 : index
    %c9 = arith.constant 9 : index
    %c1024 = arith.constant 1024 : index
    %c3 = arith.constant 3 : index
    %ws_scan_pack_2097152_s0 = memref.alloc() : memref<2097152xf32>
    %s4 = memref.alloc() : memref<2097152xf32>
    %ws_scan_pack_2097152_s1 = memref.alloc() : memref<2097152xf32>
    %s5 = memref.alloc() : memref<2097152xf32>
    %s6 = memref.alloc() : memref<134217728xf32>
    %s7 = memref.alloc() : memref<4096xi8>
    %s8 = memref.alloc() : memref<4096xi8>
    %s9 = memref.alloc() : memref<4096xi8>
    %s10 = memref.alloc() : memref<134217728xf32>
    %s11 = memref.alloc() : memref<134217728xf32>
    %s12 = memref.alloc() : memref<33554432xf32>
    %s13 = memref.alloc() : memref<33554432xf32>
    %s14 = memref.alloc() : memref<134217728xf32>
    %s15 = memref.alloc() : memref<134217728xf32>
    %s16 = memref.alloc() : memref<134217728xf32>
    %s17 = memref.alloc() : memref<134217728xf32>
    %s18 = memref.alloc() : memref<134217728xf32>
    %s19 = memref.alloc() : memref<2097152xf32>
    %s20 = memref.alloc() : memref<2097152xf32>
    %s21 = memref.alloc() : memref<134217728xf32>
    %s22 = memref.alloc() : memref<134217728xf32>
    %s23 = memref.alloc() : memref<33554432xf32>
    %s24 = memref.alloc() : memref<33554432xf32>
    %s25 = memref.alloc() : memref<16777216xf32>
    %s26 = memref.alloc() : memref<50331648xf32>
    %s27 = memref.alloc() : memref<49152xf32>
    %s28 = memref.alloc() : memref<49152xf32>
    %s29 = memref.alloc() : memref<147456xf32>
    %s30 = memref.alloc() : memref<9xi8>
    %s31 = memref.alloc() : memref<9xi8>
    %s32 = memref.alloc() : memref<9xi8>
    %s33 = memref.alloc() : memref<147456xf32>
    %s34 = memref.alloc() : memref<147456xf32>
    %s35 = memref.alloc() : memref<50331648xf32>
    %s36 = memref.alloc() : memref<50331648xf32>
    %s37 = memref.alloc() : memref<2097152xf32>
    %s38 = memref.alloc() : memref<33554432xf32>
    %s39 = memref.alloc() : memref<33554432xf32>
    %s40 = memref.alloc() : memref<33554432xf32>
    %s41 = memref.alloc() : memref<134217728xf32>
    %s42 = memref.alloc() : memref<134217728xf32>
    %sv_s4_63 = memref.subview %s4[%c63][2097089][1] : memref<2097152xf32> to memref<2097089xf32, strided<[1], offset: ?>>
    %sv_s27_0 = memref.subview %s27[%c0][49150][1] : memref<49152xf32> to memref<49150xf32, strided<[1], offset: ?>>
    %sv_s27_1 = memref.subview %s27[%c1][49150][1] : memref<49152xf32> to memref<49150xf32, strided<[1], offset: ?>>
    %sv_s27_2 = memref.subview %s27[%c2][49150][1] : memref<49152xf32> to memref<49150xf32, strided<[1], offset: ?>>
    %sv_s36_0 = memref.subview %s36[%c0][50330624][1] : memref<50331648xf32> to memref<50330624xf32, strided<[1], offset: ?>>
    func.call @tensor_op(%s0, %ws_scan_pack_2097152_s0, %c2097152) {kcert.stage = "s0_archived_scan_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @cumsum(%ws_scan_pack_2097152_s0, %s4, %c32768) {kcert.stage = "s0_archived_scan_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tensor_op(%s0, %ws_scan_pack_2097152_s1, %c2097152) {kcert.stage = "s1_archived_scan_0"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @cumsum(%ws_scan_pack_2097152_s1, %s5, %c32768) {kcert.stage = "s1_archived_scan_1"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tensor_op_0(%s5, %s5, %s6, %c134217728) {kcert.stage = "s2_archived_elementwise"} : (memref<2097152xf32>, memref<2097152xf32>, memref<134217728xf32>, index) -> ()
    func.call @ones(%s7, %c4096) {kcert.stage = "s3_archived_misc"} : (memref<4096xi8>, index) -> ()
    func.call @tril(%s7, %s8, %c4096) {kcert.stage = "s4_archived_misc"} : (memref<4096xi8>, memref<4096xi8>, index) -> ()
    func.call @bitwise_not(%s8, %s9, %c4096) {kcert.stage = "s5_archived_misc"} : (memref<4096xi8>, memref<4096xi8>, index) -> ()
    func.call @tensor_op_1(%s6, %s9, %s10, %c134217728) {kcert.stage = "s6_archived_elementwise"} : (memref<134217728xf32>, memref<4096xi8>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_2(%s10, %s11, %c134217728) {kcert.stage = "s7_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_3(%s2, %s12, %c33554432) {kcert.stage = "s8_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @tensor_op_4(%s1, %s13, %c33554432) {kcert.stage = "s9_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @l3_bmm_sub(%s12, %s13, %s14) {kcert.stage = "s10_archived_bmm_tf32_sub"} : (memref<33554432xf32>, memref<33554432xf32>, memref<134217728xf32>) -> ()
    func.call @tensor_op_5(%s11, %s14, %s15, %c134217728) {kcert.stage = "s11_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_6(%s3, %s16, %c134217728) {kcert.stage = "s12_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_7(%s15, %s17, %c134217728) {kcert.stage = "s13_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @l3_bmm_sub_0(%s16, %s17, %s18) {kcert.stage = "s14_archived_bmm_tf32_sub"} : (memref<134217728xf32>, memref<134217728xf32>, memref<134217728xf32>) -> ()
    func.call @tensor_op_8(%sv_s4_63, %s4, %s19, %c2097152) {kcert.stage = "s15_archived_elementwise"} : (memref<2097089xf32, strided<[1], offset: ?>>, memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tensor_op_9(%s19, %s20, %c2097152) {kcert.stage = "s16_archived_elementwise"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tensor_op_10(%s20, %s3, %s21, %c134217728) {kcert.stage = "s17_archived_elementwise"} : (memref<2097152xf32>, memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_7(%s21, %s22, %c134217728) {kcert.stage = "s18_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_3(%s1, %s23, %c33554432) {kcert.stage = "s19_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @l3_bmm_sub_1(%s22, %s23, %s24) {kcert.stage = "s20_archived_bmm_tf32_sub"} : (memref<134217728xf32>, memref<33554432xf32>, memref<33554432xf32>) -> ()
    func.call @zeros(%s25, %c16777216) {kcert.stage = "s21_archived_misc"} : (memref<16777216xf32>, index) -> ()
    func.call @cat(%s25, %s24, %s26, %c50331648) {kcert.stage = "s22_archived_cat"} : (memref<16777216xf32>, memref<33554432xf32>, memref<50331648xf32>, index) -> ()
    func.call @pad(%sv_s4_63, %s27, %c49152) {kcert.stage = "s23_archived_misc"} : (memref<2097089xf32, strided<[1], offset: ?>>, memref<49152xf32>, index) -> ()
    func.call @cumsum_short(%sv_s27_0, %sv_s27_1, %sv_s27_2, %s28, %c49152) {kcert.stage = "s24_archived_misc"} : (memref<49150xf32, strided<[1], offset: ?>>, memref<49150xf32, strided<[1], offset: ?>>, memref<49150xf32, strided<[1], offset: ?>>, memref<49152xf32>, index) -> ()
    func.call @tensor_op_11(%s28, %s28, %s29, %c147456) {kcert.stage = "s25_archived_elementwise"} : (memref<49152xf32>, memref<49152xf32>, memref<147456xf32>, index) -> ()
    func.call @ones_0(%s30, %c9) {kcert.stage = "s26_archived_misc"} : (memref<9xi8>, index) -> ()
    func.call @tril_0(%s30, %s31, %c9) {kcert.stage = "s27_archived_misc"} : (memref<9xi8>, memref<9xi8>, index) -> ()
    func.call @bitwise_not_0(%s31, %s32, %c9) {kcert.stage = "s28_archived_misc"} : (memref<9xi8>, memref<9xi8>, index) -> ()
    func.call @tensor_op_12(%s29, %s32, %s33, %c147456) {kcert.stage = "s29_archived_elementwise"} : (memref<147456xf32>, memref<9xi8>, memref<147456xf32>, index) -> ()
    func.call @tensor_op_13(%s33, %s34, %c147456) {kcert.stage = "s30_archived_elementwise"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @tensor_op_14(%s26, %s35, %c50331648) {kcert.stage = "s31_archived_elementwise"} : (memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @l3_bmm(%s34, %s35, %s36, %c49152, %c1024, %c3) {kcert.stage = "s32_archived_bmm_folds"} : (memref<147456xf32>, memref<50331648xf32>, memref<50331648xf32>, index, index, index) -> ()
    func.call @tensor_op_9(%s4, %s37, %c2097152) {kcert.stage = "s33_archived_elementwise"} : (memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @tensor_op_15(%s2, %s37, %s38, %c33554432) {kcert.stage = "s34_archived_elementwise"} : (memref<33554432xf32>, memref<2097152xf32>, memref<33554432xf32>, index) -> ()
    func.call @tensor_op_3(%s38, %s39, %c33554432) {kcert.stage = "s35_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @tensor_op_16(%sv_s36_0, %s40, %c33554432) {kcert.stage = "s36_archived_elementwise"} : (memref<50330624xf32, strided<[1], offset: ?>>, memref<33554432xf32>, index) -> ()
    func.call @l3_bmm_sub(%s39, %s40, %s41) {kcert.stage = "s37_archived_bmm_tf32_sub"} : (memref<33554432xf32>, memref<33554432xf32>, memref<134217728xf32>) -> ()
    func.call @tensor_op_17(%s18, %s41, %s42, %c134217728) {kcert.stage = "s38_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @tensor_op_18(%s42, %s43, %c134217728) {kcert.stage = "s39_archived_elementwise"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<2097152xf32>, %buf1: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c8 : index
      %a0_q2 = arith.divui %i, %c64 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c512 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c1024 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c1024 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2097152xf32>
      memref.store %x0, %buf1[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cumsum(%input: memref<2097152xf32>, %output: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64 : index
    %initial = arith.constant -0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
        %index = arith.addi %base, %column : index
        %x = memref.load %input[%index] : memref<2097152xf32>
        %next = arith.addf %acc, %x : f32
        memref.store %next, %output[%index] : memref<2097152xf32>
        scf.yield %next : f32
      } {kcert.id = "k"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<2097152xf32>, %buf1: memref<2097152xf32>, %buf2: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c8192 = arith.constant 8192 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c4096 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c64 : index
      %a0_q1 = arith.divui %i, %c8192 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c128 : index
      %a0_q0 = arith.divui %i, %c65536 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c1024 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2097152xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c64 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q2 = arith.divui %i, %c4096 : index
      %a1_c2 = arith.remui %a1_q2, %c2 : index
      %a1_t2 = arith.muli %a1_c2, %c64 : index
      %a1_q1 = arith.divui %i, %c8192 : index
      %a1_c1 = arith.remui %a1_q1, %c8 : index
      %a1_t1 = arith.muli %a1_c1, %c128 : index
      %a1_q0 = arith.divui %i, %c65536 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c1024 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %a1_s2 = arith.addi %a1_s1, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s2] : memref<2097152xf32>
      %r = arith.subf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @ones(%output: memref<4096xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c64 : index
      %q0 = arith.divui %i, %c64 : index
      %crd0 = arith.addi %q0, %zero : index
      %v = arith.constant 1 : i8
      memref.store %v, %output[%i] : memref<4096xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tril(%in0: memref<4096xi8>, %output: memref<4096xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c64 : index
      %q0 = arith.divui %i, %c64 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c64 : index
      %m0_1 = arith.muli %crd1, %c1 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %x0 = memref.load %in0[%a0_1] : memref<4096xi8>
      %cdiag = arith.constant 0 : index
      %zv = arith.constant 0 : i8
      %rowd = arith.addi %crd0, %cdiag : index
      %keep = arith.cmpi ule, %crd1, %rowd : index
      %v = arith.select %keep, %x0, %zv : i8
      memref.store %v, %output[%i] : memref<4096xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @bitwise_not(%in0: memref<4096xi8>, %output: memref<4096xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c64 : index
      %q0 = arith.divui %i, %c64 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c64 : index
      %m0_1 = arith.muli %crd1, %c1 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %x0 = memref.load %in0[%a0_1] : memref<4096xi8>
      %one8 = arith.constant 1 : i8
      %v = arith.xori %x0, %one8 : i8
      memref.store %v, %output[%i] : memref<4096xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<134217728xf32>, %buf1: memref<4096xi8>, %buf2: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %fv = arith.constant 0xFF800000 : f32
    %zb = arith.constant 0 : i8
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<134217728xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c64 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c64 : index
      %a1_c3 = arith.remui %a1_q3, %c64 : index
      %a1_t3 = arith.muli %a1_c3, %c64 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<4096xi8>
      %m = arith.cmpi ne, %x1, %zb : i8
      %r = arith.select %m, %fv, %x0 : f32
      memref.store %r, %buf2[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<134217728xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<33554432xf32>, %buf1: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c8192 = arith.constant 8192 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c16 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c16 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c128 : index
      %a0_q2 = arith.divui %i, %c1024 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c16 : index
      %a0_q1 = arith.divui %i, %c8192 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c8192 : index
      %a0_q0 = arith.divui %i, %c16384 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c16384 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<33554432xf32>
      memref.store %x0, %buf1[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<33554432xf32>, %buf1: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c8192 = arith.constant 8192 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %a0_q5 = arith.addi %i, %zero : index
      %a0_c5 = arith.remui %a0_q5, %c64 : index
      %a0_t5 = arith.muli %a0_c5, %c128 : index
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c16 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c1024 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c16 : index
      %a0_q1 = arith.divui %i, %c8192 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c8192 : index
      %a0_q0 = arith.divui %i, %c16384 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c16384 : index
      %a0_s0 = arith.addi %a0_t5, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<33554432xf32>
      memref.store %x0, %buf1[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_sub(%A: memref<33554432xf32>, %B: memref<33554432xf32>, %C: memref<134217728xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %batches = arith.constant 32768 : index
    %N = arith.constant 64 : index
    %K = arith.constant 16 : index
    %MN = arith.constant 4096 : index
    %P = arith.constant 16 : index
    %Q = arith.constant 16 : index
    %SA = arith.constant 1024 : index
    %SB = arith.constant 1024 : index
    %SC = arith.constant 4096 : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %a_batch = arith.muli %b, %SA : index
      %c_batch = arith.muli %b, %SC : index
      %b_batch = arith.muli %b, %SB : index
      scf.for %mn = %zero to %MN step %one {
        %m = arith.divui %mn, %N : index
        %n = arith.remui %mn, %N : index
        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {
          %mp = arith.muli %m, %P : index
          %a_in = arith.addi %mp, %k : index
          %a_at = arith.addi %a_batch, %a_in : index
          %kn = arith.muli %k, %N : index
          %b_in = arith.addi %kn, %n : index
          %b_at = arith.addi %b_batch, %b_in : index
          %x = memref.load %A[%a_at] : memref<33554432xf32>
          %y = memref.load %B[%b_at] : memref<33554432xf32>
          %next = math.fma %x, %y, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_at = arith.addi %c_batch, %mn : index
        memref.store %dot, %C[%c_at] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %buf2: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c8192 = arith.constant 8192 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<134217728xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c64 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c64 : index
      %a1_c3 = arith.remui %a1_q3, %c64 : index
      %a1_t3 = arith.muli %a1_c3, %c64 : index
      %a1_q2 = arith.divui %i, %c4096 : index
      %a1_c2 = arith.remui %a1_q2, %c2 : index
      %a1_t2 = arith.muli %a1_c2, %c32768 : index
      %a1_q1 = arith.divui %i, %c8192 : index
      %a1_c1 = arith.remui %a1_q1, %c8 : index
      %a1_t1 = arith.muli %a1_c1, %c4096 : index
      %a1_q0 = arith.divui %i, %c65536 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c65536 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t2 : index
      %a1_s2 = arith.addi %a1_s1, %a1_t1 : index
      %a1_s3 = arith.addi %a1_s2, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s3] : memref<134217728xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c64 : index
      %a0_t4 = arith.muli %a0_c4, %c512 : index
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c4096 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c64 : index
      %a0_q1 = arith.divui %i, %c32768 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c32768 : index
      %a0_q0 = arith.divui %i, %c65536 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c65536 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<134217728xf32>
      memref.store %x0, %buf1[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c8192 = arith.constant 8192 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c64 : index
      %a0_t4 = arith.muli %a0_c4, %c64 : index
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c4096 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c8192 : index
      %a0_q1 = arith.divui %i, %c32768 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c4096 : index
      %a0_q0 = arith.divui %i, %c65536 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c65536 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<134217728xf32>
      memref.store %x0, %buf1[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_sub_0(%A: memref<134217728xf32>, %B: memref<134217728xf32>, %C: memref<134217728xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %batches = arith.constant 32768 : index
    %N = arith.constant 64 : index
    %K = arith.constant 64 : index
    %MN = arith.constant 4096 : index
    %P = arith.constant 64 : index
    %Q = arith.constant 64 : index
    %SA = arith.constant 4096 : index
    %SB = arith.constant 4096 : index
    %SC = arith.constant 4096 : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %a_batch = arith.muli %b, %SA : index
      %c_batch = arith.muli %b, %SC : index
      %b_batch = arith.muli %b, %SB : index
      scf.for %mn = %zero to %MN step %one {
        %m = arith.divui %mn, %N : index
        %n = arith.remui %mn, %N : index
        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {
          %mp = arith.muli %m, %P : index
          %a_in = arith.addi %mp, %k : index
          %a_at = arith.addi %a_batch, %a_in : index
          %kn = arith.muli %k, %N : index
          %b_in = arith.addi %kn, %n : index
          %b_at = arith.addi %b_batch, %b_in : index
          %x = memref.load %A[%a_at] : memref<134217728xf32>
          %y = memref.load %B[%b_at] : memref<134217728xf32>
          %next = math.fma %x, %y, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_at = arith.addi %c_batch, %mn : index
        memref.store %dot, %C[%c_at] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<2097089xf32, strided<[1], offset: ?>>, %buf1: memref<2097152xf32>, %buf2: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.divui %i, %c64 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c64 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c128 : index
      %a0_q0 = arith.divui %i, %c1024 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c1024 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<2097089xf32, strided<[1], offset: ?>>
      %x1 = memref.load %buf1[%i] : memref<2097152xf32>
      %r = arith.subf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_9(%buf0: memref<2097152xf32>, %buf1: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2097152xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_10(%buf0: memref<2097152xf32>, %buf1: memref<134217728xf32>, %buf2: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c8192 = arith.constant 8192 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c4096 : index
      %a0_c2 = arith.remui %a0_q2, %c2 : index
      %a0_t2 = arith.muli %a0_c2, %c64 : index
      %a0_q1 = arith.divui %i, %c8192 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c128 : index
      %a0_q0 = arith.divui %i, %c65536 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c1024 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<2097152xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c64 : index
      %a1_t4 = arith.muli %a1_c4, %c1 : index
      %a1_q3 = arith.divui %i, %c64 : index
      %a1_c3 = arith.remui %a1_q3, %c64 : index
      %a1_t3 = arith.muli %a1_c3, %c512 : index
      %a1_q2 = arith.divui %i, %c4096 : index
      %a1_c2 = arith.remui %a1_q2, %c2 : index
      %a1_t2 = arith.muli %a1_c2, %c32768 : index
      %a1_q1 = arith.divui %i, %c8192 : index
      %a1_c1 = arith.remui %a1_q1, %c8 : index
      %a1_t1 = arith.muli %a1_c1, %c64 : index
      %a1_q0 = arith.divui %i, %c65536 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c65536 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t2 : index
      %a1_s2 = arith.addi %a1_s1, %a1_t1 : index
      %a1_s3 = arith.addi %a1_s2, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s3] : memref<134217728xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_sub_1(%A: memref<134217728xf32>, %B: memref<33554432xf32>, %C: memref<33554432xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %batches = arith.constant 32768 : index
    %N = arith.constant 16 : index
    %K = arith.constant 64 : index
    %MN = arith.constant 1024 : index
    %P = arith.constant 64 : index
    %Q = arith.constant 64 : index
    %SA = arith.constant 4096 : index
    %SB = arith.constant 1024 : index
    %SC = arith.constant 1024 : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %a_batch = arith.muli %b, %SA : index
      %c_batch = arith.muli %b, %SC : index
      %b_batch = arith.muli %b, %SB : index
      scf.for %mn = %zero to %MN step %one {
        %m = arith.divui %mn, %N : index
        %n = arith.remui %mn, %N : index
        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {
          %mp = arith.muli %m, %P : index
          %a_in = arith.addi %mp, %k : index
          %a_at = arith.addi %a_batch, %a_in : index
          %kn = arith.muli %k, %N : index
          %b_in = arith.addi %kn, %n : index
          %b_at = arith.addi %b_batch, %b_in : index
          %x = memref.load %A[%a_at] : memref<134217728xf32>
          %y = memref.load %B[%b_at] : memref<33554432xf32>
          %next = math.fma %x, %y, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_at = arith.addi %c_batch, %mn : index
        memref.store %dot, %C[%c_at] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @zeros(%output: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c1024 = arith.constant 1024 : index
    %c8 = arith.constant 8 : index
    %c8192 = arith.constant 8192 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd4 = arith.remui %i, %c16 : index
      %q3 = arith.divui %i, %c16 : index
      %crd3 = arith.remui %q3, %c64 : index
      %q2 = arith.divui %i, %c1024 : index
      %crd2 = arith.remui %q2, %c8 : index
      %q1 = arith.divui %i, %c8192 : index
      %crd1 = arith.remui %q1, %c1 : index
      %q0 = arith.divui %i, %c8192 : index
      %crd0 = arith.addi %q0, %zero : index
      %v = arith.constant 0x00000000 : f32
      memref.store %v, %output[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<16777216xf32>, %in_1: memref<33554432xf32>, %output: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c24576 = arith.constant 24576 : index
    %c8192 = arith.constant 8192 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c24576 : index
      %cr = arith.divui %i, %c8192 : index
      %c = arith.remui %cr, %c3 : index
      %r = arith.remui %i, %c8192 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1 : index
      %cb0 = arith.muli %lc0, %c8192 : index
      %qb0 = arith.muli %q, %c8192 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16777216xf32>
      %sh1 = arith.addi %c, %c1 : index
      %lc1 = arith.remui %sh1, %c2 : index
      %cb1 = arith.muli %lc1, %c8192 : index
      %qb1 = arith.muli %q, %c16384 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<33554432xf32>
      %lt0 = arith.cmpi ult, %c, %c1 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pad(%in0: memref<2097089xf32, strided<[1], offset: ?>>, %output: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c24 = arith.constant 24 : index
    %c1024 = arith.constant 1024 : index
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %crd2 = arith.remui %i, %c3 : index
      %q1 = arith.divui %i, %c3 : index
      %crd1 = arith.remui %q1, %c8 : index
      %q0 = arith.divui %i, %c24 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c1024 : index
      %m0_1 = arith.muli %crd1, %c128 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %s0_2 = arith.addi %crd2, %c1 : index
      %w0_2 = arith.remui %s0_2, %c2 : index
      %m0_2 = arith.muli %w0_2, %c64 : index
      %a0_2 = arith.addi %a0_1, %m0_2 : index
      %x0 = memref.load %in0[%a0_2] : memref<2097089xf32, strided<[1], offset: ?>>
      %clo0 = arith.constant 1 : index
      %chi0 = arith.constant 3 : index
      %pv = arith.constant 0x00000000 : f32
      %ge0 = arith.cmpi uge, %crd2, %clo0 : index
      %lt0 = arith.cmpi ult, %crd2, %chi0 : index
      %inside0 = arith.andi %ge0, %lt0 : i1
      %v = arith.select %inside0, %x0, %pv : f32
      memref.store %v, %output[%i] : memref<49152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cumsum_short(%in0: memref<49150xf32, strided<[1], offset: ?>>, %in1: memref<49150xf32, strided<[1], offset: ?>>, %in2: memref<49150xf32, strided<[1], offset: ?>>, %output: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c24 = arith.constant 24 : index
    scf.for %i = %zero to %count step %one {
      %crd2 = arith.remui %i, %c3 : index
      %q1 = arith.divui %i, %c3 : index
      %crd1 = arith.remui %q1, %c8 : index
      %q0 = arith.divui %i, %c24 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c24 : index
      %m0_1 = arith.muli %crd1, %c3 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %x0 = memref.load %in0[%a0_1] : memref<49150xf32, strided<[1], offset: ?>>
      %m1_0 = arith.muli %crd0, %c24 : index
      %m1_1 = arith.muli %crd1, %c3 : index
      %a1_1 = arith.addi %m1_0, %m1_1 : index
      %x1 = memref.load %in1[%a1_1] : memref<49150xf32, strided<[1], offset: ?>>
      %m2_0 = arith.muli %crd0, %c24 : index
      %m2_1 = arith.muli %crd1, %c3 : index
      %a2_1 = arith.addi %m2_0, %m2_1 : index
      %x2 = memref.load %in2[%a2_1] : memref<49150xf32, strided<[1], offset: ?>>
      %col1 = arith.constant 1 : index
      %col0 = arith.constant 0 : index
      %acc_init = arith.constant -0.0 : f32
      %acc0 = arith.addf %acc_init, %x0 : f32
      %acc1 = arith.addf %acc0, %x1 : f32
      %acc2 = arith.addf %acc1, %x2 : f32
      %le1 = arith.cmpi ule, %crd2, %col1 : index
      %sel1 = arith.select %le1, %acc1, %acc2 : f32
      %le0 = arith.cmpi ule, %crd2, %col0 : index
      %sel0 = arith.select %le0, %acc0, %sel1 : f32
      memref.store %sel0, %output[%i] : memref<49152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_11(%buf0: memref<49152xf32>, %buf1: memref<49152xf32>, %buf2: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c9 = arith.constant 9 : index
    %c24 = arith.constant 24 : index
    %c72 = arith.constant 72 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.divui %i, %c3 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c9 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c3 : index
      %a0_q0 = arith.divui %i, %c72 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c24 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<49152xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c3 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q1 = arith.divui %i, %c9 : index
      %a1_c1 = arith.remui %a1_q1, %c8 : index
      %a1_t1 = arith.muli %a1_c1, %c3 : index
      %a1_q0 = arith.divui %i, %c72 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c24 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<49152xf32>
      %r = arith.subf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @ones_0(%output: memref<9xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c3 : index
      %q0 = arith.divui %i, %c3 : index
      %crd0 = arith.addi %q0, %zero : index
      %v = arith.constant 1 : i8
      memref.store %v, %output[%i] : memref<9xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tril_0(%in0: memref<9xi8>, %output: memref<9xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c3 : index
      %q0 = arith.divui %i, %c3 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c3 : index
      %m0_1 = arith.muli %crd1, %c1 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %x0 = memref.load %in0[%a0_1] : memref<9xi8>
      %cdiag = arith.constant 0 : index
      %zv = arith.constant 0 : i8
      %rowd = arith.addi %crd0, %cdiag : index
      %keep = arith.cmpi ule, %crd1, %rowd : index
      %v = arith.select %keep, %x0, %zv : i8
      memref.store %v, %output[%i] : memref<9xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @bitwise_not_0(%in0: memref<9xi8>, %output: memref<9xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %crd1 = arith.remui %i, %c3 : index
      %q0 = arith.divui %i, %c3 : index
      %crd0 = arith.addi %q0, %zero : index
      %m0_0 = arith.muli %crd0, %c3 : index
      %m0_1 = arith.muli %crd1, %c1 : index
      %a0_1 = arith.addi %m0_0, %m0_1 : index
      %x0 = memref.load %in0[%a0_1] : memref<9xi8>
      %one8 = arith.constant 1 : i8
      %v = arith.xori %x0, %one8 : i8
      memref.store %v, %output[%i] : memref<9xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_12(%buf0: memref<147456xf32>, %buf1: memref<9xi8>, %buf2: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %fv = arith.constant 0xFF800000 : f32
    %zb = arith.constant 0 : i8
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<147456xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c3 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c3 : index
      %a1_c2 = arith.remui %a1_q2, %c3 : index
      %a1_t2 = arith.muli %a1_c2, %c3 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<9xi8>
      %m = arith.cmpi ne, %x1, %zb : i8
      %r = arith.select %m, %fv, %x0 : f32
      memref.store %r, %buf2[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_13(%buf0: memref<147456xf32>, %buf1: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<147456xf32>
      %r = math.exp %x0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      memref.store %r, %buf1[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_14(%buf0: memref<50331648xf32>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c3072 = arith.constant 3072 : index
    %c8192 = arith.constant 8192 : index
    %c24576 = arith.constant 24576 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c16 : index
      %a0_t4 = arith.muli %a0_c4, %c1 : index
      %a0_q3 = arith.divui %i, %c16 : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c16 : index
      %a0_q2 = arith.divui %i, %c1024 : index
      %a0_c2 = arith.remui %a0_q2, %c3 : index
      %a0_t2 = arith.muli %a0_c2, %c8192 : index
      %a0_q1 = arith.divui %i, %c3072 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c1024 : index
      %a0_q0 = arith.divui %i, %c24576 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c24576 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<50331648xf32>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<147456xf32>, %b: memref<50331648xf32>, %c: memref<50331648xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3 : index
    %n = arith.constant 1024 : index
    %rb = arith.constant 3 : index
    %sb = arith.constant 3072 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<147456xf32>
          %bv = memref.load %b[%b_index] : memref<50331648xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_15(%buf0: memref<33554432xf32>, %buf1: memref<2097152xf32>, %buf2: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c8192 = arith.constant 8192 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<33554432xf32>
      %a1_q3 = arith.divui %i, %c16 : index
      %a1_c3 = arith.remui %a1_q3, %c8 : index
      %a1_t3 = arith.muli %a1_c3, %c128 : index
      %a1_q2 = arith.divui %i, %c128 : index
      %a1_c2 = arith.remui %a1_q2, %c64 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %a1_q1 = arith.divui %i, %c8192 : index
      %a1_c1 = arith.remui %a1_q1, %c2 : index
      %a1_t1 = arith.muli %a1_c1, %c64 : index
      %a1_q0 = arith.divui %i, %c16384 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c1024 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t1 : index
      %a1_s2 = arith.addi %a1_s1, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s2] : memref<2097152xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_16(%buf0: memref<50330624xf32, strided<[1], offset: ?>>, %buf1: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c3072 = arith.constant 3072 : index
    %c8192 = arith.constant 8192 : index
    %c16384 = arith.constant 16384 : index
    %c24576 = arith.constant 24576 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c64 : index
      %a0_t4 = arith.muli %a0_c4, %c16 : index
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c16 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c1024 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c3072 : index
      %a0_q1 = arith.divui %i, %c8192 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c1024 : index
      %a0_q0 = arith.divui %i, %c16384 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c24576 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<50330624xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_17(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %buf2: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<134217728xf32>
      %a1_q4 = arith.addi %i, %zero : index
      %a1_c4 = arith.remui %a1_q4, %c64 : index
      %a1_t4 = arith.muli %a1_c4, %c64 : index
      %a1_q3 = arith.divui %i, %c64 : index
      %a1_c3 = arith.remui %a1_q3, %c64 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c4096 : index
      %a1_c2 = arith.remui %a1_q2, %c8 : index
      %a1_t2 = arith.muli %a1_c2, %c4096 : index
      %a1_q1 = arith.divui %i, %c32768 : index
      %a1_c1 = arith.remui %a1_q1, %c2 : index
      %a1_t1 = arith.muli %a1_c1, %c32768 : index
      %a1_q0 = arith.divui %i, %c65536 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c65536 : index
      %a1_s0 = arith.addi %a1_t4, %a1_t3 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t2 : index
      %a1_s2 = arith.addi %a1_s1, %a1_t1 : index
      %a1_s3 = arith.addi %a1_s2, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s3] : memref<134217728xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_18(%buf0: memref<134217728xf32>, %buf1: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c32768 = arith.constant 32768 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q4 = arith.addi %i, %zero : index
      %a0_c4 = arith.remui %a0_q4, %c64 : index
      %a0_t4 = arith.muli %a0_c4, %c64 : index
      %a0_q3 = arith.divui %i, %c64 : index
      %a0_c3 = arith.remui %a0_q3, %c8 : index
      %a0_t3 = arith.muli %a0_c3, %c4096 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c64 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c32768 : index
      %a0_c1 = arith.remui %a0_q1, %c2 : index
      %a0_t1 = arith.muli %a0_c1, %c32768 : index
      %a0_q0 = arith.divui %i, %c65536 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c65536 : index
      %a0_s0 = arith.addi %a0_t4, %a0_t3 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t2 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t1 : index
      %a0_s3 = arith.addi %a0_s2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s3] : memref<134217728xf32>
      memref.store %x0, %buf1[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }
}
