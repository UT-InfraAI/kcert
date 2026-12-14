module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s13: memref<50331648xf32>, %s0: memref<768xf32>, %s1: memref<768xf32>, %s2: memref<1769472xf32>, %s3: memref<2304xf32>, %s12: memref<1048576xf32>, %s4: memref<589824xf32>, %s5: memref<768xf32>, %s6: memref<768xf32>, %s7: memref<768xf32>, %s8: memref<2359296xf32>, %s9: memref<3072xf32>, %s10: memref<2359296xf32>, %s11: memref<768xf32>, %s43: memref<50331648xf32>) {
    %c65536 = arith.constant 65536 : index
    %c50331648 = arith.constant 50331648 : index
    %c2304 = arith.constant 2304 : index
    %c768 = arith.constant 768 : index
    %c0 = arith.constant 0 : index
    %c524288 = arith.constant 524288 : index
    %c512 = arith.constant 512 : index
    %c96 = arith.constant 96 : index
    %c262144 = arith.constant 262144 : index
    %c268435456 = arith.constant 268435456 : index
    %c1536 = arith.constant 1536 : index
    %c3072 = arith.constant 3072 : index
    %c201326592 = arith.constant 201326592 : index
    %s15 = memref.alloc() : memref<65536xf32>
    %s16 = memref.alloc() : memref<65536xf32>
    %s14 = memref.alloc() : memref<50331648xf32>
    %s17 = memref.alloc() : memref<150994944xf32>
    %s18 = memref.alloc() : memref<50331648xf32>
    %s19 = memref.alloc() : memref<50331648xf32>
    %s20 = memref.alloc() : memref<268435456xf32>
    %s22 = memref.alloc() : memref<262144xi8>
    %s21 = memref.alloc() : memref<268435456xf32>
    %s23 = memref.alloc() : memref<268435456xf32>
    %s24 = memref.alloc() : memref<268435456xf32>
    %s25 = memref.alloc() : memref<50331648xf32>
    %s26 = memref.alloc() : memref<50331648xf32>
    %s27 = memref.alloc() : memref<50331648xf32>
    %s28 = memref.alloc() : memref<50331648xf32>
    %s29 = memref.alloc() : memref<50331648xf32>
    %s31 = memref.alloc() : memref<65536xf32>
    %s32 = memref.alloc() : memref<65536xf32>
    %s30 = memref.alloc() : memref<50331648xf32>
    %s33 = memref.alloc() : memref<201326592xf32>
    %s34 = memref.alloc() : memref<201326592xf32>
    %s35 = memref.alloc() : memref<201326592xf32>
    %s36 = memref.alloc() : memref<201326592xf32>
    %s37 = memref.alloc() : memref<201326592xf32>
    %s38 = memref.alloc() : memref<201326592xf32>
    %s39 = memref.alloc() : memref<201326592xf32>
    %s40 = memref.alloc() : memref<201326592xf32>
    %s41 = memref.alloc() : memref<201326592xf32>
    %s42 = memref.alloc() : memref<50331648xf32>
    %sv_s17_0 = memref.subview %s17[%c0][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    %sv_s17_768 = memref.subview %s17[%c768][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    %sv_s12_0 = memref.subview %s12[%c0][523776][1] : memref<1048576xf32> to memref<523776xf32, strided<[1], offset: ?>>
    %sv_s17_1536 = memref.subview %s17[%c1536][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    func.call @layernorm_stats(%s13, %s15, %s16, %c65536) {kcert.stage = "s0_native_layer_norm"} : (memref<50331648xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @layernorm_apply(%s13, %s0, %s1, %s15, %s16, %s14, %c50331648) {kcert.stage = "s1_native_layer_norm"} : (memref<50331648xf32>, memref<768xf32>, memref<768xf32>, memref<65536xf32>, memref<65536xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials(%s14, %s2, %s17, %s3, %c65536, %c2304, %c768) {kcert.stage = "s2_addmm"} : (memref<50331648xf32>, memref<1769472xf32>, memref<150994944xf32>, memref<2304xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s17_0, %s18, %c50331648) {kcert.stage = "s3_clone"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s17_768, %s19, %c50331648) {kcert.stage = "s4_clone"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @l3_bmm(%s18, %s19, %s20, %c524288, %c512, %c96) {kcert.stage = "s5_bmm"} : (memref<50331648xf32>, memref<50331648xf32>, memref<268435456xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s12_0, %s22, %c262144) {kcert.stage = "s6_eq_Scalar"} : (memref<523776xf32, strided<[1], offset: ?>>, memref<262144xi8>, index) -> ()
    func.call @tensor_op_2(%s20, %s21, %c268435456) {kcert.stage = "s7_mul_Tensor"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @tensor_op_3(%s21, %s22, %s23, %c268435456) {kcert.stage = "s8_masked_fill_Scalar"} : (memref<268435456xf32>, memref<262144xi8>, memref<268435456xf32>, index) -> ()
    func.call @softmax_row(%s23, %s24, %c524288) {kcert.stage = "s9_softmax"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @tensor_op(%sv_s17_1536, %s25, %c50331648) {kcert.stage = "s11_clone"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @l3_bmm_0(%s24, %s25, %s26, %c524288, %c96, %c512) {kcert.stage = "s12_bmm"} : (memref<268435456xf32>, memref<50331648xf32>, memref<50331648xf32>, index, index, index) -> ()
    func.call @tensor_op_4(%s26, %s27, %c50331648) {kcert.stage = "s13_clone"} : (memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials_0(%s27, %s4, %s28, %s5, %c65536, %c768, %c768) {kcert.stage = "s14_addmm"} : (memref<50331648xf32>, memref<589824xf32>, memref<50331648xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s13, %s28, %s29, %c50331648) {kcert.stage = "s15_add_Tensor"} : (memref<50331648xf32>, memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @layernorm_stats(%s29, %s31, %s32, %c65536) {kcert.stage = "s16_native_layer_norm"} : (memref<50331648xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @layernorm_apply(%s29, %s6, %s7, %s31, %s32, %s30, %c50331648) {kcert.stage = "s17_native_layer_norm"} : (memref<50331648xf32>, memref<768xf32>, memref<768xf32>, memref<65536xf32>, memref<65536xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials_1(%s30, %s8, %s33, %s9, %c65536, %c3072, %c768) {kcert.stage = "s18_addmm"} : (memref<50331648xf32>, memref<2359296xf32>, memref<201326592xf32>, memref<3072xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s33, %s34, %c201326592) {kcert.stage = "s19_mul_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_7(%s33, %s35, %c201326592) {kcert.stage = "s20_pow_Tensor_Scalar"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_8(%s35, %s36, %c201326592) {kcert.stage = "s21_mul_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_9(%s33, %s36, %s37, %c201326592) {kcert.stage = "s22_add_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_10(%s37, %s38, %c201326592) {kcert.stage = "s23_mul_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_11(%s38, %s39, %c201326592) {kcert.stage = "s24_tanh"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_12(%s39, %s40, %c201326592) {kcert.stage = "s25_add_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_13(%s34, %s40, %s41, %c201326592) {kcert.stage = "s26_mul_Tensor"} : (memref<201326592xf32>, memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @split_partials_2(%s41, %s10, %s42, %s11, %c65536, %c768, %c3072) {kcert.stage = "s27_addmm"} : (memref<201326592xf32>, memref<2359296xf32>, memref<50331648xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s29, %s42, %s43, %c50331648) {kcert.stage = "s28_add_Tensor"} : (memref<50331648xf32>, memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    return
  }

  func.func @layernorm_stats(%x: memref<50331648xf32>, %mean: memref<65536xf32>, %inverse: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 768 : index
    %positive_zero = arith.constant 0x00000000 : f32
    %width_word = arith.constant 0x44400000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %count step %one {
      %base = arith.muli %row, %columns : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {
          %s_index = arith.addi %base, %k : index
          %s_value = memref.load %x[%s_index] : memref<50331648xf32>
          %s_next = arith.addf %acc, %s_value : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean_word = arith.divf %sum, %width_word : f32
        %squares = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {
          %q_index = arith.addi %base, %k : index
          %q_value = memref.load %x[%q_index] : memref<50331648xf32>
          %q_delta = arith.subf %q_value, %mean_word : f32
          %q_square = arith.mulf %q_delta, %q_delta : f32
          %q_next = arith.addf %acc, %q_square : f32
          scf.yield %q_next : f32
        } {kcert.id = "loop0.0.1"}
        %variance = arith.divf %squares, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse_word = arith.divf %unit, %root : f32
        %slot_index = arith.addi %row, %slot : index
        memref.store %mean_word, %mean[%slot_index] : memref<65536xf32>
        memref.store %inverse_word, %inverse[%slot_index] : memref<65536xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @layernorm_apply(%x: memref<50331648xf32>, %gamma: memref<768xf32>, %beta: memref<768xf32>, %mean: memref<65536xf32>, %inverse: memref<65536xf32>, %y: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 768 : index
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %columns : index
      %column = arith.remui %i, %columns : index
      %value = memref.load %x[%i] : memref<50331648xf32>
      %mean_word = memref.load %mean[%row] : memref<65536xf32>
      %delta = arith.subf %value, %mean_word : f32
      %inverse_word = memref.load %inverse[%row] : memref<65536xf32>
      %normalized = arith.mulf %delta, %inverse_word : f32
      %weight = memref.load %gamma[%column] : memref<768xf32>
      %scaled = arith.mulf %normalized, %weight : f32
      %bias = memref.load %beta[%column] : memref<768xf32>
      %result = arith.addf %scaled, %bias : f32
      memref.store %result, %y[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<50331648xf32>, %b: memref<1769472xf32>, %c: memref<150994944xf32>, %bias: memref<2304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 2304 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<1769472xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<2304xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<150994944xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<150993408xf32, strided<[1], offset: ?>>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c2304 = arith.constant 2304 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    %c1179648 = arith.constant 1179648 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c96 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c96 : index
      %a0_c2 = arith.remui %a0_q2, %c512 : index
      %a0_t2 = arith.muli %a0_c2, %c2304 : index
      %a0_q1 = arith.divui %i, %c49152 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c1179648 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<150993408xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<150993408xf32, strided<[1], offset: ?>>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c2304 = arith.constant 2304 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    %c1179648 = arith.constant 1179648 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c512 : index
      %a0_t3 = arith.muli %a0_c3, %c2304 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c96 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c49152 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c1179648 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<150993408xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<50331648xf32>, %b: memref<50331648xf32>, %c: memref<268435456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 512 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 49152 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<50331648xf32>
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
        memref.store %dot, %c[%c_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<523776xf32, strided<[1], offset: ?>>, %buf1: memref<262144xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %fc = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c512 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c512 : index
      %a0_t2 = arith.muli %a0_c2, %c1024 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %x0 = memref.load %buf0[%a0_s0] : memref<523776xf32, strided<[1], offset: ?>>
      %lo = arith.cmpf ole, %x0, %fc : f32
      %hi = arith.cmpf ole, %fc, %x0 : f32
      %p = arith.andi %lo, %hi : i1
      %r = arith.extui %p : i1 to i8
      memref.store %r, %buf1[%i] : memref<262144xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<268435456xf32>, %buf1: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3DD105EC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<268435456xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<268435456xf32>, %buf1: memref<262144xi8>, %buf2: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %fv = arith.constant 0xFF800000 : f32
    %zb = arith.constant 0 : i8
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<268435456xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c512 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c512 : index
      %a1_c2 = arith.remui %a1_q2, %c512 : index
      %a1_t2 = arith.muli %a1_c2, %c512 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<262144xi8>
      %m = arith.cmpi ne, %x1, %zb : i8
      %r = arith.select %m, %fv, %x0 : f32
      memref.store %r, %buf2[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row(%x: memref<268435456xf32>, %y: memref<268435456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<268435456xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<268435456xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<268435456xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<268435456xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<268435456xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<268435456xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<268435456xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<268435456xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<268435456xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<268435456xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<268435456xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<268435456xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<268435456xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<268435456xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<268435456xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<268435456xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip16_0 = arith.addi %pstep_base, %col16 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<268435456xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip17_0 = arith.addi %pstep_base, %col17 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<268435456xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip18_0 = arith.addi %pstep_base, %col18 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<268435456xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip19_0 = arith.addi %pstep_base, %col19 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<268435456xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip20_0 = arith.addi %pstep_base, %col20 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<268435456xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip21_0 = arith.addi %pstep_base, %col21 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<268435456xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip22_0 = arith.addi %pstep_base, %col22 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<268435456xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip23_0 = arith.addi %pstep_base, %col23 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<268435456xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip24_0 = arith.addi %pstep_base, %col24 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<268435456xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip25_0 = arith.addi %pstep_base, %col25 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<268435456xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip26_0 = arith.addi %pstep_base, %col26 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<268435456xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip27_0 = arith.addi %pstep_base, %col27 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<268435456xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip28_0 = arith.addi %pstep_base, %col28 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<268435456xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip29_0 = arith.addi %pstep_base, %col29 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<268435456xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip30_0 = arith.addi %pstep_base, %col30 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<268435456xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip31_0 = arith.addi %pstep_base, %col31 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<268435456xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0, %np16_0, %np17_0, %np18_0, %np19_0, %np20_0, %np21_0, %np22_0, %np23_0, %np24_0, %np25_0, %np26_0, %np27_0, %np28_0, %np29_0, %np30_0, %np31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<268435456xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<268435456xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<268435456xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<268435456xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<268435456xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<268435456xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<268435456xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<268435456xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<268435456xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<268435456xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<268435456xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<268435456xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<268435456xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<268435456xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<268435456xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<268435456xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq16_0 = arith.addi %qstep_base, %col16 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<268435456xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq17_0 = arith.addi %qstep_base, %col17 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<268435456xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq18_0 = arith.addi %qstep_base, %col18 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<268435456xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq19_0 = arith.addi %qstep_base, %col19 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<268435456xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq20_0 = arith.addi %qstep_base, %col20 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<268435456xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq21_0 = arith.addi %qstep_base, %col21 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<268435456xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq22_0 = arith.addi %qstep_base, %col22 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<268435456xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq23_0 = arith.addi %qstep_base, %col23 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<268435456xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq24_0 = arith.addi %qstep_base, %col24 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<268435456xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq25_0 = arith.addi %qstep_base, %col25 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<268435456xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq26_0 = arith.addi %qstep_base, %col26 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<268435456xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq27_0 = arith.addi %qstep_base, %col27 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<268435456xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq28_0 = arith.addi %qstep_base, %col28 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<268435456xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq29_0 = arith.addi %qstep_base, %col29 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<268435456xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq30_0 = arith.addi %qstep_base, %col30 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<268435456xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq31_0 = arith.addi %qstep_base, %col31 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<268435456xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0, %nq16_0, %nq17_0, %nq18_0, %nq19_0, %nq20_0, %nq21_0, %nq22_0, %nq23_0, %nq24_0, %nq25_0, %nq26_0, %nq27_0, %nq28_0, %nq29_0, %nq30_0, %nq31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %inverse = arith.divf %unit, %st4_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<268435456xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<268435456xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @l3_bmm_0(%a: memref<268435456xf32>, %b: memref<50331648xf32>, %c: memref<50331648xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 96 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 49152 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<268435456xf32>
          %bv = memref.load %b[%b_index] : memref<50331648xf32>
          %ahb = arith.bitcast %av : f32 to i32
          %ahm = arith.andi %ahb, %magnitude : i32
          %ahn = arith.cmpi ugt, %ahm, %infinity : i32
          %aha = arith.addi %ahb, %half : i32
          %ahk = arith.andi %aha, %keep : i32
          %ahs = arith.select %ahn, %canonical, %ahk : i32
          %ah = arith.bitcast %ahs : i32 to f32
          %ad = arith.subf %av, %ah : f32
          %alb = arith.bitcast %ad : f32 to i32
          %alm = arith.andi %alb, %magnitude : i32
          %aln = arith.cmpi ugt, %alm, %infinity : i32
          %ala = arith.addi %alb, %half : i32
          %alk = arith.andi %ala, %keep : i32
          %als = arith.select %aln, %canonical, %alk : i32
          %al = arith.bitcast %als : i32 to f32
          %bhb = arith.bitcast %bv : f32 to i32
          %bhm = arith.andi %bhb, %magnitude : i32
          %bhn = arith.cmpi ugt, %bhm, %infinity : i32
          %bha = arith.addi %bhb, %half : i32
          %bhk = arith.andi %bha, %keep : i32
          %bhs = arith.select %bhn, %canonical, %bhk : i32
          %bh = arith.bitcast %bhs : i32 to f32
          %bd = arith.subf %bv, %bh : f32
          %blb = arith.bitcast %bd : f32 to i32
          %blm = arith.andi %blb, %magnitude : i32
          %bln = arith.cmpi ugt, %blm, %infinity : i32
          %bla = arith.addi %blb, %half : i32
          %blk = arith.andi %bla, %keep : i32
          %bls = arith.select %bln, %canonical, %blk : i32
          %bl = arith.bitcast %bls : i32 to f32
          %t1 = math.fma %al, %bh, %carry : f32
          %t2 = math.fma %ah, %bl, %t1 : f32
          %next = math.fma %ah, %bh, %t2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<50331648xf32>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c768 = arith.constant 768 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c96 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c96 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c49152 : index
      %a0_q1 = arith.divui %i, %c768 : index
      %a0_c1 = arith.remui %a0_q1, %c512 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c393216 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<50331648xf32>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<50331648xf32>, %b: memref<589824xf32>, %c: memref<50331648xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<589824xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<50331648xf32>, %buf1: memref<50331648xf32>, %buf2: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<50331648xf32>
      %x1 = memref.load %buf1[%i] : memref<50331648xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<50331648xf32>, %b: memref<2359296xf32>, %c: memref<201326592xf32>, %bias: memref<3072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 3072 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<3072xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<201326592xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %p_s = arith.mulf %x0, %x0 : f32
      %r = arith.mulf %p_s, %x0 : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3D372713 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_9(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %buf2: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %x1 = memref.load %buf1[%i] : memref<201326592xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_10(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F4C422A : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_11(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %f2 = arith.constant 0x40000000 : f32
    %fm2 = arith.constant 0xC0000000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %t_n = arith.cmpf ogt, %f0, %x0 : f32
      %t_d = arith.mulf %x0, %f2 : f32
      %t_m = arith.mulf %x0, %fm2 : f32
      %t_t = arith.select %t_n, %t_d, %t_m : f32
      %t_e = math.exp %t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t_a = arith.subf %f1, %t_e : f32
      %t_b = arith.addf %f1, %t_e : f32
      %t_q = arith.divf %t_a, %t_b : f32
      %t_f = arith.mulf %t_q, %fm1 : f32
      %r = arith.select %t_n, %t_f, %t_q : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_12(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.addf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_13(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %buf2: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %x1 = memref.load %buf1[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<201326592xf32>, %b: memref<2359296xf32>, %c: memref<50331648xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3072 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 3072 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<201326592xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
