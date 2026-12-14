module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s34: memref<8388608xf32>, %s0: memref<8388608xf32>, %s36: memref<1048576xf32>, %s1: memref<1024xf32>, %s2: memref<1048576xf32>, %s38: memref<1048576xf32>, %s3: memref<1024xf32>, %s4: memref<1048576xf32>, %s40: memref<1048576xf32>, %s5: memref<1024xf32>, %s6: memref<1048576xf32>, %s42: memref<1048576xf32>, %s7: memref<1024xf32>, %s8: memref<1048576xf32>, %s44: memref<1048576xf32>, %s9: memref<1024xf32>, %s10: memref<1048576xf32>, %s46: memref<1048576xf32>, %s11: memref<1024xf32>, %s12: memref<1048576xf32>, %s48: memref<1048576xf32>, %s13: memref<1024xf32>, %s14: memref<1048576xf32>, %s50: memref<1048576xf32>, %s15: memref<1024xf32>, %s16: memref<1048576xf32>, %s52: memref<1048576xf32>, %s17: memref<1024xf32>, %s18: memref<1048576xf32>, %s54: memref<1048576xf32>, %s19: memref<1024xf32>, %s20: memref<1048576xf32>, %s56: memref<1048576xf32>, %s21: memref<1024xf32>, %s22: memref<1048576xf32>, %s58: memref<1048576xf32>, %s23: memref<1024xf32>, %s24: memref<1048576xf32>, %s60: memref<1048576xf32>, %s25: memref<1024xf32>, %s26: memref<1048576xf32>, %s62: memref<1048576xf32>, %s27: memref<1024xf32>, %s28: memref<1048576xf32>, %s64: memref<1048576xf32>, %s29: memref<1024xf32>, %s30: memref<1048576xf32>, %s66: memref<1048576xf32>, %s31: memref<1024xf32>, %s32: memref<8388608xf32>, %s67: memref<8388608xf32>, %s33: memref<8192xf32>) {
    %c1024 = arith.constant 1024 : index
    %c8192 = arith.constant 8192 : index
    func.call @l3_addmm(%s34, %s0, %s36, %s1, %c1024, %c1024, %c8192) {kcert.stage = "s0_addmm"} : (memref<8388608xf32>, memref<8388608xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s36, %s2, %s38, %s3, %c1024, %c1024, %c1024) {kcert.stage = "s2_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s38, %s4, %s40, %s5, %c1024, %c1024, %c1024) {kcert.stage = "s4_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s40, %s6, %s42, %s7, %c1024, %c1024, %c1024) {kcert.stage = "s6_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s42, %s8, %s44, %s9, %c1024, %c1024, %c1024) {kcert.stage = "s8_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s44, %s10, %s46, %s11, %c1024, %c1024, %c1024) {kcert.stage = "s10_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s46, %s12, %s48, %s13, %c1024, %c1024, %c1024) {kcert.stage = "s12_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s48, %s14, %s50, %s15, %c1024, %c1024, %c1024) {kcert.stage = "s14_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s50, %s16, %s52, %s17, %c1024, %c1024, %c1024) {kcert.stage = "s16_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s52, %s18, %s54, %s19, %c1024, %c1024, %c1024) {kcert.stage = "s18_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s54, %s20, %s56, %s21, %c1024, %c1024, %c1024) {kcert.stage = "s20_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s56, %s22, %s58, %s23, %c1024, %c1024, %c1024) {kcert.stage = "s22_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s58, %s24, %s60, %s25, %c1024, %c1024, %c1024) {kcert.stage = "s24_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s60, %s26, %s62, %s27, %c1024, %c1024, %c1024) {kcert.stage = "s26_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s62, %s28, %s64, %s29, %c1024, %c1024, %c1024) {kcert.stage = "s28_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s64, %s30, %s66, %s31, %c1024, %c1024, %c1024) {kcert.stage = "s30_addmm"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @l3_addmm_1(%s66, %s32, %s67, %s33, %c1024, %c8192, %c1024) {kcert.stage = "s32_addmm"} : (memref<1048576xf32>, memref<8388608xf32>, memref<8388608xf32>, memref<8192xf32>, index, index, index) -> ()
    return
  }

  func.func @l3_addmm(%a: memref<8388608xf32>, %b: memref<8388608xf32>, %c: memref<1048576xf32>, %bias: memref<1024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 8192 : index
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
          %av = memref.load %a[%a_index] : memref<8388608xf32>
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1024xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_0(%a: memref<1048576xf32>, %b: memref<1048576xf32>, %c: memref<1048576xf32>, %bias: memref<1024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 1024 : index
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
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1024xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_1(%a: memref<1048576xf32>, %b: memref<8388608xf32>, %c: memref<8388608xf32>, %bias: memref<8192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<8192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
