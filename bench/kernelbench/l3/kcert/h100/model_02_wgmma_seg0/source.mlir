module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<2097152xf32>, %s0: memref<536870912xf32>, %s8: memref<4194304xf32>, %s1: memref<32768xf32>, %s2: memref<1073741824xf32>, %s10: memref<4194304xf32>, %s3: memref<32768xf32>, %s4: memref<536870912xf32>, %s11: memref<2097152xf32>, %s5: memref<16384xf32>) {
    %c128 = arith.constant 128 : index
    %c32768 = arith.constant 32768 : index
    %c16384 = arith.constant 16384 : index
    %split_partials_s2 = memref.alloc() : memref<16777216xf32>
    %split_partials_s4 = memref.alloc() : memref<8388608xf32>
    func.call @l3_addmm(%s6, %s0, %s8, %s1, %c128, %c32768, %c16384) {kcert.stage = "s0_addmm"} : (memref<2097152xf32>, memref<536870912xf32>, memref<4194304xf32>, memref<32768xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s8, %s2, %s10, %s3, %c128, %c32768, %c32768) {kcert.stage = "s2_addmm"} : (memref<4194304xf32>, memref<1073741824xf32>, memref<4194304xf32>, memref<32768xf32>, index, index, index) -> ()
    func.call @l3_addmm_1(%s10, %s4, %s11, %s5, %c128, %c16384, %c32768) {kcert.stage = "s4_addmm"} : (memref<4194304xf32>, memref<536870912xf32>, memref<2097152xf32>, memref<16384xf32>, index, index, index) -> ()
    return
  }

  func.func @l3_addmm(%a: memref<2097152xf32>, %b: memref<536870912xf32>, %c: memref<4194304xf32>, %bias: memref<32768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 32768 : index
    %pb = arith.constant 16384 : index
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
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<32768xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_0(%a: memref<4194304xf32>, %b: memref<1073741824xf32>, %c: memref<4194304xf32>, %bias: memref<32768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 32768 : index
    %pb = arith.constant 32768 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<1073741824xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<32768xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_1(%a: memref<4194304xf32>, %b: memref<536870912xf32>, %c: memref<2097152xf32>, %bias: memref<16384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 32768 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<16384xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
