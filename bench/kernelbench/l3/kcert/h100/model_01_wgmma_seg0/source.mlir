module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<2097152xf32>, %s0: memref<268435456xf32>, %s8: memref<2097152xf32>, %s1: memref<16384xf32>, %s2: memref<268435456xf32>, %s10: memref<2097152xf32>, %s3: memref<16384xf32>, %s4: memref<134217728xf32>, %s11: memref<1048576xf32>, %s5: memref<8192xf32>) {
    %c128 = arith.constant 128 : index
    %c16384 = arith.constant 16384 : index
    %c8192 = arith.constant 8192 : index
    func.call @l3_addmm(%s6, %s0, %s8, %s1, %c128, %c16384, %c16384) {kcert.stage = "s0_addmm"} : (memref<2097152xf32>, memref<268435456xf32>, memref<2097152xf32>, memref<16384xf32>, index, index, index) -> ()
    func.call @l3_addmm(%s8, %s2, %s10, %s3, %c128, %c16384, %c16384) {kcert.stage = "s2_addmm"} : (memref<2097152xf32>, memref<268435456xf32>, memref<2097152xf32>, memref<16384xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s10, %s4, %s11, %s5, %c128, %c8192, %c16384) {kcert.stage = "s4_addmm"} : (memref<2097152xf32>, memref<134217728xf32>, memref<1048576xf32>, memref<8192xf32>, index, index, index) -> ()
    return
  }

  func.func @l3_addmm(%a: memref<2097152xf32>, %b: memref<268435456xf32>, %c: memref<2097152xf32>, %bias: memref<16384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 16384 : index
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
          %bv = memref.load %b[%b_index] : memref<268435456xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<16384xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_0(%a: memref<2097152xf32>, %b: memref<134217728xf32>, %c: memref<1048576xf32>, %bias: memref<8192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 16384 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<134217728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<8192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
