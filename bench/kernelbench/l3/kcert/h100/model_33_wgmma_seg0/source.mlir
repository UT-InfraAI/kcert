module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<4194304xf32>, %s4: memref<4194304xf32>, %s5: memref<4194304xf32>, %s7: memref<8388608xf32>, %s0: memref<536870912xf32>, %s9: memref<4194304xf32>, %s1: memref<16384xf32>, %s2: memref<134217728xf32>, %s10: memref<2097152xf32>, %s3: memref<8192xf32>) {
    %c4194304 = arith.constant 4194304 : index
    %c8388608 = arith.constant 8388608 : index
    %c256 = arith.constant 256 : index
    %c16384 = arith.constant 16384 : index
    %c32768 = arith.constant 32768 : index
    %c8192 = arith.constant 8192 : index
    %split_partials_s2 = memref.alloc() : memref<16777216xf32>
    func.call @tensor_op(%s6, %s4, %c4194304) {kcert.stage = "s0_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @cat(%s5, %s4, %s7, %c8388608) {kcert.stage = "s1_archived_cat"} : (memref<4194304xf32>, memref<4194304xf32>, memref<8388608xf32>, index) -> ()
    func.call @l3_addmm(%s7, %s0, %s9, %s1, %c256, %c16384, %c32768) {kcert.stage = "s2_addmm"} : (memref<8388608xf32>, memref<536870912xf32>, memref<4194304xf32>, memref<16384xf32>, index, index, index) -> ()
    func.call @l3_addmm_0(%s9, %s2, %s10, %s3, %c256, %c8192, %c16384) {kcert.stage = "s4_addmm"} : (memref<4194304xf32>, memref<134217728xf32>, memref<2097152xf32>, memref<8192xf32>, index, index, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<4194304xf32>, %in_1: memref<4194304xf32>, %output: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c1 = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c32768 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c32768 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c16384 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c16384 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<4194304xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c16384 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c16384 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<4194304xf32>
      %lt0 = arith.cmpi ult, %c, %c16384 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<8388608xf32>, %b: memref<536870912xf32>, %c: memref<4194304xf32>, %bias: memref<16384xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 32768 : index
    %initial = arith.constant 0.0 : f32
    %k0_f0 = arith.constant 0x00000000 : f32
    %k0_f1 = arith.constant 0x3F800000 : f32
    %k0_f2 = arith.constant 0x40000000 : f32
    %k0_fm2 = arith.constant 0xC0000000 : f32
    %k0_fm1 = arith.constant 0xBF800000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<8388608xf32>
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<16384xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %t0_t_n = arith.cmpf ogt, %k0_f0, %e_v : f32
        %t0_t_d = arith.mulf %e_v, %k0_f2 : f32
        %t0_t_m = arith.mulf %e_v, %k0_fm2 : f32
        %t0_t_t = arith.select %t0_t_n, %t0_t_d, %t0_t_m : f32
        %t0_t_e = math.exp %t0_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %t0_t_a = arith.subf %k0_f1, %t0_t_e : f32
        %t0_t_b = arith.addf %k0_f1, %t0_t_e : f32
        %t0_t_q = arith.divf %t0_t_a, %t0_t_b : f32
        %t0_t_f = arith.mulf %t0_t_q, %k0_fm1 : f32
        %tail0 = arith.select %t0_t_n, %t0_t_f, %t0_t_q : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %tail0, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm_0(%a: memref<4194304xf32>, %b: memref<134217728xf32>, %c: memref<2097152xf32>, %bias: memref<8192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<134217728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<8192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
