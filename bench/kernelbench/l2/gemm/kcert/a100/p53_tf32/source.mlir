module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %out: memref<16777216xf32>, %gemm_rows: index, %gemm_k: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<16777216xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<16777216xf32>, memref<67108864xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %out, %scaled_gemm_rows_8192) {kcert.stage = "epilogue"} : (memref<16777216xf32>, memref<8192xf32>, memref<16777216xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<16777216xf32>, %b: memref<67108864xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 8192 : index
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
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<16777216xf32>
          %bv = memref.load %b[%b_index] : memref<67108864xf32>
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
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @epilogue(%gemm: memref<16777216xf32>, %bias: memref<8192xf32>, %out: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<16777216xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %v5 = arith.mulf %v4, %f3f000000 : f32
      %p6 = arith.cmpf ole, %v5, %fc0000000 : f32
      %v7 = arith.select %p6, %fc0000000, %v5 : f32
      %p8 = arith.cmpf ole, %f40000000, %v7 : f32
      %v9 = arith.select %p8, %f40000000, %v7 : f32
      %z10 = arith.mulf %v9, %f3f3504f3 : f32
      %erf11 = math.erf %z10 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h12 = arith.mulf %v9, %f3f000000 : f32
      %w13 = arith.addf %f3f800000, %erf11 : f32
      %g14 = arith.mulf %h12, %w13 : f32
      memref.store %g14, %out[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }
}
