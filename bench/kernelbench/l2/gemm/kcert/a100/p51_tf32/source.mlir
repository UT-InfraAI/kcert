module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %subtract: memref<8192xf32>, %out: memref<16777216xf32>, %gemm_rows: index, %gemm_k: index, %partial_outer: index, %final_outer: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<16777216xf32>
    %partial = memref.alloc() : memref<524288xf32>
    %g = memref.alloc() : memref<2048xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<16777216xf32>, memref<67108864xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @partial(%gemm, %bias, %subtract, %partial, %partial_outer) {kcert.stage = "partial"} : (memref<16777216xf32>, memref<8192xf32>, memref<8192xf32>, memref<524288xf32>, index) -> ()
    func.call @final(%partial, %g, %final_outer) {kcert.stage = "final"} : (memref<524288xf32>, memref<2048xf32>, index) -> ()
    func.call @residual(%x, %g, %out, %scaled_gemm_rows_8192) {kcert.stage = "residual"} : (memref<16777216xf32>, memref<2048xf32>, memref<16777216xf32>, index) -> ()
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

  func.func @partial(%gemm: memref<16777216xf32>, %bias: memref<8192xf32>, %subtract: memref<8192xf32>, %partial: memref<524288xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<16777216xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %w5 = memref.load %subtract[%col2] : memref<8192xf32>
          %v6 = arith.subf %v4, %w5 : f32
          %next = arith.addf %acc, %v6 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %partial[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @final(%partial: memref<524288xf32>, %g: memref<2048xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f46000000 = arith.constant 0x46000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %partial[%element] : memref<524288xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %v2 = arith.divf %total, %f46000000 : f32
        %z3 = arith.mulf %v2, %f3f3504f3 : f32
        %erf4 = math.erf %z3 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
        %h5 = arith.mulf %v2, %f3f000000 : f32
        %w6 = arith.addf %f3f800000, %erf4 : f32
        %g7 = arith.mulf %h5, %w6 : f32
        memref.store %g7, %g[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @residual(%x: memref<16777216xf32>, %g: memref<2048xf32>, %out: memref<16777216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %x[%i] : memref<16777216xf32>
      %grp2 = arith.divui %i, %c8192 : index
      %w3 = memref.load %g[%grp2] : memref<2048xf32>
      %v4 = arith.addf %w1, %w3 : f32
      memref.store %v4, %out[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }
}
