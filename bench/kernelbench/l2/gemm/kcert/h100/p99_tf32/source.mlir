module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %rowmax_partial_outer: index, %rowmax_final_outer: index, %rowsum_partial_outer: index, %rowsum_final_outer: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    %rowmax_p = memref.alloc() : memref<262144xf32>
    %rowmax = memref.alloc() : memref<1024xf32>
    %rowsum_p = memref.alloc() : memref<262144xf32>
    %rowsum = memref.alloc() : memref<1024xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @rowmax_partial(%gemm, %bias, %rowmax_p, %rowmax_partial_outer) {kcert.stage = "rowmax_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<262144xf32>, index) -> ()
    func.call @rowmax_final(%rowmax_p, %rowmax, %rowmax_final_outer) {kcert.stage = "rowmax_final"} : (memref<262144xf32>, memref<1024xf32>, index) -> ()
    func.call @rowsum_partial(%gemm, %bias, %rowmax, %rowsum_p, %rowsum_partial_outer) {kcert.stage = "rowsum_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<1024xf32>, memref<262144xf32>, index) -> ()
    func.call @rowsum_final(%rowsum_p, %rowsum, %rowsum_final_outer) {kcert.stage = "rowsum_final"} : (memref<262144xf32>, memref<1024xf32>, index) -> ()
    func.call @normalize(%gemm, %bias, %rowmax, %rowsum, %out, %scaled_gemm_rows_8192) {kcert.stage = "normalize"} : (memref<8388608xf32>, memref<8192xf32>, memref<1024xf32>, memref<1024xf32>, memref<8388608xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<8388608xf32>, %b: memref<67108864xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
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
          %av = memref.load %a[%a_index] : memref<8388608xf32>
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
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmax_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %rowmax_p: memref<262144xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %z5 = arith.mulf %v4, %f3f3504f3 : f32
          %erf6 = math.erf %z5 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h7 = arith.mulf %v4, %f3f000000 : f32
          %w8 = arith.addf %f3f800000, %erf6 : f32
          %g9 = arith.mulf %h7, %w8 : f32
          %keep = arith.cmpf ole, %g9, %acc : f32
          %next = arith.select %keep, %acc, %g9 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax_p[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmax_final(%rowmax_p: memref<262144xf32>, %rowmax: memref<1024xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowmax_p[%element] : memref<262144xf32>
          %keep = arith.cmpf ole, %x1, %acc : f32
          %next = arith.select %keep, %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %rowmax: memref<1024xf32>, %rowsum_p: memref<262144xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %z5 = arith.mulf %v4, %f3f3504f3 : f32
          %erf6 = math.erf %z5 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h7 = arith.mulf %v4, %f3f000000 : f32
          %w8 = arith.addf %f3f800000, %erf6 : f32
          %g9 = arith.mulf %h7, %w8 : f32
          %grp10 = arith.divui %element, %c8192 : index
          %w11 = memref.load %rowmax[%grp10] : memref<1024xf32>
          %v12 = arith.subf %g9, %w11 : f32
          %exp13 = math.exp %v12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %exp13 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum_p[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_final(%rowsum_p: memref<262144xf32>, %rowsum: memref<1024xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowsum_p[%element] : memref<262144xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %rowmax: memref<1024xf32>, %rowsum: memref<1024xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %z5 = arith.mulf %v4, %f3f3504f3 : f32
      %erf6 = math.erf %z5 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h7 = arith.mulf %v4, %f3f000000 : f32
      %w8 = arith.addf %f3f800000, %erf6 : f32
      %g9 = arith.mulf %h7, %w8 : f32
      %grp10 = arith.divui %i, %c8192 : index
      %w11 = memref.load %rowmax[%grp10] : memref<1024xf32>
      %v12 = arith.subf %g9, %w11 : f32
      %exp13 = math.exp %v12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %w14 = memref.load %rowsum[%grp10] : memref<1024xf32>
      %v15 = arith.divf %exp13, %w14 : f32
      memref.store %v15, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
