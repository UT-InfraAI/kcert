module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4194304xf32>, %weight: memref<1073741824xf32>, %bias: memref<32768xf32>, %out: memref<128xf32>, %gemm_rows: index, %gemm_k: index, %partial_outer: index, %final_outer: index) {
    %c32768 = arith.constant 32768 : index
    %gemm = memref.alloc() : memref<4194304xf32>
    %partial = memref.alloc() : memref<32768xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c32768, %gemm_k) {kcert.stage = "gemm"} : (memref<4194304xf32>, memref<1073741824xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @partial(%gemm, %bias, %partial, %partial_outer) {kcert.stage = "partial"} : (memref<4194304xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @final(%partial, %out, %final_outer) {kcert.stage = "final"} : (memref<32768xf32>, memref<128xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<4194304xf32>, %b: memref<1073741824xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 32768 : index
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
          %bv = memref.load %b[%b_index] : memref<1073741824xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @partial(%gemm: memref<4194304xf32>, %bias: memref<32768xf32>, %partial: memref<32768xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c32768 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c128 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<4194304xf32>
          %col2 = arith.remui %element, %c32768 : index
          %w3 = memref.load %bias[%col2] : memref<32768xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %neg5 = arith.cmpf ogt, %f00000000, %v4 : f32
          %m6 = arith.mulf %v4, %fbf800000 : f32
          %t7 = arith.select %neg5, %v4, %m6 : f32
          %s8 = math.exp %t7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %d9 = arith.addf %f3f800000, %s8 : f32
          %num10 = arith.select %neg5, %s8, %f3f800000 : f32
          %sg11 = arith.divf %num10, %d9 : f32
          %next = arith.addf %acc, %sg11 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %partial[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @final(%partial: memref<32768xf32>, %out: memref<128xf32>, %outer: index) {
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
          %x1 = memref.load %partial[%element] : memref<32768xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %out[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
