module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4194304xf32>, %weight: memref<1073741824xf32>, %bias: memref<32768xf32>, %out: memref<4194304xf32>, %gemm_rows: index, %gemm_k: index) {
    %c32768 = arith.constant 32768 : index
    %scaled_gemm_rows_32768 = arith.muli %gemm_rows, %c32768 : index
    %gemm = memref.alloc() : memref<4194304xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c32768, %gemm_k) {kcert.stage = "gemm"} : (memref<4194304xf32>, memref<1073741824xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %out, %scaled_gemm_rows_32768) {kcert.stage = "epilogue"} : (memref<4194304xf32>, memref<32768xf32>, memref<4194304xf32>, index) -> ()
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

  func.func @epilogue(%gemm: memref<4194304xf32>, %bias: memref<32768xf32>, %out: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<4194304xf32>
      %col2 = arith.remui %i, %c32768 : index
      %w3 = memref.load %bias[%col2] : memref<32768xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %neg5 = arith.cmpf ogt, %f00000000, %v4 : f32
      %m6 = arith.mulf %v4, %fbf800000 : f32
      %t7 = arith.select %neg5, %v4, %m6 : f32
      %s8 = math.exp %t7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d9 = arith.addf %f3f800000, %s8 : f32
      %num10 = arith.select %neg5, %s8, %f3f800000 : f32
      %sg11 = arith.divf %num10, %d9 : f32
      %v12 = arith.mulf %v4, %sg11 : f32
      %v13 = arith.mulf %v12, %f40000000 : f32
      memref.store %v13, %out[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }
}
