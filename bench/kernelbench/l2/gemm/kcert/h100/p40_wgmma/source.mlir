module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %weight: memref<16777216xf32>, %bias: memref<4096xf32>, %out: memref<67108864xf32>, %gemm_rows: index, %gemm_k: index) {
    %c4096 = arith.constant 4096 : index
    %scaled_gemm_rows_4096 = arith.muli %gemm_rows, %c4096 : index
    %gemm = memref.alloc() : memref<67108864xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c4096, %gemm_k) {kcert.stage = "gemm"} : (memref<67108864xf32>, memref<16777216xf32>, memref<67108864xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %out, %scaled_gemm_rows_4096) {kcert.stage = "epilogue"} : (memref<67108864xf32>, memref<4096xf32>, memref<67108864xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<67108864xf32>, %b: memref<16777216xf32>, %c: memref<67108864xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 4096 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<67108864xf32>
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<67108864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @epilogue(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %out: memref<67108864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<67108864xf32>
      %col2 = arith.remui %i, %c4096 : index
      %w3 = memref.load %bias[%col2] : memref<4096xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %v5 = arith.mulf %v4, %f3f000000 : f32
      %v6 = arith.addf %v5, %v4 : f32
      memref.store %v6, %out[%i] : memref<67108864xf32>
    } {kcert.id = "elem"}
    return
  }
}
