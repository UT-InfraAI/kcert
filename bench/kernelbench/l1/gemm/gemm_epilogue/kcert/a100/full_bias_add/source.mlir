module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<4194304xf32>, %b: memref<4194304xf32>, %c: memref<4194304xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) {
    func.call @gemm_epilogue_full(%a, %b, %c, %bias, %active_m, %active_n, %active_k) {kcert.stage = "gemm_epilogue_full"} : (memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<2048xf32>, index, index, index) -> ()
    return
  }

  func.func @gemm_epilogue_full(%a: memref<4194304xf32>, %b: memref<4194304xf32>, %c: memref<4194304xf32>, %bias: memref<2048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 2048 : index
    %pb = arith.constant 2048 : index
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
          %bv = memref.load %b[%b_index] : memref<4194304xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<2048xf32>
        %e_out = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_out, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
