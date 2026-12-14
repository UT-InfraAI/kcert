module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<33554432xf32>, %b: memref<1572864xf32>, %c: memref<12582912xf32>, %active_m: index, %active_n: index, %active_k: index) {
    func.call @kernelbench_3d_tensor_matmul(%a, %b, %c, %active_m, %active_n, %active_k) {kcert.stage = "kernelbench_3d_tensor_matmul"} : (memref<33554432xf32>, memref<1572864xf32>, memref<12582912xf32>, index, index, index) -> ()
    return
  }

  func.func @kernelbench_3d_tensor_matmul(%a: memref<33554432xf32>, %b: memref<1572864xf32>, %c: memref<12582912xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 768 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<33554432xf32>
          %bv = memref.load %b[%b_index] : memref<1572864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<12582912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
