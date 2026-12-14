module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16777216xf32>, %at: memref<16777216xf32>, %b: memref<33554432xf32>, %c: memref<8388608xf32>) {
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c8192 = arith.constant 8192 : index
    func.call @transpose_a(%a, %at) {kcert.stage = "transpose_a"} : (memref<16777216xf32>, memref<16777216xf32>) -> ()
    func.call @gemm(%at, %b, %c, %c2048, %c4096, %c8192) {kcert.stage = "gemm"} : (memref<16777216xf32>, memref<33554432xf32>, memref<8388608xf32>, index, index, index) -> ()
    return
  }

  func.func @transpose_a(%a: memref<16777216xf32>, %at: memref<16777216xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16777216 = arith.constant 16777216 : index
    %c8192 = arith.constant 8192 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %c16777216 step %one {
      %row = arith.divui %i, %c8192 : index
      %col = arith.remui %i, %c8192 : index
      %cb = arith.muli %col, %c2048 : index
      %addr = arith.addi %cb, %row : index
      %v = memref.load %a[%addr] : memref<16777216xf32>
      memref.store %v, %at[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @gemm(%a: memref<16777216xf32>, %b: memref<33554432xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 4096 : index
    %initial = arith.constant 0.0 : f32
    %lit3f800000 = arith.constant 0x3F800000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<16777216xf32>
          %bv = memref.load %b[%b_index] : memref<33554432xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_out = arith.mulf %dot, %lit3f800000 : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_out, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
