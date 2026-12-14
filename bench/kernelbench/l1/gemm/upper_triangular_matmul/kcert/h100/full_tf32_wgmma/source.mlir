module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16777216xf32>, %b: memref<16777216xf32>, %c: memref<16777216xf32>) {
    %c4096 = arith.constant 4096 : index
    %raw = memref.alloc() : memref<16777216xf32>
    func.call @gemm(%a, %b, %raw, %c4096, %c4096, %c4096) {kcert.stage = "gemm"} : (memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @tri_mask(%raw, %c) {kcert.stage = "mask"} : (memref<16777216xf32>, memref<16777216xf32>) -> ()
    return
  }

  func.func @gemm(%a: memref<16777216xf32>, %b: memref<16777216xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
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
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_out = arith.mulf %dot, %lit3f800000 : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_out, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tri_mask(%raw: memref<16777216xf32>, %c: memref<16777216xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16777216 = arith.constant 16777216 : index
    %c4096 = arith.constant 4096 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %c16777216 step %one {
      %row = arith.divui %i, %c4096 : index
      %col = arith.remui %i, %c4096 : index
      %keep = arith.cmpi uge, %col, %row : index
      %v = memref.load %raw[%i] : memref<16777216xf32>
      %out = arith.select %keep, %v, %f00000000 : f32
      memref.store %out, %c[%i] : memref<16777216xf32>
    } {kcert.id = "elem"}
    return
  }
}
