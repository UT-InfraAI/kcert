module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<67108864xf32>, %b: memref<268435456xf32>, %c: memref<134217728xf32>, %active_m: index, %active_n: index, %active_k: index) {
    func.call @gemm(%a, %b, %c, %active_m, %active_n, %active_k) {kcert.stage = "gemm"} : (memref<67108864xf32>, memref<268435456xf32>, memref<134217728xf32>, index, index, index) -> ()
    return
  }

  func.func @gemm(%a: memref<67108864xf32>, %b: memref<268435456xf32>, %c: memref<134217728xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 2048 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    %lit3f800000 = arith.constant 0x3F800000 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<67108864xf32>
          %bv = memref.load %b[%b_index] : memref<268435456xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_out = arith.mulf %dot, %lit3f800000 : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_out, %c[%c_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
