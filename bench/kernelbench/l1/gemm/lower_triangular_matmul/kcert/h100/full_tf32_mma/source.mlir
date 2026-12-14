module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16777216xf32>, %b: memref<16777216xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) {
    func.call @lower_tri_tf32(%a, %b, %c, %active_m, %active_n, %active_k) {kcert.stage = "lower_tri_tf32"} : (memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, index, index, index) -> ()
    return
  }

  func.func @lower_tri_tf32(%a: memref<16777216xf32>, %b: memref<16777216xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 4096 : index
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
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<16777216xf32>
          %bv = memref.load %b[%b_index] : memref<16777216xf32>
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
        %in_triangle = arith.cmpi ule, %column, %row : index
        %value = arith.select %in_triangle, %dot, %initial : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %value, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
