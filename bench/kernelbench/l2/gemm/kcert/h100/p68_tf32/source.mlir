module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<2097152xf32>, %weight: memref<268435456xf32>, %bias: memref<16384xf32>, %constant: memref<1xf32>, %out: memref<2097152xf32>, %gemm_rows: index, %gemm_k: index) {
    %c16384 = arith.constant 16384 : index
    %scaled_gemm_rows_16384 = arith.muli %gemm_rows, %c16384 : index
    %gemm = memref.alloc() : memref<2097152xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c16384, %gemm_k) {kcert.stage = "gemm"} : (memref<2097152xf32>, memref<268435456xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %constant, %out, %scaled_gemm_rows_16384) {kcert.stage = "epilogue"} : (memref<2097152xf32>, memref<16384xf32>, memref<1xf32>, memref<2097152xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<2097152xf32>, %b: memref<268435456xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 16384 : index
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
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<268435456xf32>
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
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @epilogue(%gemm: memref<2097152xf32>, %bias: memref<16384xf32>, %constant: memref<1xf32>, %out: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<2097152xf32>
      %col2 = arith.remui %i, %c16384 : index
      %w3 = memref.load %bias[%col2] : memref<16384xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %constant[%zero] : memref<1xf32>
      %p6 = arith.cmpf ole, %w5, %v4 : f32
      %v7 = arith.select %p6, %w5, %v4 : f32
      %w8 = memref.load %constant[%zero] : memref<1xf32>
      %v9 = arith.subf %v7, %w8 : f32
      memref.store %v9, %out[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }
}
