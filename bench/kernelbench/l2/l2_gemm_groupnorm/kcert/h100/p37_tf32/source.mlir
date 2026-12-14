module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %weight: memref<4194304xf32>, %bias: memref<4096xf32>, %extra: memref<4096xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %out: memref<134217728xf32>, %gemm_rows: index, %gemm_k: index) {
    %c4096 = arith.constant 4096 : index
    %scaled_gemm_rows_4096 = arith.muli %gemm_rows, %c4096 : index
    %gemm = memref.alloc() : memref<134217728xf32>
    %z = memref.alloc() : memref<134217728xf32>
    %mean = memref.alloc() : memref<2097152xf32>
    %denom = memref.alloc() : memref<2097152xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c4096, %gemm_k) {kcert.stage = "gemm"} : (memref<33554432xf32>, memref<4194304xf32>, memref<134217728xf32>, index, index, index) -> ()
    func.call @pre(%gemm, %bias, %extra, %z, %scaled_gemm_rows_4096) {kcert.stage = "pre"} : (memref<134217728xf32>, memref<4096xf32>, memref<4096xf32>, memref<134217728xf32>, index) -> ()
    func.call @stats(%z, %mean, %denom, %gemm_rows) {kcert.stage = "stats"} : (memref<134217728xf32>, memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @out(%z, %mean, %denom, %gamma, %beta, %out, %scaled_gemm_rows_4096) {kcert.stage = "out"} : (memref<134217728xf32>, memref<2097152xf32>, memref<2097152xf32>, memref<4096xf32>, memref<4096xf32>, memref<134217728xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<33554432xf32>, %b: memref<4194304xf32>, %c: memref<134217728xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 1024 : index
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
          %av = memref.load %a[%a_index] : memref<33554432xf32>
          %bv = memref.load %b[%b_index] : memref<4194304xf32>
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
        memref.store %dot, %c[%c_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pre(%gemm: memref<134217728xf32>, %bias: memref<4096xf32>, %extra: memref<4096xf32>, %z: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<134217728xf32>
      %col2 = arith.remui %i, %c4096 : index
      %w3 = memref.load %bias[%col2] : memref<4096xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %neg5 = arith.cmpf ogt, %f00000000, %v4 : f32
      %m6 = arith.mulf %v4, %fbf800000 : f32
      %t7 = arith.select %neg5, %v4, %m6 : f32
      %s8 = math.exp %t7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d9 = arith.addf %f3f800000, %s8 : f32
      %num10 = arith.select %neg5, %s8, %f3f800000 : f32
      %sg11 = arith.divf %num10, %d9 : f32
      %v12 = arith.mulf %v4, %sg11 : f32
      %w13 = memref.load %extra[%col2] : memref<4096xf32>
      %v14 = arith.addf %v12, %w13 : f32
      memref.store %v14, %z[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @stats(%z: memref<134217728xf32>, %mean: memref<2097152xf32>, %denom: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %c64 = arith.constant 64 : index
    %f42800000 = arith.constant 0x42800000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c4096 : index
      %output_base = arith.muli %r, %c64 : index
      scf.for %g = %zero to %c64 step %one {
        %offset = arith.muli %g, %c64 : index
        %first = arith.addi %base, %offset : index
        %shift = memref.load %z[%first] : memref<134217728xf32>
        %t1, %t2 = scf.for %lane = %zero to %c64 step %one iter_args(%a = %f00000000, %b = %f00000000) -> (f32, f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<134217728xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %next1 = arith.addf %a, %d : f32
          %next2 = arith.addf %b, %q : f32
          scf.yield %next1, %next2 : f32, f32
        } {kcert.id = "k"}
        %moment1 = arith.divf %t1, %f42800000 : f32
        %second = arith.divf %t2, %f42800000 : f32
        %square = arith.mulf %moment1, %moment1 : f32
        %raw = arith.subf %second, %square : f32
        %low = arith.cmpf ole, %raw, %f00000000 : f32
        %var = arith.select %low, %f00000000, %raw : f32
        %shifted = arith.addf %var, %f3727c5ac : f32
        %std = math.sqrt %shifted : f32
        %average = arith.addf %shift, %moment1 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %average, %mean[%out_index] : memref<2097152xf32>
        memref.store %std, %denom[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%z: memref<134217728xf32>, %mean: memref<2097152xf32>, %denom: memref<2097152xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %out: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c4096 = arith.constant 4096 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %z[%i] : memref<134217728xf32>
      %grp2 = arith.divui %i, %c64 : index
      %w3 = memref.load %mean[%grp2] : memref<2097152xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %w5 = memref.load %denom[%grp2] : memref<2097152xf32>
      %v6 = arith.divf %v4, %w5 : f32
      %col7 = arith.remui %i, %c4096 : index
      %w8 = memref.load %gamma[%col7] : memref<4096xf32>
      %v9 = arith.mulf %v6, %w8 : f32
      %w10 = memref.load %beta[%col7] : memref<4096xf32>
      %v11 = arith.addf %v9, %w10 : f32
      memref.store %v11, %out[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }
}
