module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %mean_partial_outer: index, %mean_final_outer: index, %var_partial_outer: index, %var_final_outer: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    %mean_p = memref.alloc() : memref<2097152xf32>
    %var_p = memref.alloc() : memref<2097152xf32>
    %mean = memref.alloc() : memref<16384xf32>
    %denom = memref.alloc() : memref<16384xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @mean_partial(%gemm, %bias, %mean_p, %mean_partial_outer) {kcert.stage = "mean_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<2097152xf32>, index) -> ()
    func.call @mean_final(%mean_p, %mean, %mean_final_outer) {kcert.stage = "mean_final"} : (memref<2097152xf32>, memref<16384xf32>, index) -> ()
    func.call @var_partial(%gemm, %bias, %mean, %var_p, %var_partial_outer) {kcert.stage = "var_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<16384xf32>, memref<2097152xf32>, index) -> ()
    func.call @var_final(%var_p, %denom, %var_final_outer) {kcert.stage = "var_final"} : (memref<2097152xf32>, memref<16384xf32>, index) -> ()
    func.call @normalize(%gemm, %bias, %mean, %denom, %gamma, %beta, %out, %scaled_gemm_rows_8192) {kcert.stage = "normalize"} : (memref<8388608xf32>, memref<8192xf32>, memref<16384xf32>, memref<16384xf32>, memref<8192xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<8388608xf32>, %b: memref<67108864xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 8192 : index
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
          %av = memref.load %a[%a_index] : memref<8388608xf32>
          %bv = memref.load %b[%b_index] : memref<67108864xf32>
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
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean_p: memref<2097152xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c128 = arith.constant 128 : index
    %c4 = arith.constant 4 : index
    %c8192 = arith.constant 8192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c512 : index
      %out_base = arith.muli %o, %c128 : index
      scf.for %j = %zero to %c128 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c128 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %next = arith.addf %acc, %v4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %mean_p[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_final(%mean_p: memref<2097152xf32>, %mean: memref<16384xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f44000000 = arith.constant 0x44000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c4096 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c128 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c128 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %mean_p[%element] : memref<2097152xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_mean = arith.divf %total, %f44000000 : f32
        memref.store %st_mean, %mean[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<16384xf32>, %var_p: memref<2097152xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c128 = arith.constant 128 : index
    %c4 = arith.constant 4 : index
    %c8192 = arith.constant 8192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c512 : index
      %out_base = arith.muli %o, %c128 : index
      scf.for %j = %zero to %c128 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c128 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %grp5 = arith.divui %element, %c512 : index
          %w6 = memref.load %mean[%grp5] : memref<16384xf32>
          %v7 = arith.subf %v4, %w6 : f32
          %v8 = arith.mulf %v7, %v7 : f32
          %next = arith.addf %acc, %v8 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %var_p[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_final(%var_p: memref<2097152xf32>, %denom: memref<16384xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f44000000 = arith.constant 0x44000000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c4096 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c128 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c128 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %var_p[%element] : memref<2097152xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_var = arith.divf %total, %f44000000 : f32
        %st_ve = arith.addf %st_var, %f3727c5ac : f32
        %st_denom = math.sqrt %st_ve : f32
        memref.store %st_denom, %denom[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<16384xf32>, %denom: memref<16384xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c512 = arith.constant 512 : index
    %fc0000000 = arith.constant 0xC0000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %grp5 = arith.divui %i, %c512 : index
      %w6 = memref.load %mean[%grp5] : memref<16384xf32>
      %v7 = arith.subf %v4, %w6 : f32
      %w8 = memref.load %denom[%grp5] : memref<16384xf32>
      %v9 = arith.divf %v7, %w8 : f32
      %w10 = memref.load %gamma[%col2] : memref<8192xf32>
      %v11 = arith.mulf %v9, %w10 : f32
      %w12 = memref.load %beta[%col2] : memref<8192xf32>
      %v13 = arith.addf %v11, %w12 : f32
      %p14 = arith.cmpf ole, %v13, %fc0000000 : f32
      %v15 = arith.select %p14, %fc0000000, %v13 : f32
      %p16 = arith.cmpf ole, %f40000000, %v15 : f32
      %v17 = arith.select %p16, %f40000000, %v15 : f32
      memref.store %v17, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
