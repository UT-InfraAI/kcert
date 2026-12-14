module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %bias2: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %mean_outer: index, %var_outer: index, %rowmin_partial_outer: index, %rowmin_final_outer: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    %mean = memref.alloc() : memref<524288xf32>
    %denom = memref.alloc() : memref<524288xf32>
    %rowmin_p = memref.alloc() : memref<262144xf32>
    %rowmin = memref.alloc() : memref<1024xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @mean(%gemm, %bias, %mean, %mean_outer) {kcert.stage = "mean"} : (memref<8388608xf32>, memref<8192xf32>, memref<524288xf32>, index) -> ()
    func.call @var(%gemm, %bias, %mean, %denom, %var_outer) {kcert.stage = "var"} : (memref<8388608xf32>, memref<8192xf32>, memref<524288xf32>, memref<524288xf32>, index) -> ()
    func.call @rowmin_partial(%gemm, %bias, %mean, %denom, %gamma, %beta, %rowmin_p, %rowmin_partial_outer) {kcert.stage = "rowmin_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<524288xf32>, memref<524288xf32>, memref<8192xf32>, memref<8192xf32>, memref<262144xf32>, index) -> ()
    func.call @rowmin_final(%rowmin_p, %rowmin, %rowmin_final_outer) {kcert.stage = "rowmin_final"} : (memref<262144xf32>, memref<1024xf32>, index) -> ()
    func.call @broadcast(%rowmin, %bias2, %out, %scaled_gemm_rows_8192) {kcert.stage = "broadcast"} : (memref<1024xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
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

  func.func @mean(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<524288xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c16 = arith.constant 16 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f41800000 = arith.constant 0x41800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c512 : index
      scf.for %j = %zero to %c512 step %one {
        %jq = arith.muli %j, %c16 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c16 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %next = arith.addf %acc, %v4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_mean = arith.divf %total, %f41800000 : f32
        memref.store %st_mean, %mean[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<524288xf32>, %denom: memref<524288xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c16 = arith.constant 16 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f41800000 = arith.constant 0x41800000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c512 : index
      scf.for %j = %zero to %c512 step %one {
        %jq = arith.muli %j, %c16 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c16 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %grp5 = arith.divui %element, %c16 : index
          %w6 = memref.load %mean[%grp5] : memref<524288xf32>
          %v7 = arith.subf %v4, %w6 : f32
          %v8 = arith.mulf %v7, %v7 : f32
          %next = arith.addf %acc, %v8 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_var = arith.divf %total, %f41800000 : f32
        %st_ve = arith.addf %st_var, %f3727c5ac : f32
        %st_denom = math.sqrt %st_ve : f32
        memref.store %st_denom, %denom[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmin_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<524288xf32>, %denom: memref<524288xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %rowmin_p: memref<262144xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %c16 = arith.constant 16 : index
    %f7f800000 = arith.constant 0x7F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f7f800000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %grp5 = arith.divui %element, %c16 : index
          %w6 = memref.load %mean[%grp5] : memref<524288xf32>
          %v7 = arith.subf %v4, %w6 : f32
          %w8 = memref.load %denom[%grp5] : memref<524288xf32>
          %v9 = arith.divf %v7, %w8 : f32
          %w10 = memref.load %gamma[%col2] : memref<8192xf32>
          %v11 = arith.mulf %v9, %w10 : f32
          %w12 = memref.load %beta[%col2] : memref<8192xf32>
          %v13 = arith.addf %v11, %w12 : f32
          %keep = arith.cmpf ole, %acc, %v13 : f32
          %next = arith.select %keep, %acc, %v13 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmin_p[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmin_final(%rowmin_p: memref<262144xf32>, %rowmin: memref<1024xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f7f800000 = arith.constant 0x7F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f7f800000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowmin_p[%element] : memref<262144xf32>
          %keep = arith.cmpf ole, %acc, %x1 : f32
          %next = arith.select %keep, %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmin[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @broadcast(%rowmin: memref<1024xf32>, %bias2: memref<8192xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %r = arith.remui %i, %c1024 : index
      %c = arith.divui %i, %c1024 : index
      %x = memref.load %rowmin[%r] : memref<1024xf32>
      %b = memref.load %bias2[%c] : memref<8192xf32>
      %y = arith.addf %x, %b : f32
      memref.store %y, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
