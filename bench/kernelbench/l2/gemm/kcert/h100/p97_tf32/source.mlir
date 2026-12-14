module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %bias2: memref<1xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %running_mean: memref<8192xf32>, %running_var: memref<8192xf32>, %new_running_mean: memref<8192xf32>, %new_running_var: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %mean_partial_outer: index, %mean_final_outer: index, %var_partial_outer: index, %var_final_outer: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    %mean_p = memref.alloc() : memref<262144xf32>
    %var_p = memref.alloc() : memref<262144xf32>
    %mean = memref.alloc() : memref<8192xf32>
    %denom = memref.alloc() : memref<8192xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @mean_partial(%gemm, %bias, %mean_p, %mean_partial_outer) {kcert.stage = "mean_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<262144xf32>, index) -> ()
    func.call @mean_final(%mean_p, %mean, %mean_final_outer) {kcert.stage = "mean_final"} : (memref<262144xf32>, memref<8192xf32>, index) -> ()
    func.call @var_partial(%gemm, %bias, %mean, %var_p, %var_partial_outer) {kcert.stage = "var_partial"} : (memref<8388608xf32>, memref<8192xf32>, memref<8192xf32>, memref<262144xf32>, index) -> ()
    func.call @var_final(%var_p, %mean, %running_mean, %running_var, %denom, %new_running_mean, %new_running_var, %var_final_outer) {kcert.stage = "var_final"} : (memref<262144xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @normalize(%gemm, %bias, %mean, %denom, %gamma, %beta, %bias2, %out, %scaled_gemm_rows_8192) {kcert.stage = "normalize"} : (memref<8388608xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<1xf32>, memref<8388608xf32>, index) -> ()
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

  func.func @mean_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean_p: memref<262144xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c262144 = arith.constant 262144 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c262144 : index
      %out_base = arith.muli %o, %c8192 : index
      scf.for %j = %zero to %c8192 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c8192 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %next = arith.addf %acc, %v4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %mean_p[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_final(%mean_p: memref<262144xf32>, %mean: memref<8192xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f44800000 = arith.constant 0x44800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c256 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c8192 : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %mean_p[%element] : memref<262144xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_mean = arith.divf %total, %f44800000 : f32
        memref.store %st_mean, %mean[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<8192xf32>, %var_p: memref<262144xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c262144 = arith.constant 262144 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c262144 : index
      %out_base = arith.muli %o, %c8192 : index
      scf.for %j = %zero to %c8192 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c8192 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<8388608xf32>
          %col2 = arith.remui %element, %c8192 : index
          %w3 = memref.load %bias[%col2] : memref<8192xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %w5 = memref.load %mean[%col2] : memref<8192xf32>
          %v6 = arith.subf %v4, %w5 : f32
          %v7 = arith.mulf %v6, %v6 : f32
          %next = arith.addf %acc, %v7 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %var_p[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_final(%var_p: memref<262144xf32>, %mean: memref<8192xf32>, %running_mean: memref<8192xf32>, %running_var: memref<8192xf32>, %denom: memref<8192xf32>, %new_running_mean: memref<8192xf32>, %new_running_var: memref<8192xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f44800000 = arith.constant 0x44800000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    %f3f666666 = arith.constant 0x3F666666 : f32
    %f3dcccccd = arith.constant 0x3DCCCCCD : f32
    %f447fc000 = arith.constant 0x447FC000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c256 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c8192 : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %var_p[%element] : memref<262144xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_var = arith.divf %total, %f44800000 : f32
        %st_ve = arith.addf %st_var, %f3727c5ac : f32
        %st_denom = math.sqrt %st_ve : f32
        %st_m = memref.load %mean[%out_index] : memref<8192xf32>
        %st_rm = memref.load %running_mean[%out_index] : memref<8192xf32>
        %st_rv = memref.load %running_var[%out_index] : memref<8192xf32>
        %st_rm0 = arith.mulf %st_rm, %f3f666666 : f32
        %st_rm1 = arith.mulf %st_m, %f3dcccccd : f32
        %st_rm2 = arith.addf %st_rm0, %st_rm1 : f32
        %st_uv0 = arith.mulf %st_var, %f44800000 : f32
        %st_uv1 = arith.divf %st_uv0, %f447fc000 : f32
        %st_rv0 = arith.mulf %st_rv, %f3f666666 : f32
        %st_rv1 = arith.mulf %st_uv1, %f3dcccccd : f32
        %st_rv2 = arith.addf %st_rv0, %st_rv1 : f32
        memref.store %st_denom, %denom[%out_index] : memref<8192xf32>
        memref.store %st_rm2, %new_running_mean[%out_index] : memref<8192xf32>
        memref.store %st_rv2, %new_running_var[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %mean: memref<8192xf32>, %denom: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %bias2: memref<1xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %mean[%col2] : memref<8192xf32>
      %v6 = arith.subf %v4, %w5 : f32
      %w7 = memref.load %denom[%col2] : memref<8192xf32>
      %v8 = arith.divf %v6, %w7 : f32
      %w9 = memref.load %gamma[%col2] : memref<8192xf32>
      %v10 = arith.mulf %v8, %w9 : f32
      %w11 = memref.load %beta[%col2] : memref<8192xf32>
      %v12 = arith.addf %v10, %w11 : f32
      %w13 = memref.load %bias2[%zero] : memref<1xf32>
      %v14 = arith.addf %v12, %w13 : f32
      %v15 = arith.divf %v14, %f3f800000 : f32
      %neg16 = arith.cmpf ogt, %f00000000, %v15 : f32
      %m17 = arith.mulf %v15, %fbf800000 : f32
      %t18 = arith.select %neg16, %v15, %m17 : f32
      %s19 = math.exp %t18 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d20 = arith.addf %f3f800000, %s19 : f32
      %num21 = arith.select %neg16, %s19, %f3f800000 : f32
      %sg22 = arith.divf %num21, %d20 : f32
      %v23 = arith.mulf %v15, %sg22 : f32
      memref.store %v23, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
