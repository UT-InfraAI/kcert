module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %weight: memref<16777216xf32>, %bias: memref<4096xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %running_mean: memref<4096xf32>, %running_var: memref<4096xf32>, %new_running_mean: memref<4096xf32>, %new_running_var: memref<4096xf32>, %out: memref<67108864xf32>, %gemm_rows: index, %gemm_k: index, %mean_partial_outer: index, %mean_final_outer: index, %var_partial_outer: index, %var_final_outer: index) {
    %c4096 = arith.constant 4096 : index
    %scaled_gemm_rows_4096 = arith.muli %gemm_rows, %c4096 : index
    %gemm = memref.alloc() : memref<67108864xf32>
    %mean_p = memref.alloc() : memref<2097152xf32>
    %var_p = memref.alloc() : memref<2097152xf32>
    %mean = memref.alloc() : memref<4096xf32>
    %denom = memref.alloc() : memref<4096xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c4096, %gemm_k) {kcert.stage = "gemm"} : (memref<67108864xf32>, memref<16777216xf32>, memref<67108864xf32>, index, index, index) -> ()
    func.call @mean_partial(%gemm, %bias, %mean_p, %mean_partial_outer) {kcert.stage = "mean_partial"} : (memref<67108864xf32>, memref<4096xf32>, memref<2097152xf32>, index) -> ()
    func.call @mean_final(%mean_p, %mean, %mean_final_outer) {kcert.stage = "mean_final"} : (memref<2097152xf32>, memref<4096xf32>, index) -> ()
    func.call @var_partial(%gemm, %bias, %mean, %var_p, %var_partial_outer) {kcert.stage = "var_partial"} : (memref<67108864xf32>, memref<4096xf32>, memref<4096xf32>, memref<2097152xf32>, index) -> ()
    func.call @var_final(%var_p, %mean, %running_mean, %running_var, %denom, %new_running_mean, %new_running_var, %var_final_outer) {kcert.stage = "var_final"} : (memref<2097152xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @normalize(%gemm, %bias, %mean, %denom, %gamma, %beta, %out, %scaled_gemm_rows_4096) {kcert.stage = "normalize"} : (memref<67108864xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<67108864xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<67108864xf32>, %b: memref<16777216xf32>, %c: memref<67108864xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 4096 : index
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
          %av = memref.load %a[%a_index] : memref<67108864xf32>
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
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<67108864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_partial(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %mean_p: memref<2097152xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c4096 = arith.constant 4096 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c131072 : index
      %out_base = arith.muli %o, %c4096 : index
      scf.for %j = %zero to %c4096 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c4096 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<67108864xf32>
          %col2 = arith.remui %element, %c4096 : index
          %w3 = memref.load %bias[%col2] : memref<4096xf32>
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

  func.func @mean_final(%mean_p: memref<2097152xf32>, %mean: memref<4096xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c4096 = arith.constant 4096 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f46800000 = arith.constant 0x46800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c256 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c512 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c4096 : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %mean_p[%element] : memref<2097152xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_mean = arith.divf %total, %f46800000 : f32
        memref.store %st_mean, %mean[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_partial(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %mean: memref<4096xf32>, %var_p: memref<2097152xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c4096 = arith.constant 4096 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c131072 : index
      %out_base = arith.muli %o, %c4096 : index
      scf.for %j = %zero to %c4096 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c4096 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm[%element] : memref<67108864xf32>
          %col2 = arith.remui %element, %c4096 : index
          %w3 = memref.load %bias[%col2] : memref<4096xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %w5 = memref.load %mean[%col2] : memref<4096xf32>
          %v6 = arith.subf %v4, %w5 : f32
          %v7 = arith.mulf %v6, %v6 : f32
          %next = arith.addf %acc, %v7 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %var_p[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @var_final(%var_p: memref<2097152xf32>, %mean: memref<4096xf32>, %running_mean: memref<4096xf32>, %running_var: memref<4096xf32>, %denom: memref<4096xf32>, %new_running_mean: memref<4096xf32>, %new_running_var: memref<4096xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c4096 = arith.constant 4096 : index
    %c512 = arith.constant 512 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f46800000 = arith.constant 0x46800000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    %f3f666666 = arith.constant 0x3F666666 : f32
    %f3dcccccd = arith.constant 0x3DCCCCCD : f32
    %f467ffc00 = arith.constant 0x467FFC00 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c256 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c512 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c4096 : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %var_p[%element] : memref<2097152xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_var = arith.divf %total, %f46800000 : f32
        %st_ve = arith.addf %st_var, %f3727c5ac : f32
        %st_denom = math.sqrt %st_ve : f32
        %st_m = memref.load %mean[%out_index] : memref<4096xf32>
        %st_rm = memref.load %running_mean[%out_index] : memref<4096xf32>
        %st_rv = memref.load %running_var[%out_index] : memref<4096xf32>
        %st_rm0 = arith.mulf %st_rm, %f3f666666 : f32
        %st_rm1 = arith.mulf %st_m, %f3dcccccd : f32
        %st_rm2 = arith.addf %st_rm0, %st_rm1 : f32
        %st_uv0 = arith.mulf %st_var, %f46800000 : f32
        %st_uv1 = arith.divf %st_uv0, %f467ffc00 : f32
        %st_rv0 = arith.mulf %st_rv, %f3f666666 : f32
        %st_rv1 = arith.mulf %st_uv1, %f3dcccccd : f32
        %st_rv2 = arith.addf %st_rv0, %st_rv1 : f32
        memref.store %st_denom, %denom[%out_index] : memref<4096xf32>
        memref.store %st_rm2, %new_running_mean[%out_index] : memref<4096xf32>
        memref.store %st_rv2, %new_running_var[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %mean: memref<4096xf32>, %denom: memref<4096xf32>, %gamma: memref<4096xf32>, %beta: memref<4096xf32>, %out: memref<67108864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<67108864xf32>
      %col2 = arith.remui %i, %c4096 : index
      %w3 = memref.load %bias[%col2] : memref<4096xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %mean[%col2] : memref<4096xf32>
      %v6 = arith.subf %v4, %w5 : f32
      %w7 = memref.load %denom[%col2] : memref<4096xf32>
      %v8 = arith.divf %v6, %w7 : f32
      %w9 = memref.load %gamma[%col2] : memref<4096xf32>
      %v10 = arith.mulf %v8, %w9 : f32
      %w11 = memref.load %beta[%col2] : memref<4096xf32>
      %v12 = arith.addf %v10, %w11 : f32
      %z13 = arith.mulf %v12, %f3f3504f3 : f32
      %erf14 = math.erf %z13 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h15 = arith.mulf %v12, %f3f000000 : f32
      %w16 = arith.addf %f3f800000, %erf14 : f32
      %g17 = arith.mulf %h15, %w16 : f32
      %p18 = arith.cmpf ole, %g17, %f00000000 : f32
      %v19 = arith.select %p18, %f00000000, %g17 : f32
      memref.store %v19, %out[%i] : memref<67108864xf32>
    } {kcert.id = "elem"}
    return
  }
}
