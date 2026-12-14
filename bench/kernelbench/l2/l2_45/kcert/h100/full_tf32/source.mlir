module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %weight: memref<8388608xf32>, %bias: memref<4096xf32>, %hidden: memref<67108864xf32>, %weight2: memref<4194304xf32>, %bias2: memref<1024xf32>, %out: memref<16384xf32>, %gemm_rows: index, %gemm_k: index, %gemm2_rows: index, %gemm2_k: index, %rowmax_partial_outer: index, %rowmax_final_outer: index, %rowsum_partial_outer: index, %rowsum_final_outer: index) {
    %c4096 = arith.constant 4096 : index
    %c1024 = arith.constant 1024 : index
    %scaled_gemm_rows_4096 = arith.muli %gemm_rows, %c4096 : index
    %gemm = memref.alloc() : memref<67108864xf32>
    %gemm2 = memref.alloc() : memref<16777216xf32>
    %rowmax_p = memref.alloc() : memref<4194304xf32>
    %rowmax = memref.alloc() : memref<16384xf32>
    %rowsum_p = memref.alloc() : memref<4194304xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c4096, %gemm_k) {kcert.stage = "gemm"} : (memref<33554432xf32>, memref<8388608xf32>, memref<67108864xf32>, index, index, index) -> ()
    func.call @sigmoid(%gemm, %bias, %hidden, %scaled_gemm_rows_4096) {kcert.stage = "sigmoid"} : (memref<67108864xf32>, memref<4096xf32>, memref<67108864xf32>, index) -> ()
    func.call @gemm_0(%hidden, %weight2, %gemm2, %gemm2_rows, %c1024, %gemm2_k) {kcert.stage = "gemm2"} : (memref<67108864xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @rowmax_partial(%gemm2, %bias2, %rowmax_p, %rowmax_partial_outer) {kcert.stage = "rowmax_partial"} : (memref<16777216xf32>, memref<1024xf32>, memref<4194304xf32>, index) -> ()
    func.call @rowmax_final(%rowmax_p, %rowmax, %rowmax_final_outer) {kcert.stage = "rowmax_final"} : (memref<4194304xf32>, memref<16384xf32>, index) -> ()
    func.call @rowsum_partial(%gemm2, %bias2, %rowmax, %rowsum_p, %rowsum_partial_outer) {kcert.stage = "rowsum_partial"} : (memref<16777216xf32>, memref<1024xf32>, memref<16384xf32>, memref<4194304xf32>, index) -> ()
    func.call @rowsum_final(%rowsum_p, %rowmax, %out, %rowsum_final_outer) {kcert.stage = "rowsum_final"} : (memref<4194304xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<33554432xf32>, %b: memref<8388608xf32>, %c: memref<67108864xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2048 : index
    %n = arith.constant 4096 : index
    %pb = arith.constant 2048 : index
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
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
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

  func.func @sigmoid(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %hidden: memref<67108864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f00800000 = arith.constant 0x00800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<67108864xf32>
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
      %flo12 = arith.cmpf ole, %f00800000, %sg11 : f32
      %fa13 = arith.select %flo12, %sg11, %f00000000 : f32
      %fhi14 = arith.cmpf ole, %fa13, %f3f800000 : f32
      %fl15 = arith.select %fhi14, %fa13, %f3f800000 : f32
      memref.store %fl15, %hidden[%i] : memref<67108864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @gemm_0(%a: memref<67108864xf32>, %b: memref<4194304xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4096 : index
    %n = arith.constant 1024 : index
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
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmax_partial(%gemm2: memref<16777216xf32>, %bias2: memref<1024xf32>, %rowmax_p: memref<4194304xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c256 = arith.constant 256 : index
    %c4 = arith.constant 4 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c1024 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm2[%element] : memref<16777216xf32>
          %col2 = arith.remui %element, %c1024 : index
          %w3 = memref.load %bias2[%col2] : memref<1024xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %keep = arith.cmpf ole, %v4, %acc : f32
          %next = arith.select %keep, %acc, %v4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax_p[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowmax_final(%rowmax_p: memref<4194304xf32>, %rowmax: memref<16384xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %fff800000 = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %fff800000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowmax_p[%element] : memref<4194304xf32>
          %keep = arith.cmpf ole, %x1, %acc : f32
          %next = arith.select %keep, %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_partial(%gemm2: memref<16777216xf32>, %bias2: memref<1024xf32>, %rowmax: memref<16384xf32>, %rowsum_p: memref<4194304xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %c256 = arith.constant 256 : index
    %c4 = arith.constant 4 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c1024 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %gemm2[%element] : memref<16777216xf32>
          %col2 = arith.remui %element, %c1024 : index
          %w3 = memref.load %bias2[%col2] : memref<1024xf32>
          %v4 = arith.addf %w1, %w3 : f32
          %grp5 = arith.divui %element, %c1024 : index
          %w6 = memref.load %rowmax[%grp5] : memref<16384xf32>
          %v7 = arith.subf %v4, %w6 : f32
          %exp8 = math.exp %v7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %exp8 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum_p[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_final(%rowsum_p: memref<4194304xf32>, %rowmax: memref<16384xf32>, %out: memref<16384xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowsum_p[%element] : memref<4194304xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        %st_log = math.log %total {kcert.arithmetic = "fp32-log-approx/v1"} : f32
        %st_max = memref.load %rowmax[%out_index] : memref<16384xf32>
        %st_lse = arith.addf %st_log, %st_max : f32
        memref.store %st_lse, %out[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
