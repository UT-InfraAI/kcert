module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %add_value: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %add_value, %out, %scaled_gemm_rows_8192) {kcert.stage = "epilogue"} : (memref<8388608xf32>, memref<8192xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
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

  func.func @epilogue(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %add_value: memref<8192xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %add_value[%col2] : memref<8192xf32>
      %v6 = arith.addf %v4, %w5 : f32
      %neg7 = arith.cmpf ogt, %f00000000, %v6 : f32
      %m8 = arith.mulf %v6, %fbf800000 : f32
      %t9 = arith.select %neg7, %v6, %m8 : f32
      %s10 = math.exp %t9 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d11 = arith.addf %f3f800000, %s10 : f32
      %num12 = arith.select %neg7, %s10, %f3f800000 : f32
      %sg13 = arith.divf %num12, %d11 : f32
      %v14 = arith.mulf %v6, %sg13 : f32
      %tneg15 = arith.cmpf ogt, %f00000000, %v14 : f32
      %td16 = arith.mulf %v14, %f40000000 : f32
      %tm17 = arith.mulf %v14, %fc0000000 : f32
      %tt18 = arith.select %tneg15, %td16, %tm17 : f32
      %tx19 = math.exp %tt18 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn20 = arith.subf %f3f800000, %tx19 : f32
      %tden21 = arith.addf %f3f800000, %tx19 : f32
      %tq22 = arith.divf %tn20, %tden21 : f32
      %tf23 = arith.mulf %tq22, %fbf800000 : f32
      %th24 = arith.select %tneg15, %tf23, %tq22 : f32
      %z25 = arith.mulf %th24, %f3f3504f3 : f32
      %erf26 = math.erf %z25 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h27 = arith.mulf %th24, %f3f000000 : f32
      %w28 = arith.addf %f3f800000, %erf26 : f32
      %g29 = arith.mulf %h27, %w28 : f32
      %p30 = arith.cmpf ole, %g29, %fbf800000 : f32
      %v31 = arith.select %p30, %fbf800000, %g29 : f32
      %p32 = arith.cmpf ole, %f3f800000, %v31 : f32
      %v33 = arith.select %p32, %f3f800000, %v31 : f32
      memref.store %v33, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
