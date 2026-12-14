module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @epilogue(%gemm, %bias, %out, %scaled_gemm_rows_8192) {kcert.stage = "epilogue"} : (memref<8388608xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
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
          %ahb = arith.bitcast %av : f32 to i32
          %ahm = arith.andi %ahb, %magnitude : i32
          %ahn = arith.cmpi ugt, %ahm, %infinity : i32
          %aha = arith.addi %ahb, %half : i32
          %ahk = arith.andi %aha, %keep : i32
          %ahs = arith.select %ahn, %canonical, %ahk : i32
          %ah = arith.bitcast %ahs : i32 to f32
          %ad = arith.subf %av, %ah : f32
          %alb = arith.bitcast %ad : f32 to i32
          %alm = arith.andi %alb, %magnitude : i32
          %aln = arith.cmpi ugt, %alm, %infinity : i32
          %ala = arith.addi %alb, %half : i32
          %alk = arith.andi %ala, %keep : i32
          %als = arith.select %aln, %canonical, %alk : i32
          %al = arith.bitcast %als : i32 to f32
          %bhb = arith.bitcast %bv : f32 to i32
          %bhm = arith.andi %bhb, %magnitude : i32
          %bhn = arith.cmpi ugt, %bhm, %infinity : i32
          %bha = arith.addi %bhb, %half : i32
          %bhk = arith.andi %bha, %keep : i32
          %bhs = arith.select %bhn, %canonical, %bhk : i32
          %bh = arith.bitcast %bhs : i32 to f32
          %bd = arith.subf %bv, %bh : f32
          %blb = arith.bitcast %bd : f32 to i32
          %blm = arith.andi %blb, %magnitude : i32
          %bln = arith.cmpi ugt, %blm, %infinity : i32
          %bla = arith.addi %blb, %half : i32
          %blk = arith.andi %bla, %keep : i32
          %bls = arith.select %bln, %canonical, %blk : i32
          %bl = arith.bitcast %bls : i32 to f32
          %t1 = math.fma %al, %bh, %carry : f32
          %t2 = math.fma %ah, %bl, %t1 : f32
          %next = math.fma %ah, %bh, %t2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @epilogue(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %mx5 = math.exp %v4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %ms6 = math.log1p %mx5 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
      %tneg7 = arith.cmpf ogt, %f00000000, %ms6 : f32
      %td8 = arith.mulf %ms6, %f40000000 : f32
      %tm9 = arith.mulf %ms6, %fc0000000 : f32
      %tt10 = arith.select %tneg7, %td8, %tm9 : f32
      %tx11 = math.exp %tt10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn12 = arith.subf %f3f800000, %tx11 : f32
      %tden13 = arith.addf %f3f800000, %tx11 : f32
      %tq14 = arith.divf %tn12, %tden13 : f32
      %tf15 = arith.mulf %tq14, %fbf800000 : f32
      %th16 = arith.select %tneg7, %tf15, %tq14 : f32
      %mish17 = arith.mulf %v4, %th16 : f32
      %mx18 = math.exp %mish17 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %ms19 = math.log1p %mx18 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
      %tneg20 = arith.cmpf ogt, %f00000000, %ms19 : f32
      %td21 = arith.mulf %ms19, %f40000000 : f32
      %tm22 = arith.mulf %ms19, %fc0000000 : f32
      %tt23 = arith.select %tneg20, %td21, %tm22 : f32
      %tx24 = math.exp %tt23 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn25 = arith.subf %f3f800000, %tx24 : f32
      %tden26 = arith.addf %f3f800000, %tx24 : f32
      %tq27 = arith.divf %tn25, %tden26 : f32
      %tf28 = arith.mulf %tq27, %fbf800000 : f32
      %th29 = arith.select %tneg20, %tf28, %tq27 : f32
      %mish30 = arith.mulf %mish17, %th29 : f32
      memref.store %mish30, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
