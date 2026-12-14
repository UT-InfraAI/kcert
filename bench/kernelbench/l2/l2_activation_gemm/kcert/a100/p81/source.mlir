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
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %neg5 = arith.cmpf ogt, %f00000000, %v4 : f32
      %m6 = arith.mulf %v4, %fbf800000 : f32
      %t7 = arith.select %neg5, %v4, %m6 : f32
      %s8 = math.exp %t7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d9 = arith.addf %f3f800000, %s8 : f32
      %num10 = arith.select %neg5, %s8, %f3f800000 : f32
      %sg11 = arith.divf %num10, %d9 : f32
      %v12 = arith.mulf %v4, %sg11 : f32
      %v13 = arith.divf %v12, %f40000000 : f32
      %p14 = arith.cmpf ole, %v13, %fbf800000 : f32
      %v15 = arith.select %p14, %fbf800000, %v13 : f32
      %p16 = arith.cmpf ole, %f3f800000, %v15 : f32
      %v17 = arith.select %p16, %f3f800000, %v15 : f32
      %tneg18 = arith.cmpf ogt, %f00000000, %v17 : f32
      %td19 = arith.mulf %v17, %f40000000 : f32
      %tm20 = arith.mulf %v17, %fc0000000 : f32
      %tt21 = arith.select %tneg18, %td19, %tm20 : f32
      %tx22 = math.exp %tt21 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn23 = arith.subf %f3f800000, %tx22 : f32
      %tden24 = arith.addf %f3f800000, %tx22 : f32
      %tq25 = arith.divf %tn23, %tden24 : f32
      %tf26 = arith.mulf %tq25, %fbf800000 : f32
      %th27 = arith.select %tneg18, %tf26, %tq25 : f32
      %p28 = arith.cmpf ole, %th27, %fbf800000 : f32
      %v29 = arith.select %p28, %fbf800000, %th27 : f32
      %p30 = arith.cmpf ole, %f3f800000, %v29 : f32
      %v31 = arith.select %p30, %f3f800000, %v29 : f32
      memref.store %v31, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
