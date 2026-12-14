module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %extra: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %partial_rows: index) {
    %c8192 = arith.constant 8192 : index
    %scaled_gemm_rows_8192 = arith.muli %gemm_rows, %c8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    %z = memref.alloc() : memref<8388608xf32>
    %mean = memref.alloc() : memref<262144xf32>
    %denom = memref.alloc() : memref<262144xf32>
    %partials = memref.alloc() : memref<33554432xf32>
    func.call @split_partials(%x, %weight, %partials, %partial_rows, %c8192, %gemm_k) {kcert.stage = "partials"} : (memref<8388608xf32>, memref<67108864xf32>, memref<33554432xf32>, index, index, index) -> ()
    func.call @split_reduce(%partials, %gemm, %gemm_rows) {kcert.stage = "gemm"} : (memref<33554432xf32>, memref<8388608xf32>, index) -> ()
    func.call @pre(%gemm, %bias, %extra, %z, %scaled_gemm_rows_8192) {kcert.stage = "pre"} : (memref<8388608xf32>, memref<8192xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
    func.call @stats(%z, %mean, %denom, %gemm_rows) {kcert.stage = "stats"} : (memref<8388608xf32>, memref<262144xf32>, memref<262144xf32>, index) -> ()
    func.call @out(%z, %mean, %denom, %gamma, %beta, %out, %scaled_gemm_rows_8192) {kcert.stage = "out"} : (memref<8388608xf32>, memref<262144xf32>, memref<262144xf32>, memref<8192xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<8388608xf32>, %b: memref<67108864xf32>, %c: memref<33554432xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 8192 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 2048 : index
    %bpitch = arith.constant 8192 : index
    %sa = arith.constant 2048 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %k : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %bpitch : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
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
        memref.store %dot, %c[%c_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<33554432xf32>, %out: memref<8388608xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 8192 : index
    %slice_pitch = arith.constant 8388608 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<33554432xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %base, %column : index
        memref.store %total, %out[%out_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pre(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %extra: memref<8192xf32>, %z: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<8388608xf32>
      %col2 = arith.remui %i, %c8192 : index
      %w3 = memref.load %bias[%col2] : memref<8192xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %extra[%col2] : memref<8192xf32>
      %v6 = arith.addf %v4, %w5 : f32
      %p7 = arith.cmpf ole, %v6, %fbf800000 : f32
      %v8 = arith.select %p7, %fbf800000, %v6 : f32
      %p9 = arith.cmpf ole, %f3f800000, %v8 : f32
      %v10 = arith.select %p9, %f3f800000, %v8 : f32
      %mx11 = math.exp %v10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %ms12 = math.log1p %mx11 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
      %tneg13 = arith.cmpf ogt, %f00000000, %ms12 : f32
      %td14 = arith.mulf %ms12, %f40000000 : f32
      %tm15 = arith.mulf %ms12, %fc0000000 : f32
      %tt16 = arith.select %tneg13, %td14, %tm15 : f32
      %tx17 = math.exp %tt16 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn18 = arith.subf %f3f800000, %tx17 : f32
      %tden19 = arith.addf %f3f800000, %tx17 : f32
      %tq20 = arith.divf %tn18, %tden19 : f32
      %tf21 = arith.mulf %tq20, %fbf800000 : f32
      %th22 = arith.select %tneg13, %tf21, %tq20 : f32
      %mish23 = arith.mulf %v10, %th22 : f32
      memref.store %mish23, %z[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @stats(%z: memref<8388608xf32>, %mean: memref<262144xf32>, %denom: memref<262144xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f42000000 = arith.constant 0x42000000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c8192 : index
      %output_base = arith.muli %r, %c256 : index
      scf.for %g = %zero to %c256 step %one {
        %offset = arith.muli %g, %c32 : index
        %first = arith.addi %base, %offset : index
        %shift = memref.load %z[%first] : memref<8388608xf32>
        %t1, %t2 = scf.for %lane = %zero to %c32 step %one iter_args(%a = %f00000000, %b = %f00000000) -> (f32, f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<8388608xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %next1 = arith.addf %a, %d : f32
          %next2 = arith.addf %b, %q : f32
          scf.yield %next1, %next2 : f32, f32
        } {kcert.id = "k"}
        %moment1 = arith.divf %t1, %f42000000 : f32
        %second = arith.divf %t2, %f42000000 : f32
        %square = arith.mulf %moment1, %moment1 : f32
        %raw = arith.subf %second, %square : f32
        %low = arith.cmpf ole, %raw, %f00000000 : f32
        %var = arith.select %low, %f00000000, %raw : f32
        %shifted = arith.addf %var, %f3727c5ac : f32
        %std = math.sqrt %shifted : f32
        %average = arith.addf %shift, %moment1 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %average, %mean[%out_index] : memref<262144xf32>
        memref.store %std, %denom[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%z: memref<8388608xf32>, %mean: memref<262144xf32>, %denom: memref<262144xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c8192 = arith.constant 8192 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %z[%i] : memref<8388608xf32>
      %grp2 = arith.divui %i, %c32 : index
      %w3 = memref.load %mean[%grp2] : memref<262144xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %w5 = memref.load %denom[%grp2] : memref<262144xf32>
      %v6 = arith.divf %v4, %w5 : f32
      %col7 = arith.remui %i, %c8192 : index
      %w8 = memref.load %gamma[%col7] : memref<8192xf32>
      %v9 = arith.mulf %v6, %w8 : f32
      %w10 = memref.load %beta[%col7] : memref<8192xf32>
      %v11 = arith.addf %v9, %w10 : f32
      memref.store %v11, %out[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }
}
