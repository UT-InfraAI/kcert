module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<2097152xf32>, %weight: memref<268435456xf32>, %bias: memref<16384xf32>, %constant: memref<1xf32>, %out: memref<2097152xf32>, %gemm_rows: index) {
    %c512 = arith.constant 512 : index
    %c16384 = arith.constant 16384 : index
    %c4096 = arith.constant 4096 : index
    %scaled_gemm_rows_16384 = arith.muli %gemm_rows, %c16384 : index
    %gemm = memref.alloc() : memref<2097152xf32>
    %gemm_partials = memref.alloc() : memref<8388608xf32>
    func.call @split_partials(%x, %weight, %gemm_partials, %c512, %c16384, %c4096) {kcert.stage = "gemm_partials"} : (memref<2097152xf32>, memref<268435456xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%gemm_partials, %gemm, %gemm_rows) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<2097152xf32>, index) -> ()
    func.call @epilogue(%gemm, %bias, %constant, %out, %scaled_gemm_rows_16384) {kcert.stage = "epilogue"} : (memref<2097152xf32>, memref<16384xf32>, memref<1xf32>, memref<2097152xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<2097152xf32>, %b: memref<268435456xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 16384 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 4096 : index
    %sa = arith.constant 4096 : index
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
          %b_base = arith.muli %column, %pb : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<268435456xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<8388608xf32>, %out: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 16384 : index
    %slice_pitch = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<8388608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %base, %column : index
        memref.store %total, %out[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @epilogue(%gemm: memref<2097152xf32>, %bias: memref<16384xf32>, %constant: memref<1xf32>, %out: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %gemm[%i] : memref<2097152xf32>
      %col2 = arith.remui %i, %c16384 : index
      %w3 = memref.load %bias[%col2] : memref<16384xf32>
      %v4 = arith.addf %w1, %w3 : f32
      %w5 = memref.load %constant[%zero] : memref<1xf32>
      %p6 = arith.cmpf ole, %w5, %v4 : f32
      %v7 = arith.select %p6, %w5, %v4 : f32
      %w8 = memref.load %constant[%zero] : memref<1xf32>
      %v9 = arith.subf %v7, %w8 : f32
      memref.store %v9, %out[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }
}
