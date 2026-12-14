module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<4194304xf32>, %s4: memref<4194304xf32>, %s5: memref<4194304xf32>, %s7: memref<8388608xf32>, %s0: memref<536870912xf32>, %s1: memref<16384xf32>, %s9: memref<4194304xf32>, %s2: memref<134217728xf32>, %s10: memref<2097152xf32>, %s3: memref<8192xf32>) {
    %c4194304 = arith.constant 4194304 : index
    %c8388608 = arith.constant 8388608 : index
    %c1024 = arith.constant 1024 : index
    %c16384 = arith.constant 16384 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c4096 = arith.constant 4096 : index
    %ws_s8_16777216_s2 = memref.alloc() : memref<16777216xf32>
    %s8 = memref.alloc() : memref<4194304xf32>
    %ws_s10_8388608_s4 = memref.alloc() : memref<8388608xf32>
    func.call @tensor_op(%s6, %s4, %c4194304) {kcert.stage = "s0_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @cat(%s5, %s4, %s7, %c8388608) {kcert.stage = "s1_archived_cat"} : (memref<4194304xf32>, memref<4194304xf32>, memref<8388608xf32>, index) -> ()
    func.call @split_partials(%s7, %s0, %ws_s8_16777216_s2, %c1024, %c16384, %c8192) {kcert.stage = "s2_archived_gemm_splitk_0"} : (memref<8388608xf32>, memref<536870912xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s8_16777216_s2, %s8, %s1, %c256) {kcert.stage = "s2_archived_gemm_splitk_1"} : (memref<16777216xf32>, memref<4194304xf32>, memref<16384xf32>, index) -> ()
    func.call @tensor_op_0(%s8, %s9, %c4194304) {kcert.stage = "s3_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @split_partials_0(%s9, %s2, %ws_s10_8388608_s4, %c1024, %c8192, %c4096) {kcert.stage = "s4_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<134217728xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s10_8388608_s4, %s10, %s3, %c256) {kcert.stage = "s4_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<2097152xf32>, memref<8192xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      memref.store %x0, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<4194304xf32>, %in_1: memref<4194304xf32>, %output: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    %c1 = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c32768 : index
      %cr = arith.divui %i, %c1 : index
      %c = arith.remui %cr, %c32768 : index
      %r = arith.remui %i, %c1 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c16384 : index
      %cb0 = arith.muli %lc0, %c1 : index
      %qb0 = arith.muli %q, %c16384 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<4194304xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c16384 : index
      %cb1 = arith.muli %lc1, %c1 : index
      %qb1 = arith.muli %q, %c16384 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<4194304xf32>
      %lt0 = arith.cmpi ult, %c, %c16384 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<8388608xf32>, %b: memref<536870912xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 32768 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 8192 : index
    %sa = arith.constant 8192 : index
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
          %av = memref.load %a[%a_index] : memref<8388608xf32>
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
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
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<16777216xf32>, %out: memref<4194304xf32>, %bias: memref<16384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 16384 : index
    %slice_pitch = arith.constant 4194304 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<16777216xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<16384xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %f2 = arith.constant 0x40000000 : f32
    %fm2 = arith.constant 0xC0000000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      %t_n = arith.cmpf ogt, %f0, %x0 : f32
      %t_d = arith.mulf %x0, %f2 : f32
      %t_m = arith.mulf %x0, %fm2 : f32
      %t_t = arith.select %t_n, %t_d, %t_m : f32
      %t_e = math.exp %t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t_a = arith.subf %f1, %t_e : f32
      %t_b = arith.addf %f1, %t_e : f32
      %t_q = arith.divf %t_a, %t_b : f32
      %t_f = arith.mulf %t_q, %fm1 : f32
      %r = arith.select %t_n, %t_f, %t_q : f32
      memref.store %r, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<4194304xf32>, %b: memref<134217728xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 16384 : index
    %rb = arith.constant 256 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<134217728xf32>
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

  func.func @split_reduce_0(%w: memref<8388608xf32>, %out: memref<2097152xf32>, %bias: memref<8192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 8192 : index
    %slice_pitch = arith.constant 2097152 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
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
        %bias_v = memref.load %bias[%column] : memref<8192xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
