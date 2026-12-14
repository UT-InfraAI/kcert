module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s6: memref<2097152xf32>, %s0: memref<536870912xf32>, %s1: memref<32768xf32>, %s2: memref<1073741824xf32>, %s3: memref<32768xf32>, %s4: memref<536870912xf32>, %s11: memref<2097152xf32>, %s5: memref<16384xf32>) {
    %c256 = arith.constant 256 : index
    %c32768 = arith.constant 32768 : index
    %c8192 = arith.constant 8192 : index
    %c128 = arith.constant 128 : index
    %c4194304 = arith.constant 4194304 : index
    %c16384 = arith.constant 16384 : index
    %c1024 = arith.constant 1024 : index
    %c4096 = arith.constant 4096 : index
    %ws_s7_8388608_s0 = memref.alloc() : memref<8388608xf32>
    %s7 = memref.alloc() : memref<4194304xf32>
    %s8 = memref.alloc() : memref<4194304xf32>
    %ws_s9_8388608_s2 = memref.alloc() : memref<8388608xf32>
    %s10 = memref.alloc() : memref<4194304xf32>
    %ws_s11_16777216_s4 = memref.alloc() : memref<16777216xf32>
    func.call @split_partials(%s6, %s0, %ws_s7_8388608_s0, %c256, %c32768, %c8192) {kcert.stage = "s0_archived_gemm_splitk_0"} : (memref<2097152xf32>, memref<536870912xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s7_8388608_s0, %s7, %s1, %c128) {kcert.stage = "s0_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<4194304xf32>, memref<32768xf32>, index) -> ()
    func.call @tensor_op(%s7, %s8, %c4194304) {kcert.stage = "s1_archived_elementwise"} : (memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @split_partials_0(%s8, %s2, %ws_s9_8388608_s2, %c256, %c32768, %c16384) {kcert.stage = "s2_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<1073741824xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s9_8388608_s2, %s10, %s3, %c128) {kcert.stage = "s2_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<4194304xf32>, memref<32768xf32>, index) -> ()
    func.call @split_partials_1(%s10, %s4, %ws_s11_16777216_s4, %c1024, %c16384, %c4096) {kcert.stage = "s4_archived_gemm_splitk_0"} : (memref<4194304xf32>, memref<536870912xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @split_reduce_1(%ws_s11_16777216_s4, %s11, %s5, %c128) {kcert.stage = "s4_archived_gemm_splitk_1"} : (memref<16777216xf32>, memref<2097152xf32>, memref<16384xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<2097152xf32>, %b: memref<536870912xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 16384 : index
    %n = arith.constant 32768 : index
    %pb = arith.constant 16384 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 8192 : index
    %sa = arith.constant 8192 : index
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
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<8388608xf32>, %out: memref<4194304xf32>, %bias: memref<32768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 32768 : index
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
          %x = memref.load %w[%index] : memref<8388608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<32768xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<4194304xf32>, %buf1: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<4194304xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf1[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<4194304xf32>, %b: memref<1073741824xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 32768 : index
    %pb = arith.constant 32768 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 16384 : index
    %sa = arith.constant 16384 : index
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
          %bv = memref.load %b[%b_index] : memref<1073741824xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_0(%w: memref<8388608xf32>, %out: memref<4194304xf32>, %bias: memref<32768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 32768 : index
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
          %x = memref.load %w[%index] : memref<8388608xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<32768xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_1(%a: memref<4194304xf32>, %b: memref<536870912xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32768 : index
    %n = arith.constant 16384 : index
    %pb = arith.constant 32768 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 4096 : index
    %sa = arith.constant 4096 : index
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
          %bv = memref.load %b[%b_index] : memref<536870912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_1(%w: memref<16777216xf32>, %out: memref<2097152xf32>, %bias: memref<16384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 8 : index
    %n = arith.constant 16384 : index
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
          %x = memref.load %w[%index] : memref<16777216xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<16384xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
