module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s34: memref<8388608xf32>, %s0: memref<8388608xf32>, %s1: memref<1024xf32>, %s2: memref<1048576xf32>, %s3: memref<1024xf32>, %s4: memref<1048576xf32>, %s5: memref<1024xf32>, %s6: memref<1048576xf32>, %s7: memref<1024xf32>, %s8: memref<1048576xf32>, %s9: memref<1024xf32>, %s10: memref<1048576xf32>, %s11: memref<1024xf32>, %s12: memref<1048576xf32>, %s13: memref<1024xf32>, %s14: memref<1048576xf32>, %s15: memref<1024xf32>, %s16: memref<1048576xf32>, %s17: memref<1024xf32>, %s18: memref<1048576xf32>, %s19: memref<1024xf32>, %s20: memref<1048576xf32>, %s21: memref<1024xf32>, %s22: memref<1048576xf32>, %s23: memref<1024xf32>, %s24: memref<1048576xf32>, %s25: memref<1024xf32>, %s26: memref<1048576xf32>, %s27: memref<1024xf32>, %s28: memref<1048576xf32>, %s29: memref<1024xf32>, %s30: memref<1048576xf32>, %s31: memref<1024xf32>, %s32: memref<8388608xf32>, %s67: memref<8388608xf32>, %s33: memref<8192xf32>) {
    %c4096 = arith.constant 4096 : index
    %c1024 = arith.constant 1024 : index
    %c2048 = arith.constant 2048 : index
    %c512 = arith.constant 512 : index
    %c8192 = arith.constant 8192 : index
    %ws_s35_4194304_s0 = memref.alloc() : memref<4194304xf32>
    %s36 = memref.alloc() : memref<1048576xf32>
    %ws_s37_2097152_s2 = memref.alloc() : memref<2097152xf32>
    %s38 = memref.alloc() : memref<1048576xf32>
    %ws_s39_2097152_s4 = memref.alloc() : memref<2097152xf32>
    %s40 = memref.alloc() : memref<1048576xf32>
    %ws_s41_2097152_s6 = memref.alloc() : memref<2097152xf32>
    %s42 = memref.alloc() : memref<1048576xf32>
    %ws_s43_2097152_s8 = memref.alloc() : memref<2097152xf32>
    %s44 = memref.alloc() : memref<1048576xf32>
    %ws_s45_2097152_s10 = memref.alloc() : memref<2097152xf32>
    %s46 = memref.alloc() : memref<1048576xf32>
    %ws_s47_2097152_s12 = memref.alloc() : memref<2097152xf32>
    %s48 = memref.alloc() : memref<1048576xf32>
    %ws_s49_2097152_s14 = memref.alloc() : memref<2097152xf32>
    %s50 = memref.alloc() : memref<1048576xf32>
    %ws_s51_2097152_s16 = memref.alloc() : memref<2097152xf32>
    %s52 = memref.alloc() : memref<1048576xf32>
    %ws_s53_2097152_s18 = memref.alloc() : memref<2097152xf32>
    %s54 = memref.alloc() : memref<1048576xf32>
    %ws_s55_2097152_s20 = memref.alloc() : memref<2097152xf32>
    %s56 = memref.alloc() : memref<1048576xf32>
    %ws_s57_2097152_s22 = memref.alloc() : memref<2097152xf32>
    %s58 = memref.alloc() : memref<1048576xf32>
    %ws_s59_2097152_s24 = memref.alloc() : memref<2097152xf32>
    %s60 = memref.alloc() : memref<1048576xf32>
    %ws_s61_2097152_s26 = memref.alloc() : memref<2097152xf32>
    %s62 = memref.alloc() : memref<1048576xf32>
    %ws_s63_2097152_s28 = memref.alloc() : memref<2097152xf32>
    %s64 = memref.alloc() : memref<1048576xf32>
    %ws_s65_2097152_s30 = memref.alloc() : memref<2097152xf32>
    %s66 = memref.alloc() : memref<1048576xf32>
    func.call @split_partials(%s34, %s0, %ws_s35_4194304_s0, %c4096, %c1024, %c2048) {kcert.stage = "s0_archived_gemm_splitk_0"} : (memref<8388608xf32>, memref<8388608xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s35_4194304_s0, %s36, %s1, %c1024) {kcert.stage = "s0_archived_gemm_splitk_1"} : (memref<4194304xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s36, %s2, %ws_s37_2097152_s2, %c2048, %c1024, %c512) {kcert.stage = "s2_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s37_2097152_s2, %s38, %s3, %c1024) {kcert.stage = "s2_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s38, %s4, %ws_s39_2097152_s4, %c2048, %c1024, %c512) {kcert.stage = "s4_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s39_2097152_s4, %s40, %s5, %c1024) {kcert.stage = "s4_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s40, %s6, %ws_s41_2097152_s6, %c2048, %c1024, %c512) {kcert.stage = "s6_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s41_2097152_s6, %s42, %s7, %c1024) {kcert.stage = "s6_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s42, %s8, %ws_s43_2097152_s8, %c2048, %c1024, %c512) {kcert.stage = "s8_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s43_2097152_s8, %s44, %s9, %c1024) {kcert.stage = "s8_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s44, %s10, %ws_s45_2097152_s10, %c2048, %c1024, %c512) {kcert.stage = "s10_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s45_2097152_s10, %s46, %s11, %c1024) {kcert.stage = "s10_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s46, %s12, %ws_s47_2097152_s12, %c2048, %c1024, %c512) {kcert.stage = "s12_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s47_2097152_s12, %s48, %s13, %c1024) {kcert.stage = "s12_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s48, %s14, %ws_s49_2097152_s14, %c2048, %c1024, %c512) {kcert.stage = "s14_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s49_2097152_s14, %s50, %s15, %c1024) {kcert.stage = "s14_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s50, %s16, %ws_s51_2097152_s16, %c2048, %c1024, %c512) {kcert.stage = "s16_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s51_2097152_s16, %s52, %s17, %c1024) {kcert.stage = "s16_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s52, %s18, %ws_s53_2097152_s18, %c2048, %c1024, %c512) {kcert.stage = "s18_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s53_2097152_s18, %s54, %s19, %c1024) {kcert.stage = "s18_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s54, %s20, %ws_s55_2097152_s20, %c2048, %c1024, %c512) {kcert.stage = "s20_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s55_2097152_s20, %s56, %s21, %c1024) {kcert.stage = "s20_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s56, %s22, %ws_s57_2097152_s22, %c2048, %c1024, %c512) {kcert.stage = "s22_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s57_2097152_s22, %s58, %s23, %c1024) {kcert.stage = "s22_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s58, %s24, %ws_s59_2097152_s24, %c2048, %c1024, %c512) {kcert.stage = "s24_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s59_2097152_s24, %s60, %s25, %c1024) {kcert.stage = "s24_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s60, %s26, %ws_s61_2097152_s26, %c2048, %c1024, %c512) {kcert.stage = "s26_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s61_2097152_s26, %s62, %s27, %c1024) {kcert.stage = "s26_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s62, %s28, %ws_s63_2097152_s28, %c2048, %c1024, %c512) {kcert.stage = "s28_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s63_2097152_s28, %s64, %s29, %c1024) {kcert.stage = "s28_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s64, %s30, %ws_s65_2097152_s30, %c2048, %c1024, %c512) {kcert.stage = "s30_archived_gemm_splitk_0"} : (memref<1048576xf32>, memref<1048576xf32>, memref<2097152xf32>, index, index, index) -> ()
    func.call @split_reduce_0(%ws_s65_2097152_s30, %s66, %s31, %c1024) {kcert.stage = "s30_archived_gemm_splitk_1"} : (memref<2097152xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @l3_addmm(%s66, %s32, %s67, %s33, %c1024, %c8192, %c1024) {kcert.stage = "s32_archived_gemm_tiles"} : (memref<1048576xf32>, memref<8388608xf32>, memref<8388608xf32>, memref<8192xf32>, index, index, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<8388608xf32>, %b: memref<8388608xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 8192 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 2048 : index
    %sa = arith.constant 2048 : index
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
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<4194304xf32>, %out: memref<1048576xf32>, %bias: memref<1024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 4 : index
    %n = arith.constant 1024 : index
    %slice_pitch = arith.constant 1048576 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<4194304xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<1024xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_0(%a: memref<1048576xf32>, %b: memref<1048576xf32>, %c: memref<2097152xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 1024 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 512 : index
    %sa = arith.constant 512 : index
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
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<2097152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce_0(%w: memref<2097152xf32>, %out: memref<1048576xf32>, %bias: memref<1024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 1024 : index
    %slice_pitch = arith.constant 1048576 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<2097152xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<1024xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %p1 = arith.cmpf ole, %t0, %f0 : f32
        %t1 = arith.select %p1, %f0, %t0 : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t1, %out[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<1048576xf32>, %b: memref<8388608xf32>, %c: memref<8388608xf32>, %bias: memref<8192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<8192xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
