module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s34: memref<8388608xf32>, %s0: memref<8388608xf32>, %s36: memref<1048576xf32>, %s1: memref<1024xf32>, %s2: memref<1048576xf32>, %s38: memref<1048576xf32>, %s3: memref<1024xf32>, %s4: memref<1048576xf32>, %s40: memref<1048576xf32>, %s5: memref<1024xf32>, %s6: memref<1048576xf32>, %s42: memref<1048576xf32>, %s7: memref<1024xf32>, %s8: memref<1048576xf32>, %s44: memref<1048576xf32>, %s9: memref<1024xf32>, %s10: memref<1048576xf32>, %s46: memref<1048576xf32>, %s11: memref<1024xf32>, %s12: memref<1048576xf32>, %s48: memref<1048576xf32>, %s13: memref<1024xf32>, %s14: memref<1048576xf32>, %s50: memref<1048576xf32>, %s15: memref<1024xf32>, %s16: memref<1048576xf32>, %s52: memref<1048576xf32>, %s17: memref<1024xf32>, %s18: memref<1048576xf32>, %s54: memref<1048576xf32>, %s19: memref<1024xf32>, %s20: memref<1048576xf32>, %s56: memref<1048576xf32>, %s21: memref<1024xf32>, %s22: memref<1048576xf32>, %s58: memref<1048576xf32>, %s23: memref<1024xf32>, %s24: memref<1048576xf32>, %s60: memref<1048576xf32>, %s25: memref<1024xf32>, %s26: memref<1048576xf32>, %s62: memref<1048576xf32>, %s27: memref<1024xf32>, %s28: memref<1048576xf32>, %s64: memref<1048576xf32>, %s29: memref<1024xf32>, %s30: memref<1048576xf32>, %s66: memref<1048576xf32>, %s31: memref<1024xf32>, %s32: memref<8388608xf32>, %s67: memref<8388608xf32>, %s33: memref<8192xf32>) {
    %c8192 = arith.constant 8192 : index
    %c1024 = arith.constant 1024 : index
    %ws_s35_8388608_s0 = memref.alloc() : memref<8388608xf32>
    func.call @split_partials(%s34, %s0, %ws_s35_8388608_s0, %c8192, %c1024, %c1024) {kcert.stage = "s0_archived_gemm_splitk_0"} : (memref<8388608xf32>, memref<8388608xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s35_8388608_s0, %s36, %s1, %c1024) {kcert.stage = "s0_archived_gemm_splitk_1"} : (memref<8388608xf32>, memref<1048576xf32>, memref<1024xf32>, index) -> ()
    func.call @split_partials_0(%s36, %s2, %s38, %s3, %c1024, %c1024, %c1024) {kcert.stage = "s2_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s38, %s4, %s40, %s5, %c1024, %c1024, %c1024) {kcert.stage = "s4_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s40, %s6, %s42, %s7, %c1024, %c1024, %c1024) {kcert.stage = "s6_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s42, %s8, %s44, %s9, %c1024, %c1024, %c1024) {kcert.stage = "s8_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s44, %s10, %s46, %s11, %c1024, %c1024, %c1024) {kcert.stage = "s10_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s46, %s12, %s48, %s13, %c1024, %c1024, %c1024) {kcert.stage = "s12_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s48, %s14, %s50, %s15, %c1024, %c1024, %c1024) {kcert.stage = "s14_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s50, %s16, %s52, %s17, %c1024, %c1024, %c1024) {kcert.stage = "s16_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s52, %s18, %s54, %s19, %c1024, %c1024, %c1024) {kcert.stage = "s18_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s54, %s20, %s56, %s21, %c1024, %c1024, %c1024) {kcert.stage = "s20_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s56, %s22, %s58, %s23, %c1024, %c1024, %c1024) {kcert.stage = "s22_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s58, %s24, %s60, %s25, %c1024, %c1024, %c1024) {kcert.stage = "s24_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s60, %s26, %s62, %s27, %c1024, %c1024, %c1024) {kcert.stage = "s26_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s62, %s28, %s64, %s29, %c1024, %c1024, %c1024) {kcert.stage = "s28_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_0(%s64, %s30, %s66, %s31, %c1024, %c1024, %c1024) {kcert.stage = "s30_archived_gemm_splitk"} : (memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @split_partials_1(%s66, %s32, %s67, %s33, %c1024, %c8192, %c1024) {kcert.stage = "s32_archived_gemm_splitk"} : (memref<1048576xf32>, memref<8388608xf32>, memref<8388608xf32>, memref<8192xf32>, index, index, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<8388608xf32>, %b: memref<8388608xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 8192 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 1024 : index
    %sa = arith.constant 1024 : index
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
          %bv = memref.load %b[%b_index] : memref<8388608xf32>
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

  func.func @split_reduce(%w: memref<8388608xf32>, %out: memref<1048576xf32>, %bias: memref<1024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 8 : index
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
          %x = memref.load %w[%index] : memref<8388608xf32>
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

  func.func @split_partials_0(%a: memref<1048576xf32>, %b: memref<1048576xf32>, %c: memref<1048576xf32>, %bias: memref<1024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 1024 : index
    %pb = arith.constant 1024 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<1024xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %e_p0 = arith.cmpf ole, %e_v, %lit00000000 : f32
        %e_r0 = arith.select %e_p0, %lit00000000, %e_v : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_r0, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_partials_1(%a: memref<1048576xf32>, %b: memref<8388608xf32>, %c: memref<8388608xf32>, %bias: memref<8192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1024 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 1024 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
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
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<8192xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
