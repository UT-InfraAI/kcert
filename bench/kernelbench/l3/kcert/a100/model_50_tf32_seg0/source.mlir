module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s5: memref<12582912xf32>, %s0: memref<1769472xf32>, %s1: memref<2304xf32>, %s7: memref<12582912xf32>, %s8: memref<12582912xf32>, %s4: memref<1048576xf32>, %s13: memref<201326592xf32>, %s14: memref<12582912xf32>, %s16: memref<12582912xf32>) {
    %c16384 = arith.constant 16384 : index
    %c2304 = arith.constant 2304 : index
    %c768 = arith.constant 768 : index
    %c0 = arith.constant 0 : index
    %c12582912 = arith.constant 12582912 : index
    %c196608 = arith.constant 196608 : index
    %c1024 = arith.constant 1024 : index
    %c64 = arith.constant 64 : index
    %c1048576 = arith.constant 1048576 : index
    %c201326592 = arith.constant 201326592 : index
    %c1536 = arith.constant 1536 : index
    %s6 = memref.alloc() : memref<37748736xf32>
    %s9 = memref.alloc() : memref<201326592xf32>
    %s11 = memref.alloc() : memref<1048576xi8>
    %s10 = memref.alloc() : memref<201326592xf32>
    %s12 = memref.alloc() : memref<201326592xf32>
    %s15 = memref.alloc() : memref<12582912xf32>
    %sv_s6_0 = memref.subview %s6[%c0][37747200][1] : memref<37748736xf32> to memref<37747200xf32, strided<[1], offset: ?>>
    %sv_s6_768 = memref.subview %s6[%c768][37747200][1] : memref<37748736xf32> to memref<37747200xf32, strided<[1], offset: ?>>
    %sv_s6_1536 = memref.subview %s6[%c1536][37747200][1] : memref<37748736xf32> to memref<37747200xf32, strided<[1], offset: ?>>
    func.call @split_partials(%s5, %s0, %s6, %s1, %c16384, %c2304, %c768) {kcert.stage = "s0_archived_gemm_splitk"} : (memref<12582912xf32>, memref<1769472xf32>, memref<37748736xf32>, memref<2304xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s6_0, %s7, %c12582912) {kcert.stage = "s1_archived_elementwise"} : (memref<37747200xf32, strided<[1], offset: ?>>, memref<12582912xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s6_768, %s8, %c12582912) {kcert.stage = "s2_archived_elementwise"} : (memref<37747200xf32, strided<[1], offset: ?>>, memref<12582912xf32>, index) -> ()
    func.call @l3_bmm(%s7, %s8, %s9, %c196608, %c1024, %c64) {kcert.stage = "s3_archived_bmm_single"} : (memref<12582912xf32>, memref<12582912xf32>, memref<201326592xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%s4, %s11, %c1048576) {kcert.stage = "s4_archived_elementwise"} : (memref<1048576xf32>, memref<1048576xi8>, index) -> ()
    func.call @tensor_op_2(%s9, %s10, %c201326592) {kcert.stage = "s5_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_3(%s10, %s11, %s12, %c201326592) {kcert.stage = "s6_archived_elementwise"} : (memref<201326592xf32>, memref<1048576xi8>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_4(%s12, %s13, %c201326592) {kcert.stage = "s7_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op(%sv_s6_1536, %s14, %c12582912) {kcert.stage = "s8_archived_elementwise"} : (memref<37747200xf32, strided<[1], offset: ?>>, memref<12582912xf32>, index) -> ()
    func.call @l3_bmm_sub(%s13, %s14, %s15) {kcert.stage = "s9_archived_bmm_tf32_sub"} : (memref<201326592xf32>, memref<12582912xf32>, memref<12582912xf32>) -> ()
    func.call @tensor_op_5(%s15, %s16, %c12582912) {kcert.stage = "s10_archived_elementwise"} : (memref<12582912xf32>, memref<12582912xf32>, index) -> ()
    return
  }

  func.func @split_partials(%a: memref<12582912xf32>, %b: memref<1769472xf32>, %c: memref<37748736xf32>, %bias: memref<2304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 2304 : index
    %pb = arith.constant 768 : index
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
          %av = memref.load %a[%a_index] : memref<12582912xf32>
          %bv = memref.load %b[%b_index] : memref<1769472xf32>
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
        %e_b = memref.load %bias[%column] : memref<2304xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<37748736xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<37747200xf32, strided<[1], offset: ?>>, %buf1: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c1024 = arith.constant 1024 : index
    %c2304 = arith.constant 2304 : index
    %c65536 = arith.constant 65536 : index
    %c786432 = arith.constant 786432 : index
    %c2359296 = arith.constant 2359296 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c64 : index
      %a0_c2 = arith.remui %a0_q2, %c1024 : index
      %a0_t2 = arith.muli %a0_c2, %c2304 : index
      %a0_q1 = arith.divui %i, %c65536 : index
      %a0_c1 = arith.remui %a0_q1, %c12 : index
      %a0_t1 = arith.muli %a0_c1, %c64 : index
      %a0_q0 = arith.divui %i, %c786432 : index
      %a0_c0 = arith.remui %a0_q0, %c16 : index
      %a0_t0 = arith.muli %a0_c0, %c2359296 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<37747200xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<37747200xf32, strided<[1], offset: ?>>, %buf1: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c1024 = arith.constant 1024 : index
    %c2304 = arith.constant 2304 : index
    %c65536 = arith.constant 65536 : index
    %c786432 = arith.constant 786432 : index
    %c2359296 = arith.constant 2359296 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c1024 : index
      %a0_t3 = arith.muli %a0_c3, %c2304 : index
      %a0_q2 = arith.divui %i, %c1024 : index
      %a0_c2 = arith.remui %a0_q2, %c64 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c65536 : index
      %a0_c1 = arith.remui %a0_q1, %c12 : index
      %a0_t1 = arith.muli %a0_c1, %c64 : index
      %a0_q0 = arith.divui %i, %c786432 : index
      %a0_c0 = arith.remui %a0_q0, %c16 : index
      %a0_t0 = arith.muli %a0_c0, %c2359296 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<37747200xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<12582912xf32>, %b: memref<12582912xf32>, %c: memref<201326592xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 1024 : index
    %rb = arith.constant 1024 : index
    %sb = arith.constant 65536 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<12582912xf32>
          %bv = memref.load %b[%b_index] : memref<12582912xf32>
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
        memref.store %dot, %c[%c_index] : memref<201326592xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<1048576xf32>, %buf1: memref<1048576xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fc = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1048576xf32>
      %lo = arith.cmpf ole, %x0, %fc : f32
      %hi = arith.cmpf ole, %fc, %x0 : f32
      %p = arith.andi %lo, %hi : i1
      %r = arith.extui %p : i1 to i8
      memref.store %r, %buf1[%i] : memref<1048576xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3E000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<201326592xf32>, %buf1: memref<1048576xi8>, %buf2: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    %fv = arith.constant 0xFF800000 : f32
    %zb = arith.constant 0 : i8
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c1024 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c1024 : index
      %a1_c2 = arith.remui %a1_q2, %c1024 : index
      %a1_t2 = arith.muli %a1_c2, %c1024 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<1048576xi8>
      %m = arith.cmpi ne, %x1, %zb : i8
      %r = arith.select %m, %fv, %x0 : f32
      memref.store %r, %buf2[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r_p = arith.cmpf ole, %x0, %f0 : f32
      %r = arith.select %r_p, %f0, %x0 : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_sub(%A: memref<201326592xf32>, %B: memref<12582912xf32>, %C: memref<12582912xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %batches = arith.constant 192 : index
    %N = arith.constant 64 : index
    %K = arith.constant 1024 : index
    %MN = arith.constant 65536 : index
    %P = arith.constant 1024 : index
    %Q = arith.constant 1024 : index
    %SA = arith.constant 1048576 : index
    %SB = arith.constant 65536 : index
    %SC = arith.constant 65536 : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %a_batch = arith.muli %b, %SA : index
      %c_batch = arith.muli %b, %SC : index
      %b_batch = arith.muli %b, %SB : index
      scf.for %mn = %zero to %MN step %one {
        %m = arith.divui %mn, %N : index
        %n = arith.remui %mn, %N : index
        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {
          %mp = arith.muli %m, %P : index
          %a_in = arith.addi %mp, %k : index
          %a_at = arith.addi %a_batch, %a_in : index
          %kn = arith.muli %k, %N : index
          %b_in = arith.addi %kn, %n : index
          %b_at = arith.addi %b_batch, %b_in : index
          %x = memref.load %A[%a_at] : memref<201326592xf32>
          %y = memref.load %B[%b_at] : memref<12582912xf32>
          %next = math.fma %x, %y, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_at = arith.addi %c_batch, %mn : index
        memref.store %dot, %C[%c_at] : memref<12582912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<12582912xf32>, %buf1: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c12 = arith.constant 12 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c768 = arith.constant 768 : index
    %c1024 = arith.constant 1024 : index
    %c65536 = arith.constant 65536 : index
    %c786432 = arith.constant 786432 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c64 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c64 : index
      %a0_c2 = arith.remui %a0_q2, %c12 : index
      %a0_t2 = arith.muli %a0_c2, %c65536 : index
      %a0_q1 = arith.divui %i, %c768 : index
      %a0_c1 = arith.remui %a0_q1, %c1024 : index
      %a0_t1 = arith.muli %a0_c1, %c64 : index
      %a0_q0 = arith.divui %i, %c786432 : index
      %a0_c0 = arith.remui %a0_q0, %c16 : index
      %a0_t0 = arith.muli %a0_c0, %c786432 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<12582912xf32>
      memref.store %x0, %buf1[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }
}
