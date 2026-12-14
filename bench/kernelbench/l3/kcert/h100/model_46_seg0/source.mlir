module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s7: memref<104857600xf32>, %s0: memref<24576xf32>, %s6: memref<1xi64>, %s4: memref<48xf32>, %s5: memref<48xf32>, %s2: memref<48xf32>, %s3: memref<48xf32>, %s1: memref<16384xf32>, %s24: memref<33554432xf32>) {
    %c204800 = arith.constant 204800 : index
    %c48 = arith.constant 48 : index
    %c512 = arith.constant 512 : index
    %c1 = arith.constant 1 : index
    %c9830400 = arith.constant 9830400 : index
    %c0 = arith.constant 0 : index
    %c2048 = arith.constant 2048 : index
    %c33554432 = arith.constant 33554432 : index
    %c6553600 = arith.constant 6553600 : index
    %c65536 = arith.constant 65536 : index
    %c100 = arith.constant 100 : index
    %s8 = memref.alloc() : memref<9830400xf32>
    %ws_bn_24576_a_s2 = memref.alloc() : memref<24576xf32>
    %ws_bn_24576_b_s2 = memref.alloc() : memref<24576xf32>
    %s11 = memref.alloc() : memref<48xf32>
    %s12 = memref.alloc() : memref<48xf32>
    %ws_bn_48_var_s2 = memref.alloc() : memref<48xf32>
    %s10 = memref.alloc() : memref<9830400xf32>
    %s13 = memref.alloc() : memref<9830400xf32>
    %s14 = memref.alloc() : memref<65536xf32>
    %s15 = memref.alloc() : memref<33554432xf32>
    %ws_bmm_pack_a_6553600_s8 = memref.alloc() : memref<6553600xf32>
    %s16 = memref.alloc() : memref<33554432xf32>
    %s17 = memref.alloc() : memref<33554432xf32>
    %ws_reduce_524288_partial_s10 = memref.alloc() : memref<524288xf32>
    %s18 = memref.alloc() : memref<65536xf32>
    %s19 = memref.alloc() : memref<65536xf32>
    %s20 = memref.alloc() : memref<33554432xf32>
    %s21 = memref.alloc() : memref<33554432xf32>
    %ws_reduce_65536_partial_s14 = memref.alloc() : memref<65536xf32>
    %s22 = memref.alloc() : memref<2048xf32>
    %s23 = memref.alloc() : memref<2048xf32>
    %sv_s13_0 = memref.subview %s13[%c0][9830384][1] : memref<9830400xf32> to memref<9830384xf32, strided<[1], offset: ?>>
    func.call @l3_bmm(%s7, %s0, %s8, %c204800, %c48, %c512) {kcert.stage = "s0_archived_bmm_tiles"} : (memref<104857600xf32>, memref<24576xf32>, memref<9830400xf32>, index, index, index) -> ()
    func.call @tensor_op(%s6, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s8, %ws_bn_24576_a_s2, %ws_bn_24576_b_s2, %c48) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<9830400xf32>, memref<24576xf32>, memref<24576xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s8, %ws_bn_24576_a_s2, %ws_bn_24576_b_s2, %s11, %s12, %ws_bn_48_var_s2, %s4, %s5, %c48) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<9830400xf32>, memref<24576xf32>, memref<24576xf32>, memref<48xf32>, memref<48xf32>, memref<48xf32>, memref<48xf32>, memref<48xf32>, index) -> ()
    func.call @bn_apply(%s8, %s11, %s12, %s2, %s3, %s10, %c9830400) {kcert.stage = "s3_archived_bn_apply"} : (memref<9830400xf32>, memref<48xf32>, memref<48xf32>, memref<48xf32>, memref<48xf32>, memref<9830400xf32>, index) -> ()
    func.call @softmax_row(%s10, %s13, %c204800) {kcert.stage = "s4_archived_softmax_row"} : (memref<9830400xf32>, memref<9830400xf32>, index) -> ()
    func.call @reduce(%sv_s13_0, %s14, %c2048) {kcert.stage = "s6_archived_reduce"} : (memref<9830384xf32, strided<[1], offset: ?>>, memref<65536xf32>, index) -> ()
    func.call @tensor_op_0(%s14, %s1, %s15, %c33554432) {kcert.stage = "s7_archived_elementwise"} : (memref<65536xf32>, memref<16384xf32>, memref<33554432xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s13_0, %ws_bmm_pack_a_6553600_s8, %c6553600) {kcert.stage = "s8_archived_bmm_tiles_0"} : (memref<9830384xf32, strided<[1], offset: ?>>, memref<6553600xf32>, index) -> ()
    func.call @l3_bmm_0(%ws_bmm_pack_a_6553600_s8, %s7, %s16, %c65536, %c512, %c100) {kcert.stage = "s8_archived_bmm_tiles_1"} : (memref<6553600xf32>, memref<104857600xf32>, memref<33554432xf32>, index, index, index) -> ()
    func.call @tensor_op_2(%s16, %s15, %s17, %c33554432) {kcert.stage = "s9_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @reduce_0(%s17, %ws_reduce_524288_partial_s10, %c2048) {kcert.stage = "s10_archived_reduce_0"} : (memref<33554432xf32>, memref<524288xf32>, index) -> ()
    func.call @reduce_1(%ws_reduce_524288_partial_s10, %s18, %c2048) {kcert.stage = "s10_archived_reduce_1"} : (memref<524288xf32>, memref<65536xf32>, index) -> ()
    func.call @tensor_op_3(%s18, %s19, %c65536) {kcert.stage = "s11_archived_elementwise"} : (memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @tensor_op_4(%s17, %s19, %s20, %c33554432) {kcert.stage = "s12_archived_elementwise"} : (memref<33554432xf32>, memref<65536xf32>, memref<33554432xf32>, index) -> ()
    func.call @tensor_op_5(%s20, %s21, %c33554432) {kcert.stage = "s13_archived_elementwise"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @reduce_2(%s21, %ws_reduce_65536_partial_s14, %c2048) {kcert.stage = "s14_archived_reduce_0"} : (memref<33554432xf32>, memref<65536xf32>, index) -> ()
    func.call @reduce_3(%ws_reduce_65536_partial_s14, %s22, %c1) {kcert.stage = "s14_archived_reduce_1"} : (memref<65536xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_6(%s22, %s23, %c2048) {kcert.stage = "s15_archived_elementwise"} : (memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @tensor_op_7(%s21, %s23, %s24, %c33554432) {kcert.stage = "s16_archived_elementwise"} : (memref<33554432xf32>, memref<2048xf32>, memref<33554432xf32>, index) -> ()
    return
  }

  func.func @l3_bmm(%a: memref<104857600xf32>, %b: memref<24576xf32>, %c: memref<9830400xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 48 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<104857600xf32>
          %bv = memref.load %b[%b_index] : memref<24576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<9830400xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 1 : i64
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1xi64>
      %r = arith.addi %x0, %scalar : i64
      memref.store %r, %buf0[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<9830400xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %chw = arith.constant 48 : index
    %chunk = arith.constant 400 : index
    %chunks = arith.constant 512 : index
    %per_plane = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<9830400xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<9830400xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<24576xf32>
        memref.store %t2, %partial2[%out_index] : memref<24576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<9830400xf32>, %partial: memref<24576xf32>, %partial2: memref<24576xf32>, %save_mean: memref<48xf32>, %save_invstd: memref<48xf32>, %variance: memref<48xf32>, %running_mean: memref<48xf32>, %running_var: memref<48xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 512 : index
    %hw = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48480000 : f32
    %fdegrees = arith.constant 0x4847FFC0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<9830400xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<24576xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<24576xf32>
          %r_next2 = arith.addf %acc2, %r_v2 : f32
          scf.yield %r_next, %r_next2 : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u, %fcount : f32
        %second = arith.divf %u2, %fcount : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %fzero : f32
        %var = arith.select %nonpositive, %fzero, %raw : f32
        %mean = arith.addf %shift, %m1 : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<48xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<48xf32>
        memref.store %var, %variance[%slot_index] : memref<48xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<48xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<48xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<48xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<48xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply(%x: memref<9830400xf32>, %save_mean: memref<48xf32>, %save_invstd: memref<48xf32>, %weight: memref<48xf32>, %bias: memref<48xf32>, %y: memref<9830400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 1 : index
    %channels = arith.constant 48 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<9830400xf32>
      %mean = memref.load %save_mean[%channel] : memref<48xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<48xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<48xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<48xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<9830400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row(%x: memref<9830400xf32>, %y: memref<9830400xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 48 : index
    %steps = arith.constant 3 : index
    %step_pitch = arith.constant 16 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity) -> (f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<9830400xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip0_1 = arith.addi %pstep_base, %col1 : index
          %vp0_1 = memref.load %x[%ip0_1] : memref<9830400xf32>
          %gtp0_1 = arith.cmpf ogt, %vp0_1, %np0_0 : f32
          %unp0_1 = arith.cmpf uno, %vp0_1, %vp0_1 : f32
          %orp0_1 = arith.select %gtp0_1, %vp0_1, %np0_0 : f32
          %np0_1 = arith.select %unp0_1, %vp0_1, %orp0_1 : f32
          %ip0_2 = arith.addi %pstep_base, %col2 : index
          %vp0_2 = memref.load %x[%ip0_2] : memref<9830400xf32>
          %gtp0_2 = arith.cmpf ogt, %vp0_2, %np0_1 : f32
          %unp0_2 = arith.cmpf uno, %vp0_2, %vp0_2 : f32
          %orp0_2 = arith.select %gtp0_2, %vp0_2, %np0_1 : f32
          %np0_2 = arith.select %unp0_2, %vp0_2, %orp0_2 : f32
          %ip0_3 = arith.addi %pstep_base, %col3 : index
          %vp0_3 = memref.load %x[%ip0_3] : memref<9830400xf32>
          %gtp0_3 = arith.cmpf ogt, %vp0_3, %np0_2 : f32
          %unp0_3 = arith.cmpf uno, %vp0_3, %vp0_3 : f32
          %orp0_3 = arith.select %gtp0_3, %vp0_3, %np0_2 : f32
          %np0_3 = arith.select %unp0_3, %vp0_3, %orp0_3 : f32
          %ip1_0 = arith.addi %pstep_base, %col4 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<9830400xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip1_1 = arith.addi %pstep_base, %col5 : index
          %vp1_1 = memref.load %x[%ip1_1] : memref<9830400xf32>
          %gtp1_1 = arith.cmpf ogt, %vp1_1, %np1_0 : f32
          %unp1_1 = arith.cmpf uno, %vp1_1, %vp1_1 : f32
          %orp1_1 = arith.select %gtp1_1, %vp1_1, %np1_0 : f32
          %np1_1 = arith.select %unp1_1, %vp1_1, %orp1_1 : f32
          %ip1_2 = arith.addi %pstep_base, %col6 : index
          %vp1_2 = memref.load %x[%ip1_2] : memref<9830400xf32>
          %gtp1_2 = arith.cmpf ogt, %vp1_2, %np1_1 : f32
          %unp1_2 = arith.cmpf uno, %vp1_2, %vp1_2 : f32
          %orp1_2 = arith.select %gtp1_2, %vp1_2, %np1_1 : f32
          %np1_2 = arith.select %unp1_2, %vp1_2, %orp1_2 : f32
          %ip1_3 = arith.addi %pstep_base, %col7 : index
          %vp1_3 = memref.load %x[%ip1_3] : memref<9830400xf32>
          %gtp1_3 = arith.cmpf ogt, %vp1_3, %np1_2 : f32
          %unp1_3 = arith.cmpf uno, %vp1_3, %vp1_3 : f32
          %orp1_3 = arith.select %gtp1_3, %vp1_3, %np1_2 : f32
          %np1_3 = arith.select %unp1_3, %vp1_3, %orp1_3 : f32
          %ip2_0 = arith.addi %pstep_base, %col8 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<9830400xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip2_1 = arith.addi %pstep_base, %col9 : index
          %vp2_1 = memref.load %x[%ip2_1] : memref<9830400xf32>
          %gtp2_1 = arith.cmpf ogt, %vp2_1, %np2_0 : f32
          %unp2_1 = arith.cmpf uno, %vp2_1, %vp2_1 : f32
          %orp2_1 = arith.select %gtp2_1, %vp2_1, %np2_0 : f32
          %np2_1 = arith.select %unp2_1, %vp2_1, %orp2_1 : f32
          %ip2_2 = arith.addi %pstep_base, %col10 : index
          %vp2_2 = memref.load %x[%ip2_2] : memref<9830400xf32>
          %gtp2_2 = arith.cmpf ogt, %vp2_2, %np2_1 : f32
          %unp2_2 = arith.cmpf uno, %vp2_2, %vp2_2 : f32
          %orp2_2 = arith.select %gtp2_2, %vp2_2, %np2_1 : f32
          %np2_2 = arith.select %unp2_2, %vp2_2, %orp2_2 : f32
          %ip2_3 = arith.addi %pstep_base, %col11 : index
          %vp2_3 = memref.load %x[%ip2_3] : memref<9830400xf32>
          %gtp2_3 = arith.cmpf ogt, %vp2_3, %np2_2 : f32
          %unp2_3 = arith.cmpf uno, %vp2_3, %vp2_3 : f32
          %orp2_3 = arith.select %gtp2_3, %vp2_3, %np2_2 : f32
          %np2_3 = arith.select %unp2_3, %vp2_3, %orp2_3 : f32
          %ip3_0 = arith.addi %pstep_base, %col12 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<9830400xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip3_1 = arith.addi %pstep_base, %col13 : index
          %vp3_1 = memref.load %x[%ip3_1] : memref<9830400xf32>
          %gtp3_1 = arith.cmpf ogt, %vp3_1, %np3_0 : f32
          %unp3_1 = arith.cmpf uno, %vp3_1, %vp3_1 : f32
          %orp3_1 = arith.select %gtp3_1, %vp3_1, %np3_0 : f32
          %np3_1 = arith.select %unp3_1, %vp3_1, %orp3_1 : f32
          %ip3_2 = arith.addi %pstep_base, %col14 : index
          %vp3_2 = memref.load %x[%ip3_2] : memref<9830400xf32>
          %gtp3_2 = arith.cmpf ogt, %vp3_2, %np3_1 : f32
          %unp3_2 = arith.cmpf uno, %vp3_2, %vp3_2 : f32
          %orp3_2 = arith.select %gtp3_2, %vp3_2, %np3_1 : f32
          %np3_2 = arith.select %unp3_2, %vp3_2, %orp3_2 : f32
          %ip3_3 = arith.addi %pstep_base, %col15 : index
          %vp3_3 = memref.load %x[%ip3_3] : memref<9830400xf32>
          %gtp3_3 = arith.cmpf ogt, %vp3_3, %np3_2 : f32
          %unp3_3 = arith.cmpf uno, %vp3_3, %vp3_3 : f32
          %orp3_3 = arith.select %gtp3_3, %vp3_3, %np3_2 : f32
          %np3_3 = arith.select %unp3_3, %vp3_3, %orp3_3 : f32
          scf.yield %np0_3, %np1_3, %np2_3, %np3_3 : f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m2, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m2, %m2 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m2, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m2, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m3, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m3, %m3 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m3, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m3, %ormt0_1 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_1, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_1, %mt0_1 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_1, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_1, %ormt1_0 : f32
        %s0, %s1, %s2, %s3 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero) -> (f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<9830400xf32>
          %dq0_0 = arith.subf %vq0_0, %mt1_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq0_1 = arith.addi %qstep_base, %col1 : index
          %vq0_1 = memref.load %x[%iq0_1] : memref<9830400xf32>
          %dq0_1 = arith.subf %vq0_1, %mt1_0 : f32
          %eq0_1 = math.exp %dq0_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_1 = arith.addf %nq0_0, %eq0_1 : f32
          %iq0_2 = arith.addi %qstep_base, %col2 : index
          %vq0_2 = memref.load %x[%iq0_2] : memref<9830400xf32>
          %dq0_2 = arith.subf %vq0_2, %mt1_0 : f32
          %eq0_2 = math.exp %dq0_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_2 = arith.addf %nq0_1, %eq0_2 : f32
          %iq0_3 = arith.addi %qstep_base, %col3 : index
          %vq0_3 = memref.load %x[%iq0_3] : memref<9830400xf32>
          %dq0_3 = arith.subf %vq0_3, %mt1_0 : f32
          %eq0_3 = math.exp %dq0_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_3 = arith.addf %nq0_2, %eq0_3 : f32
          %iq1_0 = arith.addi %qstep_base, %col4 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<9830400xf32>
          %dq1_0 = arith.subf %vq1_0, %mt1_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq1_1 = arith.addi %qstep_base, %col5 : index
          %vq1_1 = memref.load %x[%iq1_1] : memref<9830400xf32>
          %dq1_1 = arith.subf %vq1_1, %mt1_0 : f32
          %eq1_1 = math.exp %dq1_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_1 = arith.addf %nq1_0, %eq1_1 : f32
          %iq1_2 = arith.addi %qstep_base, %col6 : index
          %vq1_2 = memref.load %x[%iq1_2] : memref<9830400xf32>
          %dq1_2 = arith.subf %vq1_2, %mt1_0 : f32
          %eq1_2 = math.exp %dq1_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_2 = arith.addf %nq1_1, %eq1_2 : f32
          %iq1_3 = arith.addi %qstep_base, %col7 : index
          %vq1_3 = memref.load %x[%iq1_3] : memref<9830400xf32>
          %dq1_3 = arith.subf %vq1_3, %mt1_0 : f32
          %eq1_3 = math.exp %dq1_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_3 = arith.addf %nq1_2, %eq1_3 : f32
          %iq2_0 = arith.addi %qstep_base, %col8 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<9830400xf32>
          %dq2_0 = arith.subf %vq2_0, %mt1_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq2_1 = arith.addi %qstep_base, %col9 : index
          %vq2_1 = memref.load %x[%iq2_1] : memref<9830400xf32>
          %dq2_1 = arith.subf %vq2_1, %mt1_0 : f32
          %eq2_1 = math.exp %dq2_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_1 = arith.addf %nq2_0, %eq2_1 : f32
          %iq2_2 = arith.addi %qstep_base, %col10 : index
          %vq2_2 = memref.load %x[%iq2_2] : memref<9830400xf32>
          %dq2_2 = arith.subf %vq2_2, %mt1_0 : f32
          %eq2_2 = math.exp %dq2_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_2 = arith.addf %nq2_1, %eq2_2 : f32
          %iq2_3 = arith.addi %qstep_base, %col11 : index
          %vq2_3 = memref.load %x[%iq2_3] : memref<9830400xf32>
          %dq2_3 = arith.subf %vq2_3, %mt1_0 : f32
          %eq2_3 = math.exp %dq2_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_3 = arith.addf %nq2_2, %eq2_3 : f32
          %iq3_0 = arith.addi %qstep_base, %col12 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<9830400xf32>
          %dq3_0 = arith.subf %vq3_0, %mt1_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq3_1 = arith.addi %qstep_base, %col13 : index
          %vq3_1 = memref.load %x[%iq3_1] : memref<9830400xf32>
          %dq3_1 = arith.subf %vq3_1, %mt1_0 : f32
          %eq3_1 = math.exp %dq3_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_1 = arith.addf %nq3_0, %eq3_1 : f32
          %iq3_2 = arith.addi %qstep_base, %col14 : index
          %vq3_2 = memref.load %x[%iq3_2] : memref<9830400xf32>
          %dq3_2 = arith.subf %vq3_2, %mt1_0 : f32
          %eq3_2 = math.exp %dq3_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_2 = arith.addf %nq3_1, %eq3_2 : f32
          %iq3_3 = arith.addi %qstep_base, %col15 : index
          %vq3_3 = memref.load %x[%iq3_3] : memref<9830400xf32>
          %dq3_3 = arith.subf %vq3_3, %mt1_0 : f32
          %eq3_3 = math.exp %dq3_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_3 = arith.addf %nq3_2, %eq3_3 : f32
          scf.yield %nq0_3, %nq1_3, %nq2_3, %nq3_3 : f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s2 : f32
        %st0_1 = arith.addf %s1, %s3 : f32
        %st1_0 = arith.addf %st0_0, %st0_1 : f32
        %inverse = arith.divf %unit, %st1_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<9830400xf32>
        %difference = arith.subf %xv, %mt1_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<9830400xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @reduce(%input: memref<9830384xf32, strided<[1], offset: ?>>, %output: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 32 : index
    %lanes = arith.constant 100 : index
    %sk = arith.constant 48 : index
    %k4800 = arith.constant 4800 : index
    %k1 = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k4800 : index
      %o_addr = arith.addi %o_t0, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k1 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<9830384xf32, strided<[1], offset: ?>>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %total, %output[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<65536xf32>, %buf1: memref<16384xf32>, %buf2: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q0 = arith.divui %i, %c16384 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c32 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s0] : memref<65536xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c32 : index
      %a1_t2 = arith.muli %a1_c2, %c1 : index
      %a1_q1 = arith.divui %i, %c32 : index
      %a1_c1 = arith.remui %a1_q1, %c512 : index
      %a1_t1 = arith.muli %a1_c1, %c32 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<16384xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<9830384xf32, strided<[1], offset: ?>>, %buf1: memref<6553600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c48 = arith.constant 48 : index
    %c100 = arith.constant 100 : index
    %c2048 = arith.constant 2048 : index
    %c3200 = arith.constant 3200 : index
    %c4800 = arith.constant 4800 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c100 : index
      %a0_t2 = arith.muli %a0_c2, %c48 : index
      %a0_q1 = arith.divui %i, %c100 : index
      %a0_c1 = arith.remui %a0_q1, %c32 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c3200 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c4800 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<9830384xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<6553600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm_0(%a: memref<6553600xf32>, %b: memref<104857600xf32>, %c: memref<33554432xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 100 : index
    %n = arith.constant 512 : index
    %rb = arith.constant 32 : index
    %sb = arith.constant 51200 : index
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
          %av = memref.load %a[%a_index] : memref<6553600xf32>
          %bv = memref.load %b[%b_index] : memref<104857600xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<33554432xf32>, %buf1: memref<33554432xf32>, %buf2: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<33554432xf32>
      %a1_q2 = arith.addi %i, %zero : index
      %a1_c2 = arith.remui %a1_q2, %c512 : index
      %a1_t2 = arith.muli %a1_c2, %c32 : index
      %a1_q1 = arith.divui %i, %c512 : index
      %a1_c1 = arith.remui %a1_q1, %c32 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c16384 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c16384 : index
      %a1_s0 = arith.addi %a1_t2, %a1_t1 : index
      %a1_s1 = arith.addi %a1_s0, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s1] : memref<33554432xf32>
      %r = arith.subf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @reduce_0(%input: memref<33554432xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 256 : index
    %lanes = arith.constant 64 : index
    %sk = arith.constant 8 : index
    %k16384 = arith.constant 16384 : index
    %k8 = arith.constant 8 : index
    %k1 = arith.constant 1 : index
    %k512 = arith.constant 512 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k16384 : index
      %o_addr = arith.addi %o_t0, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_c1 = arith.remui %position, %k8 : index
        %p_t1 = arith.muli %p_c1, %k1 : index
        %p_q0 = arith.divui %position, %k8 : index
        %p_t0 = arith.muli %p_q0, %k512 : index
        %p_s0 = arith.addi %p_t1, %p_t0 : index
        %p_addr = arith.addi %p_s0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<33554432xf32>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %total, %output[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_1(%input: memref<524288xf32>, %output: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 32 : index
    %lanes = arith.constant 8 : index
    %sk = arith.constant 1 : index
    %k256 = arith.constant 256 : index
    %k8 = arith.constant 8 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k256 : index
      %o_addr = arith.addi %o_t0, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k8 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<524288xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<65536xf32>, %buf1: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<65536xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<65536xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<33554432xf32>, %buf1: memref<65536xf32>, %buf2: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<33554432xf32>
      %a1_q1 = arith.divui %i, %c512 : index
      %a1_c1 = arith.remui %a1_q1, %c32 : index
      %a1_t1 = arith.muli %a1_c1, %c1 : index
      %a1_q0 = arith.divui %i, %c16384 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c32 : index
      %a1_s0 = arith.addi %a1_t1, %a1_t0 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<65536xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<33554432xf32>, %buf1: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c512 = arith.constant 512 : index
    %c2048 = arith.constant 2048 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c32 : index
      %a0_t2 = arith.muli %a0_c2, %c512 : index
      %a0_q1 = arith.divui %i, %c32 : index
      %a0_c1 = arith.remui %a0_q1, %c512 : index
      %a0_t1 = arith.muli %a0_c1, %c1 : index
      %a0_q0 = arith.divui %i, %c16384 : index
      %a0_c0 = arith.remui %a0_q0, %c2048 : index
      %a0_t0 = arith.muli %a0_c0, %c16384 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<33554432xf32>
      memref.store %x0, %buf1[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @reduce_2(%input: memref<33554432xf32>, %output: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 32 : index
    %lanes = arith.constant 512 : index
    %sk = arith.constant 32 : index
    %k16384 = arith.constant 16384 : index
    %k1 = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_t0 = arith.muli %outer, %k16384 : index
      %o_addr = arith.addi %o_t0, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k1 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<33554432xf32>
          %square = arith.mulf %loaded, %loaded : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %total, %output[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @reduce_3(%input: memref<65536xf32>, %output: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %inner = arith.constant 2048 : index
    %lanes = arith.constant 32 : index
    %sk = arith.constant 1 : index
    %k32 = arith.constant 32 : index
    %zero_float = arith.constant 0x00000000 : f32
    scf.for %outer = %zero to %count step %one {
      %o_addr = arith.addi %zero, %zero : index
      %base = arith.addi %o_addr, %zero : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %p_t0 = arith.muli %position, %k32 : index
        %p_addr = arith.addi %p_t0, %zero : index
        %column_offset = arith.addi %p_addr, %zero : index
        %column_base = arith.addi %base, %column_offset : index
        %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {
          %lane_offset = arith.muli %lane, %sk : index
          %address = arith.addi %column_base, %lane_offset : index
          %loaded = memref.load %input[%address] : memref<65536xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %root, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<2048xf32>, %buf1: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fmin = arith.constant 0x2B8CBCCC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2048xf32>
      %m_p = arith.cmpf ole, %x0, %fmin : f32
      %r = arith.select %m_p, %fmin, %x0 : f32
      memref.store %r, %buf1[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<33554432xf32>, %buf1: memref<2048xf32>, %buf2: memref<33554432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c2048 = arith.constant 2048 : index
    %c16384 = arith.constant 16384 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<33554432xf32>
      %a1_q0 = arith.divui %i, %c16384 : index
      %a1_c0 = arith.remui %a1_q0, %c2048 : index
      %a1_t0 = arith.muli %a1_c0, %c1 : index
      %x1 = memref.load %buf1[%a1_t0] : memref<2048xf32>
      %r = arith.divf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<33554432xf32>
    } {kcert.id = "elem"}
    return
  }
}
