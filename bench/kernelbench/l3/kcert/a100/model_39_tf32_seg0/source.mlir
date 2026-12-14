module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s24: memref<655360xf32>, %s0: memref<98304xf32>, %s2: memref<768xf32>, %s25: memref<15360xf32>, %s1: memref<196608xf32>, %s3: memref<768xf32>, %s2074: memref<1310720xf32>, %s2073: memref<2560xf32>, %s4: memref<196608xf32>, %s6: memref<768xf32>, %s5: memref<196608xf32>, %s7: memref<768xf32>, %s4123: memref<1310720xf32>, %s4122: memref<2560xf32>, %s8: memref<196608xf32>, %s10: memref<768xf32>, %s9: memref<196608xf32>, %s11: memref<768xf32>, %s6172: memref<1310720xf32>, %s6171: memref<2560xf32>, %s12: memref<196608xf32>, %s14: memref<768xf32>, %s13: memref<196608xf32>, %s15: memref<768xf32>, %s8221: memref<1310720xf32>, %s8220: memref<2560xf32>, %s16: memref<196608xf32>, %s18: memref<768xf32>, %s17: memref<196608xf32>, %s19: memref<768xf32>, %s10270: memref<1310720xf32>, %s10269: memref<2560xf32>, %s20: memref<196608xf32>, %s22: memref<768xf32>, %s21: memref<196608xf32>, %s23: memref<768xf32>, %s12319: memref<1310720xf32>, %s12318: memref<2560xf32>) {
    %c5120 = arith.constant 5120 : index
    %c768 = arith.constant 768 : index
    %c128 = arith.constant 128 : index
    %c0 = arith.constant 0 : index
    %c2560 = arith.constant 2560 : index
    %c256 = arith.constant 256 : index
    %c7680 = arith.constant 7680 : index
    %c10240 = arith.constant 10240 : index
    %c12800 = arith.constant 12800 : index
    %c15360 = arith.constant 15360 : index
    %hoist_3 = memref.alloc() : memref<3932160xf32>
    %ws_prnn0_h0_s0 = memref.alloc() : memref<2560xf32>
    %ws_prnn0_c0u_s0 = memref.alloc() : memref<2560xf32>
    %ws_prnn0_cnu_s0 = memref.alloc() : memref<2560xf32>
    %hoist_8197 = memref.alloc() : memref<3932160xf32>
    %ws_prnn4098_h0_s4098 = memref.alloc() : memref<2560xf32>
    %ws_prnn4098_c0u_s4098 = memref.alloc() : memref<2560xf32>
    %ws_prnn4098_cnu_s4098 = memref.alloc() : memref<2560xf32>
    %hoist_16391 = memref.alloc() : memref<3932160xf32>
    %ws_prnn8196_h0_s8196 = memref.alloc() : memref<2560xf32>
    %ws_prnn8196_c0u_s8196 = memref.alloc() : memref<2560xf32>
    %ws_prnn8196_cnu_s8196 = memref.alloc() : memref<2560xf32>
    %hoist_24585 = memref.alloc() : memref<3932160xf32>
    %ws_prnn12294_h0_s12294 = memref.alloc() : memref<2560xf32>
    %ws_prnn12294_c0u_s12294 = memref.alloc() : memref<2560xf32>
    %ws_prnn12294_cnu_s12294 = memref.alloc() : memref<2560xf32>
    %hoist_32779 = memref.alloc() : memref<3932160xf32>
    %ws_prnn16392_h0_s16392 = memref.alloc() : memref<2560xf32>
    %ws_prnn16392_c0u_s16392 = memref.alloc() : memref<2560xf32>
    %ws_prnn16392_cnu_s16392 = memref.alloc() : memref<2560xf32>
    %hoist_40973 = memref.alloc() : memref<3932160xf32>
    %ws_prnn20490_h0_s20490 = memref.alloc() : memref<2560xf32>
    %ws_prnn20490_c0u_s20490 = memref.alloc() : memref<2560xf32>
    %ws_prnn20490_cnu_s20490 = memref.alloc() : memref<2560xf32>
    %s12320 = memref.alloc() : memref<15360xf32>
    %sv_s25_0 = memref.subview %s25[%c0][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s25_2560 = memref.subview %s25[%c2560][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s25_5120 = memref.subview %s25[%c5120][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s25_7680 = memref.subview %s25[%c7680][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s25_10240 = memref.subview %s25[%c10240][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s25_12800 = memref.subview %s25[%c12800][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    func.call @l3_addmm(%s24, %s0, %hoist_3, %s2, %c5120, %c768, %c128) {kcert.stage = "s0_persistent_gru_0"} : (memref<655360xf32>, memref<98304xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_0, %ws_prnn0_h0_s0, %c2560) {kcert.stage = "s0_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s1, %s3, %hoist_3, %ws_prnn0_h0_s0, %ws_prnn0_c0u_s0, %s2074, %ws_prnn0_cnu_s0, %s2073) {kcert.stage = "s0_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s2074, %s4, %hoist_8197, %s6, %c5120, %c768, %c256) {kcert.stage = "s4098_persistent_gru_0"} : (memref<1310720xf32>, memref<196608xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_2560, %ws_prnn4098_h0_s4098, %c2560) {kcert.stage = "s4098_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s5, %s7, %hoist_8197, %ws_prnn4098_h0_s4098, %ws_prnn4098_c0u_s4098, %s4123, %ws_prnn4098_cnu_s4098, %s4122) {kcert.stage = "s4098_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s4123, %s8, %hoist_16391, %s10, %c5120, %c768, %c256) {kcert.stage = "s8196_persistent_gru_0"} : (memref<1310720xf32>, memref<196608xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_5120, %ws_prnn8196_h0_s8196, %c2560) {kcert.stage = "s8196_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s9, %s11, %hoist_16391, %ws_prnn8196_h0_s8196, %ws_prnn8196_c0u_s8196, %s6172, %ws_prnn8196_cnu_s8196, %s6171) {kcert.stage = "s8196_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s6172, %s12, %hoist_24585, %s14, %c5120, %c768, %c256) {kcert.stage = "s12294_persistent_gru_0"} : (memref<1310720xf32>, memref<196608xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_7680, %ws_prnn12294_h0_s12294, %c2560) {kcert.stage = "s12294_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s13, %s15, %hoist_24585, %ws_prnn12294_h0_s12294, %ws_prnn12294_c0u_s12294, %s8221, %ws_prnn12294_cnu_s12294, %s8220) {kcert.stage = "s12294_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s8221, %s16, %hoist_32779, %s18, %c5120, %c768, %c256) {kcert.stage = "s16392_persistent_gru_0"} : (memref<1310720xf32>, memref<196608xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_10240, %ws_prnn16392_h0_s16392, %c2560) {kcert.stage = "s16392_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s17, %s19, %hoist_32779, %ws_prnn16392_h0_s16392, %ws_prnn16392_c0u_s16392, %s10270, %ws_prnn16392_cnu_s16392, %s10269) {kcert.stage = "s16392_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s10270, %s20, %hoist_40973, %s22, %c5120, %c768, %c256) {kcert.stage = "s20490_persistent_gru_0"} : (memref<1310720xf32>, memref<196608xf32>, memref<3932160xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s25_12800, %ws_prnn20490_h0_s20490, %c2560) {kcert.stage = "s20490_persistent_gru_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s21, %s23, %hoist_40973, %ws_prnn20490_h0_s20490, %ws_prnn20490_c0u_s20490, %s12319, %ws_prnn20490_cnu_s20490, %s12318) {kcert.stage = "s20490_persistent_gru_2"} : (memref<196608xf32>, memref<768xf32>, memref<3932160xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @cat(%s2073, %s4122, %s6171, %s8220, %s10269, %s12318, %s12320, %c15360) {kcert.stage = "s24588_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<15360xf32>, index) -> ()
    return
  }

  func.func @l3_addmm(%a: memref<655360xf32>, %b: memref<98304xf32>, %c: memref<3932160xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 128 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<655360xf32>
          %bv = memref.load %b[%b_index] : memref<98304xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<3932160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @rnn(%w: memref<196608xf32>, %bias: memref<768xf32>, %gx: memref<3932160xf32>, %h0: memref<2560xf32>, %c0: memref<2560xf32>, %out: memref<1310720xf32>, %cn: memref<2560xf32>, %hn: memref<2560xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %ks = arith.constant 64 : index
    %slices = arith.constant 4 : index
    %batch = arith.constant 10 : index
    %hidden = arith.constant 256 : index
    %rows = arith.constant 768 : index
    %dirs = arith.constant 1 : index
    %last = arith.constant 511 : index
    %steps = arith.constant 512 : index
    %cells = arith.constant 2560 : index
    %off0 = arith.constant 0 : index
    %off1 = arith.constant 256 : index
    %off2 = arith.constant 512 : index
    %fzero = arith.constant 0.0 : f32
    scf.for %g = %zero to %steps step %one {
      scf.for %e = %zero to %cells step %one {
        %cj = arith.remui %e, %hidden : index
        %cr = arith.divui %e, %hidden : index
        %cb = arith.remui %cr, %batch : index
        %cd = arith.divui %cr, %batch : index
        %crv = arith.subi %last, %g : index
        %cz = arith.cmpi eq, %cd, %zero : index
        %ct = arith.select %cz, %g, %crv : index
        %gl = arith.addi %g, %last : index
        %gm = arith.remui %gl, %steps : index
        %pv = arith.subi %last, %gm : index
        %tp = arith.select %cz, %gm, %pv : index
        %first = arith.cmpi eq, %g, %zero : index
        %co1 = arith.muli %ct, %batch : index
        %co2 = arith.addi %co1, %cb : index
        %co3 = arith.muli %co2, %dirs : index
        %co4 = arith.addi %co3, %cd : index
        %co5 = arith.muli %co4, %hidden : index
        %coi = arith.addi %co5, %cj : index
        %cgxb = arith.muli %co4, %rows : index
        %cdn = arith.muli %cd, %rows : index
        %sb1 = arith.muli %cd, %batch : index
        %sb2 = arith.addi %sb1, %cb : index
        %sbase = arith.muli %sb2, %hidden : index
        %p1 = arith.muli %tp, %batch : index
        %p2 = arith.addi %p1, %cb : index
        %p3 = arith.muli %p2, %dirs : index
        %p4 = arith.addi %p3, %cd : index
        %pbase = arith.muli %p4, %hidden : index
        %gate0_hj = arith.addi %off0, %cj : index
        %gate0_m = arith.addi %cdn, %gate0_hj : index
        %gate0_wrow = arith.muli %gate0_m, %hidden : index
        %gate0_total = scf.for %gate0_q = %zero to %slices step %one iter_args(%gate0_acc = %fzero) -> (f32) {
          %gate0_qk = arith.muli %gate0_q, %ks : index
          %gate0_wb = arith.addi %gate0_wrow, %gate0_qk : index
          %gate0_s0 = arith.addi %sbase, %gate0_qk : index
          %gate0_s1 = arith.addi %pbase, %gate0_qk : index
          %gate0_dot = scf.for %gate0_k = %zero to %ks step %one iter_args(%gate0_a = %fzero) -> (f32) {
            %gate0_wi = arith.addi %gate0_wb, %gate0_k : index
            %gate0_i0 = arith.addi %gate0_s0, %gate0_k : index
            %gate0_i1 = arith.addi %gate0_s1, %gate0_k : index
            %gate0_wv = memref.load %w[%gate0_wi] : memref<196608xf32>
            %gate0_hv = scf.if %first -> (f32) {
              %gate0_hva = memref.load %h0[%gate0_i0] : memref<2560xf32>
              scf.yield %gate0_hva : f32
            } else {
              %gate0_hvb = memref.load %out[%gate0_i1] : memref<1310720xf32>
              scf.yield %gate0_hvb : f32
            }
            %gate0_next = math.fma %gate0_wv, %gate0_hv, %gate0_a : f32
            scf.yield %gate0_next : f32
          } {kcert.id = "loop0.0.0.0"}
          %gate0_nacc = arith.addf %gate0_acc, %gate0_dot : f32
          scf.yield %gate0_nacc : f32
        } {kcert.id = "loop0.0.0"}
        %gate0_bv = memref.load %bias[%gate0_m] : memref<768xf32>
        %gate0_gh = arith.addf %gate0_total, %gate0_bv : f32
        %gate0_gxi = arith.addi %cgxb, %gate0_hj : index
        %gate0_gx = memref.load %gx[%gate0_gxi] : memref<3932160xf32>
        %gate1_hj = arith.addi %off1, %cj : index
        %gate1_m = arith.addi %cdn, %gate1_hj : index
        %gate1_wrow = arith.muli %gate1_m, %hidden : index
        %gate1_total = scf.for %gate1_q = %zero to %slices step %one iter_args(%gate1_acc = %fzero) -> (f32) {
          %gate1_qk = arith.muli %gate1_q, %ks : index
          %gate1_wb = arith.addi %gate1_wrow, %gate1_qk : index
          %gate1_s0 = arith.addi %sbase, %gate1_qk : index
          %gate1_s1 = arith.addi %pbase, %gate1_qk : index
          %gate1_dot = scf.for %gate1_k = %zero to %ks step %one iter_args(%gate1_a = %fzero) -> (f32) {
            %gate1_wi = arith.addi %gate1_wb, %gate1_k : index
            %gate1_i0 = arith.addi %gate1_s0, %gate1_k : index
            %gate1_i1 = arith.addi %gate1_s1, %gate1_k : index
            %gate1_wv = memref.load %w[%gate1_wi] : memref<196608xf32>
            %gate1_hv = scf.if %first -> (f32) {
              %gate1_hva = memref.load %h0[%gate1_i0] : memref<2560xf32>
              scf.yield %gate1_hva : f32
            } else {
              %gate1_hvb = memref.load %out[%gate1_i1] : memref<1310720xf32>
              scf.yield %gate1_hvb : f32
            }
            %gate1_next = math.fma %gate1_wv, %gate1_hv, %gate1_a : f32
            scf.yield %gate1_next : f32
          } {kcert.id = "loop0.0.1.0"}
          %gate1_nacc = arith.addf %gate1_acc, %gate1_dot : f32
          scf.yield %gate1_nacc : f32
        } {kcert.id = "loop0.0.1"}
        %gate1_bv = memref.load %bias[%gate1_m] : memref<768xf32>
        %gate1_gh = arith.addf %gate1_total, %gate1_bv : f32
        %gate1_gxi = arith.addi %cgxb, %gate1_hj : index
        %gate1_gx = memref.load %gx[%gate1_gxi] : memref<3932160xf32>
        %gate2_hj = arith.addi %off2, %cj : index
        %gate2_m = arith.addi %cdn, %gate2_hj : index
        %gate2_wrow = arith.muli %gate2_m, %hidden : index
        %gate2_total = scf.for %gate2_q = %zero to %slices step %one iter_args(%gate2_acc = %fzero) -> (f32) {
          %gate2_qk = arith.muli %gate2_q, %ks : index
          %gate2_wb = arith.addi %gate2_wrow, %gate2_qk : index
          %gate2_s0 = arith.addi %sbase, %gate2_qk : index
          %gate2_s1 = arith.addi %pbase, %gate2_qk : index
          %gate2_dot = scf.for %gate2_k = %zero to %ks step %one iter_args(%gate2_a = %fzero) -> (f32) {
            %gate2_wi = arith.addi %gate2_wb, %gate2_k : index
            %gate2_i0 = arith.addi %gate2_s0, %gate2_k : index
            %gate2_i1 = arith.addi %gate2_s1, %gate2_k : index
            %gate2_wv = memref.load %w[%gate2_wi] : memref<196608xf32>
            %gate2_hv = scf.if %first -> (f32) {
              %gate2_hva = memref.load %h0[%gate2_i0] : memref<2560xf32>
              scf.yield %gate2_hva : f32
            } else {
              %gate2_hvb = memref.load %out[%gate2_i1] : memref<1310720xf32>
              scf.yield %gate2_hvb : f32
            }
            %gate2_next = math.fma %gate2_wv, %gate2_hv, %gate2_a : f32
            scf.yield %gate2_next : f32
          } {kcert.id = "loop0.0.2.0"}
          %gate2_nacc = arith.addf %gate2_acc, %gate2_dot : f32
          scf.yield %gate2_nacc : f32
        } {kcert.id = "loop0.0.2"}
        %gate2_bv = memref.load %bias[%gate2_m] : memref<768xf32>
        %gate2_gh = arith.addf %gate2_total, %gate2_bv : f32
        %gate2_gxi = arith.addi %cgxb, %gate2_hj : index
        %gate2_gx = memref.load %gx[%gate2_gxi] : memref<3932160xf32>
        %h0j = arith.addi %sbase, %cj : index
        %prevj = arith.addi %pbase, %cj : index
        %hprev = scf.if %first -> (f32) {
          %hpreva = memref.load %h0[%h0j] : memref<2560xf32>
          scf.yield %hpreva : f32
        } else {
          %hprevb = memref.load %out[%prevj] : memref<1310720xf32>
          scf.yield %hprevb : f32
        }
        %gate0_pre = arith.addf %gate0_gh, %gate0_gx : f32
        %gate0_f0 = arith.constant 0x00000000 : f32
        %gate0_f1 = arith.constant 0x3F800000 : f32
        %gate0_fm1 = arith.constant 0xBF800000 : f32
        %gate0_s_n = arith.cmpf ogt, %gate0_f0, %gate0_pre : f32
        %gate0_s_m = arith.mulf %gate0_pre, %gate0_fm1 : f32
        %gate0_s_t = arith.select %gate0_s_n, %gate0_pre, %gate0_s_m : f32
        %gate0_s_e = math.exp %gate0_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate0_s_d = arith.addf %gate0_f1, %gate0_s_e : f32
        %gate0_s_u = arith.select %gate0_s_n, %gate0_s_e, %gate0_f1 : f32
        %gate0_r = arith.divf %gate0_s_u, %gate0_s_d : f32
        memref.store %gate0_r, %out[%coi] : memref<1310720xf32>
        %gate1_pre = arith.addf %gate1_gh, %gate1_gx : f32
        %gate1_f0 = arith.constant 0x00000000 : f32
        %gate1_f1 = arith.constant 0x3F800000 : f32
        %gate1_fm1 = arith.constant 0xBF800000 : f32
        %gate1_s_n = arith.cmpf ogt, %gate1_f0, %gate1_pre : f32
        %gate1_s_m = arith.mulf %gate1_pre, %gate1_fm1 : f32
        %gate1_s_t = arith.select %gate1_s_n, %gate1_pre, %gate1_s_m : f32
        %gate1_s_e = math.exp %gate1_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate1_s_d = arith.addf %gate1_f1, %gate1_s_e : f32
        %gate1_s_u = arith.select %gate1_s_n, %gate1_s_e, %gate1_f1 : f32
        %gate1_r = arith.divf %gate1_s_u, %gate1_s_d : f32
        memref.store %gate1_r, %out[%coi] : memref<1310720xf32>
        memref.store %gate2_gh, %out[%coi] : memref<1310720xf32>
        %reset_gh = arith.mulf %gate2_gh, %gate0_r : f32
        %candidate_pre = arith.addf %gate2_gx, %reset_gh : f32
        %cell_f0 = arith.constant 0x00000000 : f32
        %cell_f1 = arith.constant 0x3F800000 : f32
        %cell_f2 = arith.constant 0x40000000 : f32
        %cell_fm2 = arith.constant 0xC0000000 : f32
        %cell_fm1 = arith.constant 0xBF800000 : f32
        %cell_t_n = arith.cmpf ogt, %cell_f0, %candidate_pre : f32
        %cell_t_d = arith.mulf %candidate_pre, %cell_f2 : f32
        %cell_t_m = arith.mulf %candidate_pre, %cell_fm2 : f32
        %cell_t_t = arith.select %cell_t_n, %cell_t_d, %cell_t_m : f32
        %cell_t_e = math.exp %cell_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %cell_t_a = arith.subf %cell_f1, %cell_t_e : f32
        %cell_t_b = arith.addf %cell_f1, %cell_t_e : f32
        %cell_t_q = arith.divf %cell_t_a, %cell_t_b : f32
        %cell_t_f = arith.mulf %cell_t_q, %cell_fm1 : f32
        %cell_r = arith.select %cell_t_n, %cell_t_f, %cell_t_q : f32
        %hidden_difference = arith.subf %hprev, %cell_r : f32
        %updated_difference = arith.mulf %hidden_difference, %gate1_r : f32
        %hnew = arith.addf %updated_difference, %cell_r : f32
        memref.store %hnew, %out[%coi] : memref<1310720xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    scf.for %he = %zero to %cells step %one {
      %hj = arith.remui %he, %hidden : index
      %hr = arith.divui %he, %hidden : index
      %hb = arith.remui %hr, %batch : index
      %hd = arith.divui %hr, %batch : index
      %hz = arith.cmpi eq, %hd, %zero : index
      %ht = arith.select %hz, %last, %zero : index
      %h1 = arith.muli %ht, %batch : index
      %h2 = arith.addi %h1, %hb : index
      %h3 = arith.muli %h2, %dirs : index
      %h4 = arith.addi %h3, %hd : index
      %h5 = arith.muli %h4, %hidden : index
      %hi = arith.addi %h5, %hj : index
      %hv = memref.load %out[%hi] : memref<1310720xf32>
      memref.store %hv, %hn[%he] : memref<2560xf32>
    } {kcert.id = "loop1"}
    return
  }

  func.func @l3_addmm_0(%a: memref<1310720xf32>, %b: memref<196608xf32>, %c: memref<3932160xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 256 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<1310720xf32>
          %bv = memref.load %b[%b_index] : memref<196608xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<3932160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<2560xf32>, %in_1: memref<2560xf32>, %in_2: memref<2560xf32>, %in_3: memref<2560xf32>, %in_4: memref<2560xf32>, %in_5: memref<2560xf32>, %output: memref<15360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15360 = arith.constant 15360 : index
    %c2560 = arith.constant 2560 : index
    %c6 = arith.constant 6 : index
    %c1 = arith.constant 1 : index
    %c5 = arith.constant 5 : index
    %c4 = arith.constant 4 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c15360 : index
      %cr = arith.divui %i, %c2560 : index
      %c = arith.remui %cr, %c6 : index
      %r = arith.remui %i, %c2560 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c1 : index
      %cb0 = arith.muli %lc0, %c2560 : index
      %qb0 = arith.muli %q, %c2560 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<2560xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c1 : index
      %cb1 = arith.muli %lc1, %c2560 : index
      %qb1 = arith.muli %q, %c2560 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<2560xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c1 : index
      %cb2 = arith.muli %lc2, %c2560 : index
      %qb2 = arith.muli %q, %c2560 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<2560xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c1 : index
      %cb3 = arith.muli %lc3, %c2560 : index
      %qb3 = arith.muli %q, %c2560 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<2560xf32>
      %sh4 = arith.addi %c, %zero : index
      %lc4 = arith.remui %sh4, %c1 : index
      %cb4 = arith.muli %lc4, %c2560 : index
      %qb4 = arith.muli %q, %c2560 : index
      %ab4 = arith.addi %qb4, %cb4 : index
      %ad4 = arith.addi %ab4, %r : index
      %x4 = memref.load %in_4[%ad4] : memref<2560xf32>
      %sh5 = arith.addi %c, %zero : index
      %lc5 = arith.remui %sh5, %c1 : index
      %cb5 = arith.muli %lc5, %c2560 : index
      %qb5 = arith.muli %q, %c2560 : index
      %ab5 = arith.addi %qb5, %cb5 : index
      %ad5 = arith.addi %ab5, %r : index
      %x5 = memref.load %in_5[%ad5] : memref<2560xf32>
      %lt4 = arith.cmpi ult, %c, %c5 : index
      %v4 = arith.select %lt4, %x4, %x5 : f32
      %lt3 = arith.cmpi ult, %c, %c4 : index
      %v3 = arith.select %lt3, %x3, %v4 : f32
      %lt2 = arith.cmpi ult, %c, %c3 : index
      %v2 = arith.select %lt2, %x2, %v3 : f32
      %lt1 = arith.cmpi ult, %c, %c2 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c1 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<15360xf32>
    } {kcert.id = "elem"}
    return
  }
}
