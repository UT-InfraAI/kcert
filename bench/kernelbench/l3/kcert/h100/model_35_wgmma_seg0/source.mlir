module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%external_random_samples_0: memref<15360xf32>, %external_random_samples_2: memref<15360xf32>, %s26: memref<655360xf32>, %s0: memref<131072xf32>, %s2: memref<1024xf32>, %s1: memref<262144xf32>, %s3: memref<1024xf32>, %s3101: memref<1310720xf32>, %s3097: memref<2560xf32>, %s3100: memref<2560xf32>, %s4: memref<262144xf32>, %s6: memref<1024xf32>, %s5: memref<262144xf32>, %s7: memref<1024xf32>, %s6174: memref<1310720xf32>, %s6170: memref<2560xf32>, %s6173: memref<2560xf32>, %s8: memref<262144xf32>, %s10: memref<1024xf32>, %s9: memref<262144xf32>, %s11: memref<1024xf32>, %s9247: memref<1310720xf32>, %s9243: memref<2560xf32>, %s9246: memref<2560xf32>, %s12: memref<262144xf32>, %s14: memref<1024xf32>, %s13: memref<262144xf32>, %s15: memref<1024xf32>, %s12320: memref<1310720xf32>, %s12316: memref<2560xf32>, %s12319: memref<2560xf32>, %s16: memref<262144xf32>, %s18: memref<1024xf32>, %s17: memref<262144xf32>, %s19: memref<1024xf32>, %s15393: memref<1310720xf32>, %s15389: memref<2560xf32>, %s15392: memref<2560xf32>, %s20: memref<262144xf32>, %s22: memref<1024xf32>, %s21: memref<262144xf32>, %s23: memref<1024xf32>, %s18466: memref<1310720xf32>, %s18462: memref<2560xf32>, %s18465: memref<2560xf32>, %s24: memref<2560xf32>, %s18469: memref<100xf32>, %s25: memref<10xf32>) {
    %c15360 = arith.constant 15360 : index
    %c655360 = arith.constant 655360 : index
    %c5120 = arith.constant 5120 : index
    %c1024 = arith.constant 1024 : index
    %c128 = arith.constant 128 : index
    %c0 = arith.constant 0 : index
    %c2560 = arith.constant 2560 : index
    %c256 = arith.constant 256 : index
    %c7680 = arith.constant 7680 : index
    %c10240 = arith.constant 10240 : index
    %c12800 = arith.constant 12800 : index
    %c1308160 = arith.constant 1308160 : index
    %c20 = arith.constant 20 : index
    %c10 = arith.constant 10 : index
    %s27 = memref.alloc() : memref<15360xf32>
    %s28 = memref.alloc() : memref<15360xf32>
    %ws_prnn2_xa_s2 = memref.alloc() : memref<655360xf32>
    %hoist_11 = memref.alloc() : memref<5242880xf32>
    %ws_prnn2_h0_s2 = memref.alloc() : memref<2560xf32>
    %ws_prnn2_c0_s2 = memref.alloc() : memref<2560xf32>
    %hoist_7693 = memref.alloc() : memref<5242880xf32>
    %ws_prnn3588_h0_s3588 = memref.alloc() : memref<2560xf32>
    %ws_prnn3588_c0_s3588 = memref.alloc() : memref<2560xf32>
    %hoist_15375 = memref.alloc() : memref<5242880xf32>
    %ws_prnn7174_h0_s7174 = memref.alloc() : memref<2560xf32>
    %ws_prnn7174_c0_s7174 = memref.alloc() : memref<2560xf32>
    %hoist_23057 = memref.alloc() : memref<5242880xf32>
    %ws_prnn10760_h0_s10760 = memref.alloc() : memref<2560xf32>
    %ws_prnn10760_c0_s10760 = memref.alloc() : memref<2560xf32>
    %hoist_30739 = memref.alloc() : memref<5242880xf32>
    %ws_prnn14346_h0_s14346 = memref.alloc() : memref<2560xf32>
    %ws_prnn14346_c0_s14346 = memref.alloc() : memref<2560xf32>
    %hoist_38421 = memref.alloc() : memref<5242880xf32>
    %ws_prnn17932_h0_s17932 = memref.alloc() : memref<2560xf32>
    %ws_prnn17932_c0_s17932 = memref.alloc() : memref<2560xf32>
    %s18467 = memref.alloc() : memref<15360xf32>
    %s18468 = memref.alloc() : memref<15360xf32>
    %ws_s18469_200_s21520 = memref.alloc() : memref<200xf32>
    %sv_s27_0 = memref.subview %s27[%c0][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_0 = memref.subview %s28[%c0][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s27_2560 = memref.subview %s27[%c2560][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_2560 = memref.subview %s28[%c2560][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s27_5120 = memref.subview %s27[%c5120][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_5120 = memref.subview %s28[%c5120][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s27_7680 = memref.subview %s27[%c7680][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_7680 = memref.subview %s28[%c7680][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s27_10240 = memref.subview %s27[%c10240][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_10240 = memref.subview %s28[%c10240][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s27_12800 = memref.subview %s27[%c12800][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s28_12800 = memref.subview %s28[%c12800][2560][1] : memref<15360xf32> to memref<2560xf32, strided<[1], offset: ?>>
    %sv_s18466_1308160 = memref.subview %s18466[%c1308160][2560][1] : memref<1310720xf32> to memref<2560xf32, strided<[1], offset: ?>>
    func.call @tensor_op(%external_random_samples_0, %s27, %c15360) {kcert.stage = "s0_randn"} : (memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @tensor_op(%external_random_samples_2, %s28, %c15360) {kcert.stage = "s1_randn"} : (memref<15360xf32>, memref<15360xf32>, index) -> ()
    func.call @tensor_op_0(%s26, %ws_prnn2_xa_s2, %c655360) {kcert.stage = "s2_persistent_lstm_0"} : (memref<655360xf32>, memref<655360xf32>, index) -> ()
    func.call @l3_addmm(%ws_prnn2_xa_s2, %s0, %hoist_11, %s2, %c5120, %c1024, %c128) {kcert.stage = "s2_persistent_lstm_1"} : (memref<655360xf32>, memref<131072xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_0, %ws_prnn2_h0_s2, %c2560) {kcert.stage = "s2_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_0, %ws_prnn2_c0_s2, %c2560) {kcert.stage = "s2_persistent_lstm_3"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s1, %s3, %hoist_11, %ws_prnn2_h0_s2, %ws_prnn2_c0_s2, %s3101, %s3097, %s3100) {kcert.stage = "s2_persistent_lstm_4"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s3101, %s4, %hoist_7693, %s6, %c5120, %c1024, %c256) {kcert.stage = "s3588_persistent_lstm_0"} : (memref<1310720xf32>, memref<262144xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_2560, %ws_prnn3588_h0_s3588, %c2560) {kcert.stage = "s3588_persistent_lstm_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_2560, %ws_prnn3588_c0_s3588, %c2560) {kcert.stage = "s3588_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s5, %s7, %hoist_7693, %ws_prnn3588_h0_s3588, %ws_prnn3588_c0_s3588, %s6174, %s6170, %s6173) {kcert.stage = "s3588_persistent_lstm_3"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s6174, %s8, %hoist_15375, %s10, %c5120, %c1024, %c256) {kcert.stage = "s7174_persistent_lstm_0"} : (memref<1310720xf32>, memref<262144xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_5120, %ws_prnn7174_h0_s7174, %c2560) {kcert.stage = "s7174_persistent_lstm_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_5120, %ws_prnn7174_c0_s7174, %c2560) {kcert.stage = "s7174_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s9, %s11, %hoist_15375, %ws_prnn7174_h0_s7174, %ws_prnn7174_c0_s7174, %s9247, %s9243, %s9246) {kcert.stage = "s7174_persistent_lstm_3"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s9247, %s12, %hoist_23057, %s14, %c5120, %c1024, %c256) {kcert.stage = "s10760_persistent_lstm_0"} : (memref<1310720xf32>, memref<262144xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_7680, %ws_prnn10760_h0_s10760, %c2560) {kcert.stage = "s10760_persistent_lstm_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_7680, %ws_prnn10760_c0_s10760, %c2560) {kcert.stage = "s10760_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s13, %s15, %hoist_23057, %ws_prnn10760_h0_s10760, %ws_prnn10760_c0_s10760, %s12320, %s12316, %s12319) {kcert.stage = "s10760_persistent_lstm_3"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s12320, %s16, %hoist_30739, %s18, %c5120, %c1024, %c256) {kcert.stage = "s14346_persistent_lstm_0"} : (memref<1310720xf32>, memref<262144xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_10240, %ws_prnn14346_h0_s14346, %c2560) {kcert.stage = "s14346_persistent_lstm_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_10240, %ws_prnn14346_c0_s14346, %c2560) {kcert.stage = "s14346_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s17, %s19, %hoist_30739, %ws_prnn14346_h0_s14346, %ws_prnn14346_c0_s14346, %s15393, %s15389, %s15392) {kcert.stage = "s14346_persistent_lstm_3"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @l3_addmm_0(%s15393, %s20, %hoist_38421, %s22, %c5120, %c1024, %c256) {kcert.stage = "s17932_persistent_lstm_0"} : (memref<1310720xf32>, memref<262144xf32>, memref<5242880xf32>, memref<1024xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s27_12800, %ws_prnn17932_h0_s17932, %c2560) {kcert.stage = "s17932_persistent_lstm_1"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @tensor_op_1(%sv_s28_12800, %ws_prnn17932_c0_s17932, %c2560) {kcert.stage = "s17932_persistent_lstm_2"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, index) -> ()
    func.call @rnn(%s21, %s23, %hoist_38421, %ws_prnn17932_h0_s17932, %ws_prnn17932_c0_s17932, %s18466, %s18462, %s18465) {kcert.stage = "s17932_persistent_lstm_3"} : (memref<262144xf32>, memref<1024xf32>, memref<5242880xf32>, memref<2560xf32>, memref<2560xf32>, memref<1310720xf32>, memref<2560xf32>, memref<2560xf32>) -> ()
    func.call @cat(%s3097, %s6170, %s9243, %s12316, %s15389, %s18462, %s18467, %c15360) {kcert.stage = "s21518_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<15360xf32>, index) -> ()
    func.call @cat(%s3100, %s6173, %s9246, %s12319, %s15392, %s18465, %s18468, %c15360) {kcert.stage = "s21519_stack"} : (memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<2560xf32>, memref<15360xf32>, index) -> ()
    func.call @split_partials(%sv_s18466_1308160, %s24, %ws_s18469_200_s21520, %c20, %c10, %c128) {kcert.stage = "s21520_addmm_0"} : (memref<2560xf32, strided<[1], offset: ?>>, memref<2560xf32>, memref<200xf32>, index, index, index) -> ()
    func.call @split_reduce(%ws_s18469_200_s21520, %s18469, %s25, %c10) {kcert.stage = "s21520_addmm_1"} : (memref<200xf32>, memref<100xf32>, memref<10xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<15360xf32>, %buf1: memref<15360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<15360xf32>
      memref.store %x0, %buf1[%i] : memref<15360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<655360xf32>, %buf1: memref<655360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c10 = arith.constant 10 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c1280 = arith.constant 1280 : index
    %c65536 = arith.constant 65536 : index
    scf.for %i = %zero to %count step %one {
      %a0_q2 = arith.addi %i, %zero : index
      %a0_c2 = arith.remui %a0_q2, %c128 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c128 : index
      %a0_c1 = arith.remui %a0_q1, %c10 : index
      %a0_t1 = arith.muli %a0_c1, %c65536 : index
      %a0_q0 = arith.divui %i, %c1280 : index
      %a0_c0 = arith.remui %a0_q0, %c512 : index
      %a0_t0 = arith.muli %a0_c0, %c128 : index
      %a0_s0 = arith.addi %a0_t2, %a0_t1 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s1] : memref<655360xf32>
      memref.store %x0, %buf1[%i] : memref<655360xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<655360xf32>, %b: memref<131072xf32>, %c: memref<5242880xf32>, %bias: memref<1024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 1024 : index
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
          %bv = memref.load %b[%b_index] : memref<131072xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1024xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<5242880xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<2560xf32, strided<[1], offset: ?>>, %buf1: memref<2560xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<2560xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<2560xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @rnn(%w: memref<262144xf32>, %bias: memref<1024xf32>, %gx: memref<5242880xf32>, %h0: memref<2560xf32>, %c0: memref<2560xf32>, %out: memref<1310720xf32>, %cn: memref<2560xf32>, %hn: memref<2560xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %ks = arith.constant 128 : index
    %slices = arith.constant 2 : index
    %batch = arith.constant 10 : index
    %hidden = arith.constant 256 : index
    %rows = arith.constant 1024 : index
    %dirs = arith.constant 1 : index
    %last = arith.constant 511 : index
    %steps = arith.constant 512 : index
    %cells = arith.constant 2560 : index
    %off0 = arith.constant 0 : index
    %off1 = arith.constant 256 : index
    %off2 = arith.constant 512 : index
    %off3 = arith.constant 768 : index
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
            %gate0_wv = memref.load %w[%gate0_wi] : memref<262144xf32>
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
        %gate0_bv = memref.load %bias[%gate0_m] : memref<1024xf32>
        %gate0_gh = arith.addf %gate0_total, %gate0_bv : f32
        %gate0_gxi = arith.addi %cgxb, %gate0_hj : index
        %gate0_gx = memref.load %gx[%gate0_gxi] : memref<5242880xf32>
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
            %gate1_wv = memref.load %w[%gate1_wi] : memref<262144xf32>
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
        %gate1_bv = memref.load %bias[%gate1_m] : memref<1024xf32>
        %gate1_gh = arith.addf %gate1_total, %gate1_bv : f32
        %gate1_gxi = arith.addi %cgxb, %gate1_hj : index
        %gate1_gx = memref.load %gx[%gate1_gxi] : memref<5242880xf32>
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
            %gate2_wv = memref.load %w[%gate2_wi] : memref<262144xf32>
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
        %gate2_bv = memref.load %bias[%gate2_m] : memref<1024xf32>
        %gate2_gh = arith.addf %gate2_total, %gate2_bv : f32
        %gate2_gxi = arith.addi %cgxb, %gate2_hj : index
        %gate2_gx = memref.load %gx[%gate2_gxi] : memref<5242880xf32>
        %gate3_hj = arith.addi %off3, %cj : index
        %gate3_m = arith.addi %cdn, %gate3_hj : index
        %gate3_wrow = arith.muli %gate3_m, %hidden : index
        %gate3_total = scf.for %gate3_q = %zero to %slices step %one iter_args(%gate3_acc = %fzero) -> (f32) {
          %gate3_qk = arith.muli %gate3_q, %ks : index
          %gate3_wb = arith.addi %gate3_wrow, %gate3_qk : index
          %gate3_s0 = arith.addi %sbase, %gate3_qk : index
          %gate3_s1 = arith.addi %pbase, %gate3_qk : index
          %gate3_dot = scf.for %gate3_k = %zero to %ks step %one iter_args(%gate3_a = %fzero) -> (f32) {
            %gate3_wi = arith.addi %gate3_wb, %gate3_k : index
            %gate3_i0 = arith.addi %gate3_s0, %gate3_k : index
            %gate3_i1 = arith.addi %gate3_s1, %gate3_k : index
            %gate3_wv = memref.load %w[%gate3_wi] : memref<262144xf32>
            %gate3_hv = scf.if %first -> (f32) {
              %gate3_hva = memref.load %h0[%gate3_i0] : memref<2560xf32>
              scf.yield %gate3_hva : f32
            } else {
              %gate3_hvb = memref.load %out[%gate3_i1] : memref<1310720xf32>
              scf.yield %gate3_hvb : f32
            }
            %gate3_next = math.fma %gate3_wv, %gate3_hv, %gate3_a : f32
            scf.yield %gate3_next : f32
          } {kcert.id = "loop0.0.3.0"}
          %gate3_nacc = arith.addf %gate3_acc, %gate3_dot : f32
          scf.yield %gate3_nacc : f32
        } {kcert.id = "loop0.0.3"}
        %gate3_bv = memref.load %bias[%gate3_m] : memref<1024xf32>
        %gate3_gh = arith.addf %gate3_total, %gate3_bv : f32
        %gate3_gxi = arith.addi %cgxb, %gate3_hj : index
        %gate3_gx = memref.load %gx[%gate3_gxi] : memref<5242880xf32>
        %cold = scf.if %first -> (f32) {
          %colda = memref.load %c0[%e] : memref<2560xf32>
          scf.yield %colda : f32
        } else {
          %coldb = memref.load %cn[%e] : memref<2560xf32>
          scf.yield %coldb : f32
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
        %gate2_pre = arith.addf %gate2_gh, %gate2_gx : f32
        %gate2_f0 = arith.constant 0x00000000 : f32
        %gate2_f1 = arith.constant 0x3F800000 : f32
        %gate2_f2 = arith.constant 0x40000000 : f32
        %gate2_fm2 = arith.constant 0xC0000000 : f32
        %gate2_fm1 = arith.constant 0xBF800000 : f32
        %gate2_t_n = arith.cmpf ogt, %gate2_f0, %gate2_pre : f32
        %gate2_t_d = arith.mulf %gate2_pre, %gate2_f2 : f32
        %gate2_t_m = arith.mulf %gate2_pre, %gate2_fm2 : f32
        %gate2_t_t = arith.select %gate2_t_n, %gate2_t_d, %gate2_t_m : f32
        %gate2_t_e = math.exp %gate2_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate2_t_a = arith.subf %gate2_f1, %gate2_t_e : f32
        %gate2_t_b = arith.addf %gate2_f1, %gate2_t_e : f32
        %gate2_t_q = arith.divf %gate2_t_a, %gate2_t_b : f32
        %gate2_t_f = arith.mulf %gate2_t_q, %gate2_fm1 : f32
        %gate2_r = arith.select %gate2_t_n, %gate2_t_f, %gate2_t_q : f32
        memref.store %gate2_r, %out[%coi] : memref<1310720xf32>
        %gate3_pre = arith.addf %gate3_gh, %gate3_gx : f32
        %gate3_f0 = arith.constant 0x00000000 : f32
        %gate3_f1 = arith.constant 0x3F800000 : f32
        %gate3_fm1 = arith.constant 0xBF800000 : f32
        %gate3_s_n = arith.cmpf ogt, %gate3_f0, %gate3_pre : f32
        %gate3_s_m = arith.mulf %gate3_pre, %gate3_fm1 : f32
        %gate3_s_t = arith.select %gate3_s_n, %gate3_pre, %gate3_s_m : f32
        %gate3_s_e = math.exp %gate3_s_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %gate3_s_d = arith.addf %gate3_f1, %gate3_s_e : f32
        %gate3_s_u = arith.select %gate3_s_n, %gate3_s_e, %gate3_f1 : f32
        %gate3_r = arith.divf %gate3_s_u, %gate3_s_d : f32
        memref.store %gate3_r, %out[%coi] : memref<1310720xf32>
        %fc = arith.mulf %gate1_r, %cold : f32
        %iu = arith.mulf %gate0_r, %gate2_r : f32
        %cnew = arith.addf %fc, %iu : f32
        %cell_f0 = arith.constant 0x00000000 : f32
        %cell_f1 = arith.constant 0x3F800000 : f32
        %cell_f2 = arith.constant 0x40000000 : f32
        %cell_fm2 = arith.constant 0xC0000000 : f32
        %cell_fm1 = arith.constant 0xBF800000 : f32
        %cell_t_n = arith.cmpf ogt, %cell_f0, %cnew : f32
        %cell_t_d = arith.mulf %cnew, %cell_f2 : f32
        %cell_t_m = arith.mulf %cnew, %cell_fm2 : f32
        %cell_t_t = arith.select %cell_t_n, %cell_t_d, %cell_t_m : f32
        %cell_t_e = math.exp %cell_t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %cell_t_a = arith.subf %cell_f1, %cell_t_e : f32
        %cell_t_b = arith.addf %cell_f1, %cell_t_e : f32
        %cell_t_q = arith.divf %cell_t_a, %cell_t_b : f32
        %cell_t_f = arith.mulf %cell_t_q, %cell_fm1 : f32
        %cell_r = arith.select %cell_t_n, %cell_t_f, %cell_t_q : f32
        %hnew = arith.mulf %gate3_r, %cell_r : f32
        memref.store %hnew, %out[%coi] : memref<1310720xf32>
        memref.store %cnew, %cn[%e] : memref<2560xf32>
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

  func.func @l3_addmm_0(%a: memref<1310720xf32>, %b: memref<262144xf32>, %c: memref<5242880xf32>, %bias: memref<1024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 1024 : index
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
          %bv = memref.load %b[%b_index] : memref<262144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1024xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<5242880xf32>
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

  func.func @split_partials(%a: memref<2560xf32, strided<[1], offset: ?>>, %b: memref<2560xf32>, %c: memref<200xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 10 : index
    %pb = arith.constant 256 : index
    %rb = arith.constant 10 : index
    %sb = arith.constant 128 : index
    %sa = arith.constant 128 : index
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
          %av = memref.load %a[%a_index] : memref<2560xf32, strided<[1], offset: ?>>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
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
        memref.store %dot, %c[%c_index] : memref<200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @split_reduce(%w: memref<200xf32>, %out: memref<100xf32>, %bias: memref<10xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %slices = arith.constant 2 : index
    %n = arith.constant 10 : index
    %slice_pitch = arith.constant 100 : index
    %initial = arith.constant 0.0 : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %total = scf.for %slice = %zero to %slices step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %slice, %slice_pitch : index
          %slice_base = arith.addi %base, %offset : index
          %index = arith.addi %slice_base, %column : index
          %x = memref.load %w[%index] : memref<200xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %bias_v = memref.load %bias[%column] : memref<10xf32>
        %t0 = arith.addf %total, %bias_v : f32
        %out_index = arith.addi %base, %column : index
        memref.store %t0, %out[%out_index] : memref<100xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
