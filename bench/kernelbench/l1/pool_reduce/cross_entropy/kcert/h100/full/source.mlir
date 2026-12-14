module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %target: memref<32768xi64>, %out: memref<1xf32>, %groups: index, %active: index) {
    %pm = memref.alloc() : memref<524288xf32>
    %ps = memref.alloc() : memref<524288xf32>
    %px = memref.alloc() : memref<524288xf32>
    %loss = memref.alloc() : memref<32768xf32>
    %weight = memref.alloc() : memref<32768xf32>
    %a1 = memref.alloc() : memref<1024xf32>
    %b1 = memref.alloc() : memref<1024xf32>
    %a2 = memref.alloc() : memref<32xf32>
    %b2 = memref.alloc() : memref<32xf32>
    func.call @cross_entropy_partial(%x, %target, %pm, %ps, %px, %groups) {kcert.stage = "partial"} : (memref<134217728xf32>, memref<32768xi64>, memref<524288xf32>, memref<524288xf32>, memref<524288xf32>, index) -> ()
    func.call @cross_entropy_loss(%target, %pm, %ps, %px, %loss, %weight, %groups) {kcert.stage = "loss"} : (memref<32768xi64>, memref<524288xf32>, memref<524288xf32>, memref<524288xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @cross_entropy_sum1(%loss, %weight, %a1, %b1, %active) {kcert.stage = "sum1"} : (memref<32768xf32>, memref<32768xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @cross_entropy_sum2(%a1, %b1, %a2, %b2, %active) {kcert.stage = "sum2"} : (memref<1024xf32>, memref<1024xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @cross_entropy_mean(%a2, %b2, %out, %active) {kcert.stage = "mean"} : (memref<32xf32>, memref<32xf32>, memref<1xf32>, index) -> ()
    return
  }

  func.func @cross_entropy_partial(%x: memref<134217728xf32>, %target: memref<32768xi64>, %pm: memref<524288xf32>, %ps: memref<524288xf32>, %px: memref<524288xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %steps = arith.constant 32 : index
    %columns = arith.constant 128 : index
    %packets = arith.constant 16 : index
    %lanes = arith.constant 8 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %lane7 = arith.constant 7 : index
    %row_pitch = arith.constant 4096 : index
    %group_rows = arith.constant 16 : index
    %group_pitch = arith.constant 65536 : index
    %group_packets = arith.constant 256 : index
    %row_skip = arith.constant 3968 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %negative_zero = arith.constant 0x80000000 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %group = %zero to %groups step %one {
      %group_base = arith.muli %group, %group_pitch : index
      %out_base = arith.muli %group, %group_packets : index
      %first_row = arith.muli %group, %group_rows : index
      scf.for %column = %zero to %group_packets step %one {
        %local = arith.divui %column, %packets : index
        %row = arith.addi %first_row, %local : index
        %label = memref.load %target[%row] : memref<32768xi64>
        %label_index = arith.index_castui %label : i64 to index
        %row_base = arith.muli %row, %row_pitch : index
        %label_flat = arith.addi %row_base, %label_index : index
        %lane_offset = arith.muli %column, %lanes : index
        %row_offset = arith.muli %local, %row_skip : index
        %first = arith.addi %lane_offset, %row_offset : index
        %packet_base = arith.addi %group_base, %first : index
        %m, %s, %g = scf.for %step = %zero to %steps step %one iter_args(%a = %negative_infinity, %b = %positive_zero, %c = %negative_zero) -> (f32, f32, f32) {
          %offset = arith.muli %step, %columns : index
          %index0 = arith.addi %packet_base, %offset : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %index4 = arith.addi %index0, %lane4 : index
          %index5 = arith.addi %index0, %lane5 : index
          %index6 = arith.addi %index0, %lane6 : index
          %index7 = arith.addi %index0, %lane7 : index
          %v0 = memref.load %x[%index0] : memref<134217728xf32>
          %v1 = memref.load %x[%index1] : memref<134217728xf32>
          %v2 = memref.load %x[%index2] : memref<134217728xf32>
          %v3 = memref.load %x[%index3] : memref<134217728xf32>
          %v4 = memref.load %x[%index4] : memref<134217728xf32>
          %v5 = memref.load %x[%index5] : memref<134217728xf32>
          %v6 = memref.load %x[%index6] : memref<134217728xf32>
          %v7 = memref.load %x[%index7] : memref<134217728xf32>
          %gt0 = arith.cmpf ogt, %v0, %a : f32
          %un0 = arith.cmpf uno, %v0, %v0 : f32
          %or0 = arith.select %gt0, %v0, %a : f32
          %mx0 = arith.select %un0, %v0, %or0 : f32
          %gt1 = arith.cmpf ogt, %v1, %mx0 : f32
          %un1 = arith.cmpf uno, %v1, %v1 : f32
          %or1 = arith.select %gt1, %v1, %mx0 : f32
          %mx1 = arith.select %un1, %v1, %or1 : f32
          %gt2 = arith.cmpf ogt, %v2, %mx1 : f32
          %un2 = arith.cmpf uno, %v2, %v2 : f32
          %or2 = arith.select %gt2, %v2, %mx1 : f32
          %mx2 = arith.select %un2, %v2, %or2 : f32
          %gt3 = arith.cmpf ogt, %v3, %mx2 : f32
          %un3 = arith.cmpf uno, %v3, %v3 : f32
          %or3 = arith.select %gt3, %v3, %mx2 : f32
          %mx3 = arith.select %un3, %v3, %or3 : f32
          %gt4 = arith.cmpf ogt, %v4, %mx3 : f32
          %un4 = arith.cmpf uno, %v4, %v4 : f32
          %or4 = arith.select %gt4, %v4, %mx3 : f32
          %mx4 = arith.select %un4, %v4, %or4 : f32
          %gt5 = arith.cmpf ogt, %v5, %mx4 : f32
          %un5 = arith.cmpf uno, %v5, %v5 : f32
          %or5 = arith.select %gt5, %v5, %mx4 : f32
          %mx5 = arith.select %un5, %v5, %or5 : f32
          %gt6 = arith.cmpf ogt, %v6, %mx5 : f32
          %un6 = arith.cmpf uno, %v6, %v6 : f32
          %or6 = arith.select %gt6, %v6, %mx5 : f32
          %mx6 = arith.select %un6, %v6, %or6 : f32
          %gt7 = arith.cmpf ogt, %v7, %mx6 : f32
          %un7 = arith.cmpf uno, %v7, %v7 : f32
          %or7 = arith.select %gt7, %v7, %mx6 : f32
          %a_next = arith.select %un7, %v7, %or7 : f32
          %same = arith.cmpf ole, %a_next, %a : f32
          %rescale_argument = arith.subf %a, %a_next : f32
          %rescale_exp = math.exp %rescale_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %rescale = arith.select %same, %unit, %rescale_exp : f32
          %r = arith.mulf %b, %rescale : f32
          %lowest0 = arith.cmpf ole, %v0, %negative_infinity : f32
          %d0 = arith.subf %v0, %a_next : f32
          %e0 = math.exp %d0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t0 = arith.select %lowest0, %positive_zero, %e0 : f32
          %r0 = arith.addf %r, %t0 : f32
          %lowest1 = arith.cmpf ole, %v1, %negative_infinity : f32
          %d1 = arith.subf %v1, %a_next : f32
          %e1 = math.exp %d1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t1 = arith.select %lowest1, %positive_zero, %e1 : f32
          %r1 = arith.addf %r0, %t1 : f32
          %lowest2 = arith.cmpf ole, %v2, %negative_infinity : f32
          %d2 = arith.subf %v2, %a_next : f32
          %e2 = math.exp %d2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t2 = arith.select %lowest2, %positive_zero, %e2 : f32
          %r2 = arith.addf %r1, %t2 : f32
          %lowest3 = arith.cmpf ole, %v3, %negative_infinity : f32
          %d3 = arith.subf %v3, %a_next : f32
          %e3 = math.exp %d3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t3 = arith.select %lowest3, %positive_zero, %e3 : f32
          %r3 = arith.addf %r2, %t3 : f32
          %lowest4 = arith.cmpf ole, %v4, %negative_infinity : f32
          %d4 = arith.subf %v4, %a_next : f32
          %e4 = math.exp %d4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t4 = arith.select %lowest4, %positive_zero, %e4 : f32
          %r4 = arith.addf %r3, %t4 : f32
          %lowest5 = arith.cmpf ole, %v5, %negative_infinity : f32
          %d5 = arith.subf %v5, %a_next : f32
          %e5 = math.exp %d5 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t5 = arith.select %lowest5, %positive_zero, %e5 : f32
          %r5 = arith.addf %r4, %t5 : f32
          %lowest6 = arith.cmpf ole, %v6, %negative_infinity : f32
          %d6 = arith.subf %v6, %a_next : f32
          %e6 = math.exp %d6 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t6 = arith.select %lowest6, %positive_zero, %e6 : f32
          %r6 = arith.addf %r5, %t6 : f32
          %lowest7 = arith.cmpf ole, %v7, %negative_infinity : f32
          %d7 = arith.subf %v7, %a_next : f32
          %e7 = math.exp %d7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t7 = arith.select %lowest7, %positive_zero, %e7 : f32
          %b_next = arith.addf %r6, %t7 : f32
          %hit0 = arith.cmpi eq, %index0, %label_flat : index
          %g0 = arith.select %hit0, %v0, %c : f32
          %hit1 = arith.cmpi eq, %index1, %label_flat : index
          %g1 = arith.select %hit1, %v1, %g0 : f32
          %hit2 = arith.cmpi eq, %index2, %label_flat : index
          %g2 = arith.select %hit2, %v2, %g1 : f32
          %hit3 = arith.cmpi eq, %index3, %label_flat : index
          %g3 = arith.select %hit3, %v3, %g2 : f32
          %hit4 = arith.cmpi eq, %index4, %label_flat : index
          %g4 = arith.select %hit4, %v4, %g3 : f32
          %hit5 = arith.cmpi eq, %index5, %label_flat : index
          %g5 = arith.select %hit5, %v5, %g4 : f32
          %hit6 = arith.cmpi eq, %index6, %label_flat : index
          %g6 = arith.select %hit6, %v6, %g5 : f32
          %hit7 = arith.cmpi eq, %index7, %label_flat : index
          %c_next = arith.select %hit7, %v7, %g6 : f32
          scf.yield %a_next, %b_next, %c_next : f32, f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %m, %pm[%out_index] : memref<524288xf32>
        memref.store %s, %ps[%out_index] : memref<524288xf32>
        memref.store %g, %px[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cross_entropy_loss(%target: memref<32768xi64>, %pm: memref<524288xf32>, %ps: memref<524288xf32>, %px: memref<524288xf32>, %loss: memref<32768xf32>, %weight: memref<32768xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %packets = arith.constant 16 : index
    %group_rows = arith.constant 32 : index
    %classes = arith.constant 4096 : i64
    %ignore = arith.constant -100 : i64
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    %negative_zero = arith.constant 0x80000000 : f32
    %nan = arith.constant 0x7FC00000 : f32
    scf.for %group = %zero to %groups step %one {
      %first_row = arith.muli %group, %group_rows : index
      scf.for %column = %zero to %group_rows step %one {
        %row = arith.addi %first_row, %column : index
        %base = arith.muli %row, %packets : index
        %label = memref.load %target[%row] : memref<32768xi64>
        %maximum, %total, %selected = scf.for %packet = %zero to %packets step %one iter_args(%m = %negative_infinity, %s = %positive_zero, %g = %negative_zero) -> (f32, f32, f32) {
          %index = arith.addi %base, %packet : index
          %partial_max = memref.load %pm[%index] : memref<524288xf32>
          %partial_sum = memref.load %ps[%index] : memref<524288xf32>
          %partial_label = memref.load %px[%index] : memref<524288xf32>
            %gt = arith.cmpf ogt, %partial_max, %m : f32
            %un = arith.cmpf uno, %partial_max, %partial_max : f32
            %or = arith.select %gt, %partial_max, %m : f32
            %m_next = arith.select %un, %partial_max, %or : f32
          %same = arith.cmpf ole, %m_next, %m : f32
          %rescale_argument = arith.subf %m, %m_next : f32
          %rescale_exp = math.exp %rescale_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %rescale = arith.select %same, %unit, %rescale_exp : f32
          %r = arith.mulf %s, %rescale : f32
          %lowest = arith.cmpf ole, %partial_max, %negative_infinity : f32
          %difference = arith.subf %partial_max, %m_next : f32
          %scale = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %scaled = arith.mulf %partial_sum, %scale : f32
          %term = arith.select %lowest, %positive_zero, %scaled : f32
          %s_next = arith.addf %r, %term : f32
          %g_next = arith.addf %g, %partial_label : f32
          scf.yield %m_next, %s_next, %g_next : f32, f32, f32
        } {kcert.id = "k"}
        %logarithm = math.log %total {kcert.arithmetic = "fp32-log-approx/v1"} : f32
        %gap = arith.subf %maximum, %selected : f32
        %value = arith.addf %gap, %logarithm : f32
        %inside = arith.cmpi ult, %label, %classes : i64
        %ignored = arith.cmpi eq, %label, %ignore : i64
        %dropped = arith.select %ignored, %positive_zero, %nan : f32
        %row_loss = arith.select %inside, %value, %dropped : f32
        %row_weight = arith.select %ignored, %positive_zero, %unit : f32
        %out_index = arith.addi %first_row, %column : index
        memref.store %row_loss, %loss[%out_index] : memref<32768xf32>
        memref.store %row_weight, %weight[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cross_entropy_sum1(%a_in: memref<32768xf32>, %b_in: memref<32768xf32>, %a_out: memref<1024xf32>, %b_out: memref<1024xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 32 : index
    %columns = arith.constant 1024 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slot = %zero to %active step %one {
      %out_base = arith.muli %slot, %columns : index
      scf.for %column = %zero to %columns step %one {
        %a_total, %b_total = scf.for %fold = %zero to %fold_rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %fold, %columns : index
          %index = arith.addi %offset, %column : index
          %a_value = memref.load %a_in[%index] : memref<32768xf32>
          %b_value = memref.load %b_in[%index] : memref<32768xf32>
          %a_next = arith.addf %a, %a_value : f32
          %b_next = arith.addf %b, %b_value : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %a_total, %a_out[%out_index] : memref<1024xf32>
        memref.store %b_total, %b_out[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cross_entropy_sum2(%a_in: memref<1024xf32>, %b_in: memref<1024xf32>, %a_out: memref<32xf32>, %b_out: memref<32xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 32 : index
    %columns = arith.constant 32 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slot = %zero to %active step %one {
      %out_base = arith.muli %slot, %columns : index
      scf.for %column = %zero to %columns step %one {
        %a_total, %b_total = scf.for %fold = %zero to %fold_rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %fold, %columns : index
          %index = arith.addi %offset, %column : index
          %a_value = memref.load %a_in[%index] : memref<1024xf32>
          %b_value = memref.load %b_in[%index] : memref<1024xf32>
          %a_next = arith.addf %a, %a_value : f32
          %b_next = arith.addf %b, %b_value : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %a_total, %a_out[%out_index] : memref<32xf32>
        memref.store %b_total, %b_out[%out_index] : memref<32xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cross_entropy_mean(%a_in: memref<32xf32>, %b_in: memref<32xf32>, %out: memref<1xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 32 : index
    %columns = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    scf.for %slot = %zero to %active step %one {
      %out_base = arith.muli %slot, %columns : index
      scf.for %column = %zero to %columns step %one {
        %a_total, %b_total = scf.for %fold = %zero to %fold_rows step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %offset = arith.muli %fold, %columns : index
          %index = arith.addi %offset, %column : index
          %a_value = memref.load %a_in[%index] : memref<32xf32>
          %b_value = memref.load %b_in[%index] : memref<32xf32>
          %a_next = arith.addf %a, %a_value : f32
          %b_next = arith.addf %b, %b_value : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        %mean = arith.divf %a_total, %b_total : f32
        memref.store %mean, %out[%out_index] : memref<1xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
