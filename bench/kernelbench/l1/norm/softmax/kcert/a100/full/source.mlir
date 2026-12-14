module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1610612736xf32>, %y: memref<1610612736xf32>, %rows: index, %count: index) {
    %pm = memref.alloc() : memref<6291456xf32>
    %ps = memref.alloc() : memref<6291456xf32>
    %q = memref.alloc() : memref<262144xf32>
    %maximum = memref.alloc() : memref<4096xf32>
    %t = memref.alloc() : memref<262144xf32>
    %inverse = memref.alloc() : memref<4096xf32>
    func.call @softmax_partial(%x, %pm, %ps, %rows) {kcert.stage = "partial"} : (memref<1610612736xf32>, memref<6291456xf32>, memref<6291456xf32>, index) -> ()
    func.call @softmax_rowmax_a(%pm, %q, %rows) {kcert.stage = "rowmax_a"} : (memref<6291456xf32>, memref<262144xf32>, index) -> ()
    func.call @softmax_rowmax_b(%q, %maximum, %rows) {kcert.stage = "rowmax_b"} : (memref<262144xf32>, memref<4096xf32>, index) -> ()
    func.call @softmax_sum_a(%pm, %ps, %maximum, %t, %rows) {kcert.stage = "sum_a"} : (memref<6291456xf32>, memref<6291456xf32>, memref<4096xf32>, memref<262144xf32>, index) -> ()
    func.call @softmax_sum_b(%t, %inverse, %rows) {kcert.stage = "sum_b"} : (memref<262144xf32>, memref<4096xf32>, index) -> ()
    func.call @softmax_normalize(%x, %maximum, %inverse, %y, %count) {kcert.stage = "normalize"} : (memref<1610612736xf32>, memref<4096xf32>, memref<4096xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @softmax_partial(%x: memref<1610612736xf32>, %pm: memref<6291456xf32>, %ps: memref<6291456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %steps = arith.constant 16 : index
    %columns = arith.constant 24576 : index
    %packets = arith.constant 1536 : index
    %lanes = arith.constant 16 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %lane4 = arith.constant 4 : index
    %lane5 = arith.constant 5 : index
    %lane6 = arith.constant 6 : index
    %lane7 = arith.constant 7 : index
    %lane8 = arith.constant 8 : index
    %lane9 = arith.constant 9 : index
    %lane10 = arith.constant 10 : index
    %lane11 = arith.constant 11 : index
    %lane12 = arith.constant 12 : index
    %lane13 = arith.constant 13 : index
    %lane14 = arith.constant 14 : index
    %lane15 = arith.constant 15 : index
    %row_pitch = arith.constant 393216 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %m, %s = scf.for %step = %zero to %steps step %one iter_args(%a = %negative_infinity, %b = %positive_zero) -> (f32, f32) {
          %offset = arith.muli %step, %columns : index
          %step_base = arith.addi %base, %offset : index
          %index0 = arith.addi %step_base, %first : index
          %index1 = arith.addi %index0, %lane1 : index
          %index2 = arith.addi %index0, %lane2 : index
          %index3 = arith.addi %index0, %lane3 : index
          %index4 = arith.addi %index0, %lane4 : index
          %index5 = arith.addi %index0, %lane5 : index
          %index6 = arith.addi %index0, %lane6 : index
          %index7 = arith.addi %index0, %lane7 : index
          %index8 = arith.addi %index0, %lane8 : index
          %index9 = arith.addi %index0, %lane9 : index
          %index10 = arith.addi %index0, %lane10 : index
          %index11 = arith.addi %index0, %lane11 : index
          %index12 = arith.addi %index0, %lane12 : index
          %index13 = arith.addi %index0, %lane13 : index
          %index14 = arith.addi %index0, %lane14 : index
          %index15 = arith.addi %index0, %lane15 : index
          %v0 = memref.load %x[%index0] : memref<1610612736xf32>
          %v1 = memref.load %x[%index1] : memref<1610612736xf32>
          %v2 = memref.load %x[%index2] : memref<1610612736xf32>
          %v3 = memref.load %x[%index3] : memref<1610612736xf32>
          %v4 = memref.load %x[%index4] : memref<1610612736xf32>
          %v5 = memref.load %x[%index5] : memref<1610612736xf32>
          %v6 = memref.load %x[%index6] : memref<1610612736xf32>
          %v7 = memref.load %x[%index7] : memref<1610612736xf32>
          %v8 = memref.load %x[%index8] : memref<1610612736xf32>
          %v9 = memref.load %x[%index9] : memref<1610612736xf32>
          %v10 = memref.load %x[%index10] : memref<1610612736xf32>
          %v11 = memref.load %x[%index11] : memref<1610612736xf32>
          %v12 = memref.load %x[%index12] : memref<1610612736xf32>
          %v13 = memref.load %x[%index13] : memref<1610612736xf32>
          %v14 = memref.load %x[%index14] : memref<1610612736xf32>
          %v15 = memref.load %x[%index15] : memref<1610612736xf32>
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
          %mx7 = arith.select %un7, %v7, %or7 : f32
          %gt8 = arith.cmpf ogt, %v8, %mx7 : f32
          %un8 = arith.cmpf uno, %v8, %v8 : f32
          %or8 = arith.select %gt8, %v8, %mx7 : f32
          %mx8 = arith.select %un8, %v8, %or8 : f32
          %gt9 = arith.cmpf ogt, %v9, %mx8 : f32
          %un9 = arith.cmpf uno, %v9, %v9 : f32
          %or9 = arith.select %gt9, %v9, %mx8 : f32
          %mx9 = arith.select %un9, %v9, %or9 : f32
          %gt10 = arith.cmpf ogt, %v10, %mx9 : f32
          %un10 = arith.cmpf uno, %v10, %v10 : f32
          %or10 = arith.select %gt10, %v10, %mx9 : f32
          %mx10 = arith.select %un10, %v10, %or10 : f32
          %gt11 = arith.cmpf ogt, %v11, %mx10 : f32
          %un11 = arith.cmpf uno, %v11, %v11 : f32
          %or11 = arith.select %gt11, %v11, %mx10 : f32
          %mx11 = arith.select %un11, %v11, %or11 : f32
          %gt12 = arith.cmpf ogt, %v12, %mx11 : f32
          %un12 = arith.cmpf uno, %v12, %v12 : f32
          %or12 = arith.select %gt12, %v12, %mx11 : f32
          %mx12 = arith.select %un12, %v12, %or12 : f32
          %gt13 = arith.cmpf ogt, %v13, %mx12 : f32
          %un13 = arith.cmpf uno, %v13, %v13 : f32
          %or13 = arith.select %gt13, %v13, %mx12 : f32
          %mx13 = arith.select %un13, %v13, %or13 : f32
          %gt14 = arith.cmpf ogt, %v14, %mx13 : f32
          %un14 = arith.cmpf uno, %v14, %v14 : f32
          %or14 = arith.select %gt14, %v14, %mx13 : f32
          %mx14 = arith.select %un14, %v14, %or14 : f32
          %gt15 = arith.cmpf ogt, %v15, %mx14 : f32
          %un15 = arith.cmpf uno, %v15, %v15 : f32
          %or15 = arith.select %gt15, %v15, %mx14 : f32
          %a_next = arith.select %un15, %v15, %or15 : f32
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
          %r7 = arith.addf %r6, %t7 : f32
          %lowest8 = arith.cmpf ole, %v8, %negative_infinity : f32
          %d8 = arith.subf %v8, %a_next : f32
          %e8 = math.exp %d8 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t8 = arith.select %lowest8, %positive_zero, %e8 : f32
          %r8 = arith.addf %r7, %t8 : f32
          %lowest9 = arith.cmpf ole, %v9, %negative_infinity : f32
          %d9 = arith.subf %v9, %a_next : f32
          %e9 = math.exp %d9 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t9 = arith.select %lowest9, %positive_zero, %e9 : f32
          %r9 = arith.addf %r8, %t9 : f32
          %lowest10 = arith.cmpf ole, %v10, %negative_infinity : f32
          %d10 = arith.subf %v10, %a_next : f32
          %e10 = math.exp %d10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t10 = arith.select %lowest10, %positive_zero, %e10 : f32
          %r10 = arith.addf %r9, %t10 : f32
          %lowest11 = arith.cmpf ole, %v11, %negative_infinity : f32
          %d11 = arith.subf %v11, %a_next : f32
          %e11 = math.exp %d11 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t11 = arith.select %lowest11, %positive_zero, %e11 : f32
          %r11 = arith.addf %r10, %t11 : f32
          %lowest12 = arith.cmpf ole, %v12, %negative_infinity : f32
          %d12 = arith.subf %v12, %a_next : f32
          %e12 = math.exp %d12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t12 = arith.select %lowest12, %positive_zero, %e12 : f32
          %r12 = arith.addf %r11, %t12 : f32
          %lowest13 = arith.cmpf ole, %v13, %negative_infinity : f32
          %d13 = arith.subf %v13, %a_next : f32
          %e13 = math.exp %d13 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t13 = arith.select %lowest13, %positive_zero, %e13 : f32
          %r13 = arith.addf %r12, %t13 : f32
          %lowest14 = arith.cmpf ole, %v14, %negative_infinity : f32
          %d14 = arith.subf %v14, %a_next : f32
          %e14 = math.exp %d14 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t14 = arith.select %lowest14, %positive_zero, %e14 : f32
          %r14 = arith.addf %r13, %t14 : f32
          %lowest15 = arith.cmpf ole, %v15, %negative_infinity : f32
          %d15 = arith.subf %v15, %a_next : f32
          %e15 = math.exp %d15 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %t15 = arith.select %lowest15, %positive_zero, %e15 : f32
          %b_next = arith.addf %r14, %t15 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %m, %pm[%out_index] : memref<6291456xf32>
        memref.store %s, %ps[%out_index] : memref<6291456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_rowmax_a(%pm: memref<6291456xf32>, %q: memref<262144xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 24 : index
    %columns = arith.constant 64 : index
    %row_pitch = arith.constant 1536 : index
    %initial = arith.constant 0xFF800000 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %fold, %columns : index
          %fold_base = arith.addi %base, %offset : index
          %index = arith.addi %fold_base, %column : index
          %value = memref.load %pm[%index] : memref<6291456xf32>
            %gt = arith.cmpf ogt, %value, %acc : f32
            %un = arith.cmpf uno, %value, %value : f32
            %or = arith.select %gt, %value, %acc : f32
            %next = arith.select %un, %value, %or : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %q[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_rowmax_b(%q: memref<262144xf32>, %maximum: memref<4096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 64 : index
    %columns = arith.constant 1 : index
    %row_pitch = arith.constant 64 : index
    %initial = arith.constant 0xFF800000 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %fold, %columns : index
          %fold_base = arith.addi %base, %offset : index
          %index = arith.addi %fold_base, %column : index
          %value = memref.load %q[%index] : memref<262144xf32>
            %gt = arith.cmpf ogt, %value, %acc : f32
            %un = arith.cmpf uno, %value, %value : f32
            %or = arith.select %gt, %value, %acc : f32
            %next = arith.select %un, %value, %or : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %maximum[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_sum_a(%pm: memref<6291456xf32>, %ps: memref<6291456xf32>, %maximum: memref<4096xf32>, %t: memref<262144xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 24 : index
    %columns = arith.constant 64 : index
    %row_pitch = arith.constant 1536 : index
    %initial = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %shift = memref.load %maximum[%row] : memref<4096xf32>
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %fold, %columns : index
          %fold_base = arith.addi %base, %offset : index
          %index = arith.addi %fold_base, %column : index
          %partial_max = memref.load %pm[%index] : memref<6291456xf32>
          %partial_sum = memref.load %ps[%index] : memref<6291456xf32>
          %difference = arith.subf %partial_max, %shift : f32
          %scale = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %term = arith.mulf %partial_sum, %scale : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %t[%out_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_sum_b(%t: memref<262144xf32>, %inverse: memref<4096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fold_rows = arith.constant 64 : index
    %columns = arith.constant 1 : index
    %row_pitch = arith.constant 64 : index
    %initial = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %fold, %columns : index
          %fold_base = arith.addi %base, %offset : index
          %index = arith.addi %fold_base, %column : index
          %value = memref.load %t[%index] : memref<262144xf32>
          %next = arith.addf %acc, %value : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        %reciprocal = arith.divf %unit, %folded : f32
        memref.store %reciprocal, %inverse[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_normalize(%x: memref<1610612736xf32>, %maximum: memref<4096xf32>, %inverse: memref<4096xf32>, %y: memref<1610612736xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %row_pitch = arith.constant 393216 : index
    scf.for %index = %zero to %count step %one {
      %row = arith.divui %index, %row_pitch : index
      %shift = memref.load %maximum[%row] : memref<4096xf32>
      %scale = memref.load %inverse[%row] : memref<4096xf32>
      %v = memref.load %x[%index] : memref<1610612736xf32>
      %difference = arith.subf %v, %shift : f32
      %e = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %value = arith.mulf %e, %scale : f32
      memref.store %value, %y[%index] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
