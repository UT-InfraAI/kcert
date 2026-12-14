module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%predictions: memref<268435456xf32>, %targets: memref<268435456xf32>, %out: memref<1xf32>, %groups: index, %r1: index, %r2: index, %active: index) {
    %p0 = memref.alloc() : memref<1048576xf32>
    %p1 = memref.alloc() : memref<4096xf32>
    %p2 = memref.alloc() : memref<64xf32>
    func.call @kl_partials(%predictions, %targets, %p0, %groups) {kcert.stage = "partials"} : (memref<268435456xf32>, memref<268435456xf32>, memref<1048576xf32>, index) -> ()
    func.call @sum_reduction(%p0, %p1, %r1) {kcert.stage = "reduce1"} : (memref<1048576xf32>, memref<4096xf32>, index) -> ()
    func.call @sum_reduction_0(%p1, %p2, %r2) {kcert.stage = "reduce2"} : (memref<4096xf32>, memref<64xf32>, index) -> ()
    func.call @mean_stage(%p2, %out, %active) {kcert.stage = "mean"} : (memref<64xf32>, memref<1xf32>, index) -> ()
    return
  }

  func.func @kl_partials(%predictions: memref<268435456xf32>, %targets: memref<268435456xf32>, %partials: memref<1048576xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %columns = arith.constant 16384 : index
    %packets = arith.constant 4096 : index
    %lanes = arith.constant 4 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %group_pitch = arith.constant 1048576 : index
    %initial = arith.constant 0.0 : f32
    scf.for %group = %zero to %groups step %one {
      %base = arith.muli %group, %group_pitch : index
      %out_base = arith.muli %group, %packets : index
      scf.for %column = %zero to %packets step %one {
        %first = arith.muli %column, %lanes : index
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %first : index
          %index1 = arith.addi %index, %lane1 : index
          %index2 = arith.addi %index, %lane2 : index
          %index3 = arith.addi %index, %lane3 : index
          %p0 = memref.load %predictions[%index] : memref<268435456xf32>
          %t0 = memref.load %targets[%index] : memref<268435456xf32>
          %lp0 = math.log %p0 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %lt0 = math.log %t0 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %a0 = arith.mulf %t0, %lt0 : f32
          %nonpositive0 = arith.cmpf ole, %t0, %initial : f32
          %nonnegative0 = arith.cmpf ole, %initial, %t0 : f32
          %inner0 = arith.select %nonnegative0, %initial, %a0 : f32
          %x0 = arith.select %nonpositive0, %inner0, %a0 : f32
          %m0 = arith.mulf %t0, %lp0 : f32
          %term0 = arith.subf %x0, %m0 : f32
          %partial0 = arith.addf %acc, %term0 : f32
          %p1 = memref.load %predictions[%index1] : memref<268435456xf32>
          %t1 = memref.load %targets[%index1] : memref<268435456xf32>
          %lp1 = math.log %p1 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %lt1 = math.log %t1 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %a1 = arith.mulf %t1, %lt1 : f32
          %nonpositive1 = arith.cmpf ole, %t1, %initial : f32
          %nonnegative1 = arith.cmpf ole, %initial, %t1 : f32
          %inner1 = arith.select %nonnegative1, %initial, %a1 : f32
          %x1 = arith.select %nonpositive1, %inner1, %a1 : f32
          %m1 = arith.mulf %t1, %lp1 : f32
          %term1 = arith.subf %x1, %m1 : f32
          %partial1 = arith.addf %partial0, %term1 : f32
          %p2 = memref.load %predictions[%index2] : memref<268435456xf32>
          %t2 = memref.load %targets[%index2] : memref<268435456xf32>
          %lp2 = math.log %p2 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %lt2 = math.log %t2 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %a2 = arith.mulf %t2, %lt2 : f32
          %nonpositive2 = arith.cmpf ole, %t2, %initial : f32
          %nonnegative2 = arith.cmpf ole, %initial, %t2 : f32
          %inner2 = arith.select %nonnegative2, %initial, %a2 : f32
          %x2 = arith.select %nonpositive2, %inner2, %a2 : f32
          %m2 = arith.mulf %t2, %lp2 : f32
          %term2 = arith.subf %x2, %m2 : f32
          %partial2 = arith.addf %partial1, %term2 : f32
          %p3 = memref.load %predictions[%index3] : memref<268435456xf32>
          %t3 = memref.load %targets[%index3] : memref<268435456xf32>
          %lp3 = math.log %p3 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %lt3 = math.log %t3 {kcert.arithmetic = "fp32-log-approx/v1"} : f32
          %a3 = arith.mulf %t3, %lt3 : f32
          %nonpositive3 = arith.cmpf ole, %t3, %initial : f32
          %nonnegative3 = arith.cmpf ole, %initial, %t3 : f32
          %inner3 = arith.select %nonnegative3, %initial, %a3 : f32
          %x3 = arith.select %nonpositive3, %inner3, %a3 : f32
          %m3 = arith.mulf %t3, %lp3 : f32
          %term3 = arith.subf %x3, %m3 : f32
          %next = arith.addf %partial2, %term3 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %partials[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sum_reduction(%input: memref<1048576xf32>, %output: memref<4096xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 256 : index
    %columns = arith.constant 4096 : index
    %batch_pitch = arith.constant 1048576 : index
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<1048576xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %output[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sum_reduction_0(%input: memref<4096xf32>, %output: memref<64xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %columns = arith.constant 64 : index
    %batch_pitch = arith.constant 4096 : index
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<4096xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %output[%out_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_stage(%sums: memref<64xf32>, %output: memref<1xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 16384.0 : f32
    scf.for %slot = %zero to %active step %one {
      %base = arith.muli %slot, %rows : index
      scf.for %column = %zero to %one step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %row_base = arith.addi %base, %row : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %sums[%index] : memref<64xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %total, %count : f32
        %out_index = arith.addi %slot, %column : index
        memref.store %mean, %output[%out_index] : memref<1xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
