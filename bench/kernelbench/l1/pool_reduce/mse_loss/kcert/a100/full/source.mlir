module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%predictions: memref<1073741824xf32>, %targets: memref<1073741824xf32>, %out: memref<1xf32>, %groups: index, %r1: index, %r2: index, %active: index) {
    %p0 = memref.alloc() : memref<1048576xf32>
    %p1 = memref.alloc() : memref<8192xf32>
    %p2 = memref.alloc() : memref<128xf32>
    func.call @mse_partials(%predictions, %targets, %p0, %groups) {kcert.stage = "partials"} : (memref<1073741824xf32>, memref<1073741824xf32>, memref<1048576xf32>, index) -> ()
    func.call @sum_reduction(%p0, %p1, %r1) {kcert.stage = "reduce1"} : (memref<1048576xf32>, memref<8192xf32>, index) -> ()
    func.call @sum_reduction_0(%p1, %p2, %r2) {kcert.stage = "reduce2"} : (memref<8192xf32>, memref<128xf32>, index) -> ()
    func.call @mean_stage(%p2, %out, %active) {kcert.stage = "mean"} : (memref<128xf32>, memref<1xf32>, index) -> ()
    return
  }

  func.func @mse_partials(%predictions: memref<1073741824xf32>, %targets: memref<1073741824xf32>, %partials: memref<1048576xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 256 : index
    %columns = arith.constant 32768 : index
    %packets = arith.constant 8192 : index
    %lanes = arith.constant 4 : index
    %lane1 = arith.constant 1 : index
    %lane2 = arith.constant 2 : index
    %lane3 = arith.constant 3 : index
    %group_pitch = arith.constant 8388608 : index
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
          %x0 = memref.load %predictions[%index] : memref<1073741824xf32>
          %y0 = memref.load %targets[%index] : memref<1073741824xf32>
          %difference0 = arith.subf %x0, %y0 : f32
          %square0 = arith.mulf %difference0, %difference0 : f32
          %partial0 = arith.addf %acc, %square0 : f32
          %x1 = memref.load %predictions[%index1] : memref<1073741824xf32>
          %y1 = memref.load %targets[%index1] : memref<1073741824xf32>
          %difference1 = arith.subf %x1, %y1 : f32
          %square1 = arith.mulf %difference1, %difference1 : f32
          %partial1 = arith.addf %partial0, %square1 : f32
          %x2 = memref.load %predictions[%index2] : memref<1073741824xf32>
          %y2 = memref.load %targets[%index2] : memref<1073741824xf32>
          %difference2 = arith.subf %x2, %y2 : f32
          %square2 = arith.mulf %difference2, %difference2 : f32
          %partial2 = arith.addf %partial1, %square2 : f32
          %x3 = memref.load %predictions[%index3] : memref<1073741824xf32>
          %y3 = memref.load %targets[%index3] : memref<1073741824xf32>
          %difference3 = arith.subf %x3, %y3 : f32
          %square3 = arith.mulf %difference3, %difference3 : f32
          %next = arith.addf %partial2, %square3 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %partials[%out_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sum_reduction(%input: memref<1048576xf32>, %output: memref<8192xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 128 : index
    %columns = arith.constant 8192 : index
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
        memref.store %total, %output[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sum_reduction_0(%input: memref<8192xf32>, %output: memref<128xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 64 : index
    %columns = arith.constant 128 : index
    %batch_pitch = arith.constant 8192 : index
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<8192xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %output[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @mean_stage(%sums: memref<128xf32>, %output: memref<1xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 128 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 1073741824.0 : f32
    scf.for %slot = %zero to %active step %one {
      %base = arith.muli %slot, %rows : index
      scf.for %column = %zero to %one step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %row_base = arith.addi %base, %row : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %sums[%index] : memref<128xf32>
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
