module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%predictions: memref<1073741824xf32>, %targets: memref<1073741824xf32>, %out: memref<1xf32>, %groups: index, %r1: index, %r2: index, %active: index) {
    %p0 = memref.alloc() : memref<1048576xf32>
    %p1 = memref.alloc() : memref<8192xf32>
    %p2 = memref.alloc() : memref<128xf32>
    func.call @huber_partials(%predictions, %targets, %p0, %groups) {kcert.stage = "partials"} : (memref<1073741824xf32>, memref<1073741824xf32>, memref<1048576xf32>, index) -> ()
    func.call @sum_reduction(%p0, %p1, %r1) {kcert.stage = "reduce1"} : (memref<1048576xf32>, memref<8192xf32>, index) -> ()
    func.call @sum_reduction_0(%p1, %p2, %r2) {kcert.stage = "reduce2"} : (memref<8192xf32>, memref<128xf32>, index) -> ()
    func.call @mean_stage(%p2, %out, %active) {kcert.stage = "mean"} : (memref<128xf32>, memref<1xf32>, index) -> ()
    return
  }

  func.func @huber_partials(%predictions: memref<1073741824xf32>, %targets: memref<1073741824xf32>, %partials: memref<1048576xf32>, %groups: index) {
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
    %negative_unit = arith.constant -1.0 : f32
    %half = arith.constant 0.5 : f32
    %beta = arith.constant 1.0 : f32
    %negative_half = arith.constant -0.5 : f32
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
          %negated0 = arith.mulf %y0, %negative_unit : f32
          %difference0 = arith.addf %x0, %negated0 : f32
          %nonpositive0 = arith.cmpf ole, %difference0, %initial : f32
          %flipped0 = arith.mulf %difference0, %negative_unit : f32
          %magnitude0 = arith.select %nonpositive0, %flipped0, %difference0 : f32
          %scaled0 = arith.mulf %half, %magnitude0 : f32
          %product0 = arith.mulf %scaled0, %magnitude0 : f32
          %quadratic0 = arith.divf %product0, %beta : f32
          %linear0 = arith.addf %magnitude0, %negative_half : f32
          %inside0 = arith.cmpf ogt, %beta, %magnitude0 : f32
          %term0 = arith.select %inside0, %quadratic0, %linear0 : f32
          %partial0 = arith.addf %acc, %term0 : f32
          %x1 = memref.load %predictions[%index1] : memref<1073741824xf32>
          %y1 = memref.load %targets[%index1] : memref<1073741824xf32>
          %negated1 = arith.mulf %y1, %negative_unit : f32
          %difference1 = arith.addf %x1, %negated1 : f32
          %nonpositive1 = arith.cmpf ole, %difference1, %initial : f32
          %flipped1 = arith.mulf %difference1, %negative_unit : f32
          %magnitude1 = arith.select %nonpositive1, %flipped1, %difference1 : f32
          %scaled1 = arith.mulf %half, %magnitude1 : f32
          %product1 = arith.mulf %scaled1, %magnitude1 : f32
          %quadratic1 = arith.divf %product1, %beta : f32
          %linear1 = arith.addf %magnitude1, %negative_half : f32
          %inside1 = arith.cmpf ogt, %beta, %magnitude1 : f32
          %term1 = arith.select %inside1, %quadratic1, %linear1 : f32
          %partial1 = arith.addf %partial0, %term1 : f32
          %x2 = memref.load %predictions[%index2] : memref<1073741824xf32>
          %y2 = memref.load %targets[%index2] : memref<1073741824xf32>
          %negated2 = arith.mulf %y2, %negative_unit : f32
          %difference2 = arith.addf %x2, %negated2 : f32
          %nonpositive2 = arith.cmpf ole, %difference2, %initial : f32
          %flipped2 = arith.mulf %difference2, %negative_unit : f32
          %magnitude2 = arith.select %nonpositive2, %flipped2, %difference2 : f32
          %scaled2 = arith.mulf %half, %magnitude2 : f32
          %product2 = arith.mulf %scaled2, %magnitude2 : f32
          %quadratic2 = arith.divf %product2, %beta : f32
          %linear2 = arith.addf %magnitude2, %negative_half : f32
          %inside2 = arith.cmpf ogt, %beta, %magnitude2 : f32
          %term2 = arith.select %inside2, %quadratic2, %linear2 : f32
          %partial2 = arith.addf %partial1, %term2 : f32
          %x3 = memref.load %predictions[%index3] : memref<1073741824xf32>
          %y3 = memref.load %targets[%index3] : memref<1073741824xf32>
          %negated3 = arith.mulf %y3, %negative_unit : f32
          %difference3 = arith.addf %x3, %negated3 : f32
          %nonpositive3 = arith.cmpf ole, %difference3, %initial : f32
          %flipped3 = arith.mulf %difference3, %negative_unit : f32
          %magnitude3 = arith.select %nonpositive3, %flipped3, %difference3 : f32
          %scaled3 = arith.mulf %half, %magnitude3 : f32
          %product3 = arith.mulf %scaled3, %magnitude3 : f32
          %quadratic3 = arith.divf %product3, %beta : f32
          %linear3 = arith.addf %magnitude3, %negative_half : f32
          %inside3 = arith.cmpf ogt, %beta, %magnitude3 : f32
          %term3 = arith.select %inside3, %quadratic3, %linear3 : f32
          %next = arith.addf %partial2, %term3 : f32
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
