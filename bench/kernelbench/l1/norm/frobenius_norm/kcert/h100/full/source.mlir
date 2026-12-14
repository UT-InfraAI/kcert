module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1879048192xf32>, %y: memref<1879048192xf32>, %groups: index, %r1: index, %r2: index, %active: index, %n: index) {
    %p0 = memref.alloc() : memref<1835008xf32>
    %p1 = memref.alloc() : memref<8192xf32>
    %p2 = memref.alloc() : memref<128xf32>
    %norm = memref.alloc() : memref<1xf32>
    func.call @frobenius_partials(%x, %p0, %groups) {kcert.stage = "partials"} : (memref<1879048192xf32>, memref<1835008xf32>, index) -> ()
    func.call @sum_reduction(%p0, %p1, %r1) {kcert.stage = "reduce1"} : (memref<1835008xf32>, memref<8192xf32>, index) -> ()
    func.call @sum_reduction_0(%p1, %p2, %r2) {kcert.stage = "reduce2"} : (memref<8192xf32>, memref<128xf32>, index) -> ()
    func.call @frobenius_norm_stage(%p2, %norm, %active) {kcert.stage = "norm"} : (memref<128xf32>, memref<1xf32>, index) -> ()
    func.call @frobenius_normalize(%x, %norm, %y, %n) {kcert.stage = "normalize"} : (memref<1879048192xf32>, memref<1xf32>, memref<1879048192xf32>, index) -> ()
    return
  }

  func.func @frobenius_partials(%x: memref<1879048192xf32>, %partials: memref<1835008xf32>, %groups: index) {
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
          %v0 = memref.load %x[%index] : memref<1879048192xf32>
          %square0 = arith.mulf %v0, %v0 : f32
          %partial0 = arith.addf %acc, %square0 : f32
          %v1 = memref.load %x[%index1] : memref<1879048192xf32>
          %square1 = arith.mulf %v1, %v1 : f32
          %partial1 = arith.addf %partial0, %square1 : f32
          %v2 = memref.load %x[%index2] : memref<1879048192xf32>
          %square2 = arith.mulf %v2, %v2 : f32
          %partial2 = arith.addf %partial1, %square2 : f32
          %v3 = memref.load %x[%index3] : memref<1879048192xf32>
          %square3 = arith.mulf %v3, %v3 : f32
          %next = arith.addf %partial2, %square3 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %partials[%out_index] : memref<1835008xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @sum_reduction(%input: memref<1835008xf32>, %output: memref<8192xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 224 : index
    %columns = arith.constant 8192 : index
    %batch_pitch = arith.constant 1835008 : index
    %initial = arith.constant 0.0 : f32
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<1835008xf32>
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

  func.func @frobenius_norm_stage(%sums: memref<128xf32>, %output: memref<1xf32>, %active: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 128 : index
    %initial = arith.constant 0.0 : f32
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
        %root = math.sqrt %total : f32
        %out_index = arith.addi %slot, %column : index
        memref.store %root, %output[%out_index] : memref<1xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @frobenius_normalize(%x: memref<1879048192xf32>, %norm: memref<1xf32>, %output: memref<1879048192xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    scf.for %i = %lower to %n step %step {
      %value = memref.load %x[%i] : memref<1879048192xf32>
      %divisor = memref.load %norm[%lower] : memref<1xf32>
      %quotient = arith.divf %value, %divisor : f32
      memref.store %quotient, %output[%i] : memref<1879048192xf32>
    } {kcert.id = "elem"}
    return
  }
}
