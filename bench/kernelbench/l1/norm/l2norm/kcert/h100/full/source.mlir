module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<2147450880xf32>, %y: memref<2147450880xf32>, %rows: index, %count: index) {
    %partials = memref.alloc() : memref<8355840xf32>
    %scale = memref.alloc() : memref<32768xf32>
    func.call @l2_partial(%x, %partials, %rows) {kcert.stage = "partial"} : (memref<2147450880xf32>, memref<8355840xf32>, index) -> ()
    func.call @l2_norm(%partials, %scale, %rows) {kcert.stage = "reduce"} : (memref<8355840xf32>, memref<32768xf32>, index) -> ()
    func.call @l2_normalize(%x, %scale, %y, %count) {kcert.stage = "normalize"} : (memref<2147450880xf32>, memref<32768xf32>, memref<2147450880xf32>, index) -> ()
    return
  }

  func.func @l2_partial(%input: memref<2147450880xf32>, %partial: memref<8355840xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %folds = arith.constant 257 : index
    %columns = arith.constant 255 : index
    %row_pitch = arith.constant 65535 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %row_pitch : index
      %out_base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %fold = %zero to %folds step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %fold, %columns : index
          %fold_base = arith.addi %base, %offset : index
          %index = arith.addi %fold_base, %column : index
          %x = memref.load %input[%index] : memref<2147450880xf32>
          %square = arith.mulf %x, %x : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %total, %partial[%out_index] : memref<8355840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l2_norm(%partial: memref<8355840xf32>, %norm: memref<32768xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 255 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %slot = %zero to %one step %one {
        %total = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %x = memref.load %partial[%index] : memref<8355840xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %root = math.sqrt %total : f32
        %out_index = arith.addi %row, %slot : index
        memref.store %root, %norm[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l2_normalize(%input: memref<2147450880xf32>, %norm: memref<32768xf32>, %output: memref<2147450880xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 65535 : index
    scf.for %index = %zero to %count step %one {
      %row = arith.divui %index, %width : index
      %scale = memref.load %norm[%row] : memref<32768xf32>
      %x = memref.load %input[%index] : memref<2147450880xf32>
      %y = arith.divf %x, %scale : f32
      memref.store %y, %output[%index] : memref<2147450880xf32>
    } {kcert.id = "elem"}
    return
  }
}
