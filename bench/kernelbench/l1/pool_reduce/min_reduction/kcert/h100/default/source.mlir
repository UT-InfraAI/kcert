module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<32xf32>, %output: memref<8xf32>, %batches: index) {
    func.call @min_reduction(%input, %output, %batches) {kcert.stage = "min_reduction"} : (memref<32xf32>, memref<8xf32>, index) -> ()
    return
  }

  func.func @min_reduction(%input: memref<32xf32>, %output: memref<8xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 4 : index
    %columns = arith.constant 4 : index
    %batch_pitch = arith.constant 16 : index
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %first_index = arith.addi %base, %column : index
        %first = memref.load %input[%first_index] : memref<32xf32>
        %minimum = scf.for %row = %one to %rows step %one iter_args(%acc = %first) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<32xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %acc, %x : f32
          %picked = arith.select %keep_acc, %acc, %x : f32
          %next = arith.select %acc_ordered, %picked, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %minimum, %output[%out_index] : memref<8xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
