module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<83865600xf32>, %output: memref<20480xf32>, %batches: index) {
    func.call @mean_reduction(%input, %output, %batches) {kcert.stage = "mean_reduction"} : (memref<83865600xf32>, memref<20480xf32>, index) -> ()
    return
  }

  func.func @mean_reduction(%input: memref<83865600xf32>, %output: memref<20480xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 4095 : index
    %columns = arith.constant 5 : index
    %batch_pitch = arith.constant 20475 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 4095.0 : f32
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<83865600xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %total, %count : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %mean, %output[%out_index] : memref<20480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
