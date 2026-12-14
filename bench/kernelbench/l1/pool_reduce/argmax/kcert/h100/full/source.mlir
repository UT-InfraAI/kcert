module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<2146959360xf32>, %output: memref<524160xi64>, %batches: index) {
    func.call @argmax(%input, %output, %batches) {kcert.stage = "argmax"} : (memref<2146959360xf32>, memref<524160xi64>, index) -> ()
    return
  }

  func.func @argmax(%input: memref<2146959360xf32>, %output: memref<524160xi64>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant 4096 : index
    %columns = arith.constant 4095 : index
    %batch_pitch = arith.constant 16773120 : index
    %zero64 = arith.constant 0 : i64
    %true = arith.constant true
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      %out_base = arith.muli %batch, %columns : index
      scf.for %column = %zero to %columns step %one {
        %first_index = arith.addi %base, %column : index
        %first = memref.load %input[%first_index] : memref<2146959360xf32>
        %maximum, %winner = scf.for %row = %one to %rows step %one
            iter_args(%acc = %first, %best = %zero64) -> (f32, i64) {
          %offset = arith.muli %row, %columns : index
          %row_base = arith.addi %base, %offset : index
          %index = arith.addi %row_base, %column : index
          %x = memref.load %input[%index] : memref<2146959360xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_numeric = arith.cmpf ole, %x, %acc : f32
          %keep = arith.select %acc_ordered, %keep_numeric, %true : i1
          %row64 = arith.index_castui %row : index to i64
          %next_max = arith.select %keep, %acc, %x : f32
          %next_index = arith.select %keep, %best, %row64 : i64
          scf.yield %next_max, %next_index : f32, i64
        }
        %out_index = arith.addi %out_base, %column : index
        memref.store %winner, %output[%out_index] : memref<524160xi64>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
