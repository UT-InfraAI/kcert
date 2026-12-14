module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1073741824xf32>, %output: memref<1073741824xf32>, %rows: index) {
    func.call @cumsum_exclusive(%input, %output, %rows) {kcert.stage = "cumsum_exclusive"} : (memref<1073741824xf32>, memref<1073741824xf32>, index) -> ()
    return
  }

  func.func @cumsum_exclusive(%input: memref<1073741824xf32>, %output: memref<1073741824xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 32768 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
        %index = arith.addi %base, %column : index
        %x = memref.load %input[%index] : memref<1073741824xf32>
        memref.store %acc, %output[%index] : memref<1073741824xf32>
        %next = arith.addf %acc, %x : f32
        scf.yield %next : f32
      } {kcert.id = "k"}
    } {kcert.id = "row"}
    return
  }
}
