module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1073741824xf32>, %scalar: memref<1xf32>, %output: memref<1073741824xf32>, %n: index) {
    func.call @matrix_scalar(%input, %scalar, %output, %n) {kcert.stage = "matrix_scalar"} : (memref<1073741824xf32>, memref<1xf32>, memref<1073741824xf32>, index) -> ()
    return
  }

  func.func @matrix_scalar(%input: memref<1073741824xf32>, %scalar: memref<1xf32>, %output: memref<1073741824xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1073741824xf32>
      %s = memref.load %scalar[%lower] : memref<1xf32>
      %product = arith.mulf %x, %s : f32
      memref.store %product, %output[%i] : memref<1073741824xf32>
    } {kcert.id = "elem"}
    return
  }
}
