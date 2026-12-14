module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%left: memref<256xf32>, %right: memref<256xf32>, %output: memref<256xf32>, %n: index) {
    func.call @pointwise_add(%left, %right, %output, %n) {kcert.stage = "pointwise_add"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    return
  }

  func.func @pointwise_add(%left: memref<256xf32>, %right: memref<256xf32>, %output: memref<256xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    scf.for %i = %lower to %n step %step {
      %x = memref.load %left[%i] : memref<256xf32>
      %y = memref.load %right[%i] : memref<256xf32>
      %sum = arith.addf %x, %y : f32
      memref.store %sum, %output[%i] : memref<256xf32>
    } {kcert.id = "elem"}
    return
  }
}
