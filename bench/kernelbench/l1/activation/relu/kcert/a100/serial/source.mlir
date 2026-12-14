module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<256xf32>, %output: memref<256xf32>, %n: index) {
    func.call @relu_serial(%input, %output, %n) {kcert.stage = "relu_serial"} : (memref<256xf32>, memref<256xf32>, index) -> ()
    return
  }

  func.func @relu_serial(%input: memref<256xf32>, %output: memref<256xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<256xf32>
      %nonpositive = arith.cmpf ole, %x, %zero : f32
      %y = arith.select %nonpositive, %zero, %x : f32
      memref.store %y, %output[%i] : memref<256xf32>
    } {kcert.id = "elem"}
    return
  }
}
