module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @leaky_relu(%input, %output, %n) {kcert.stage = "leaky_relu"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @leaky_relu(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %zero = arith.constant 0.0 : f32
    %slope = arith.constant 0x3C23D70A : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %nonpositive = arith.cmpf ole, %x, %zero : f32
      %scaled = arith.mulf %x, %slope : f32
      %y = arith.select %nonpositive, %scaled, %x : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
