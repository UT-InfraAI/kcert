module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @hardtanh(%input, %output, %n) {kcert.stage = "hardtanh"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @hardtanh(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %minimum = arith.constant 0xBF800000 : f32
    %maximum = arith.constant 0x3F800000 : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %below = arith.cmpf ole, %x, %minimum : f32
      %lo = arith.select %below, %minimum, %x : f32
      %above = arith.cmpf ole, %maximum, %lo : f32
      %y = arith.select %above, %maximum, %lo : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
