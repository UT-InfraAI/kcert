module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @hardsigmoid(%input, %output, %n) {kcert.stage = "hardsigmoid"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @hardsigmoid(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %zero = arith.constant 0.0 : f32
    %three = arith.constant 3.0 : f32
    %six = arith.constant 6.0 : f32
    %one_sixth = arith.constant 0x3E2AAAAB : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %sum = arith.addf %x, %three : f32
      %below = arith.cmpf ogt, %zero, %sum : f32
      %lo = arith.select %below, %zero, %sum : f32
      %above = arith.cmpf ogt, %lo, %six : f32
      %clamped = arith.select %above, %six, %lo : f32
      %y = arith.mulf %clamped, %one_sixth : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
