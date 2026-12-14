module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @tanh(%input, %output, %n) {kcert.stage = "tanh"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @tanh(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %one = arith.constant 1.0 : f32
    %two = arith.constant 2.0 : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %twice = arith.mulf %x, %two : f32
      %e = math.exp %twice {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %denominator = arith.addf %e, %one : f32
      %quotient = arith.divf %two, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
      %y = arith.subf %one, %quotient : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
