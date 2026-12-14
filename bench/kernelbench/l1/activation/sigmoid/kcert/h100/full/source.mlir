module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @sigmoid(%input, %output, %n) {kcert.stage = "sigmoid"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @sigmoid(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %one = arith.constant 1.0 : f32
    %minus_one = arith.constant -1.0 : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %negated = arith.mulf %x, %minus_one : f32
      %e = math.exp %negated {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %denominator = arith.addf %one, %e : f32
      %y = arith.divf %one, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
