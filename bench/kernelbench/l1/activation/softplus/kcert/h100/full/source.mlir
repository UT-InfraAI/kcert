module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @softplus(%input, %output, %n) {kcert.stage = "softplus"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @softplus(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %threshold = arith.constant 2.000000e+01 : f32
    %limit = arith.constant 3.125000e-02 : f32
    %unit = arith.constant 1.000000e+00 : f32
    %minus_half = arith.constant -5.000000e-01 : f32
    %third = arith.constant 0.333333343 : f32
    scf.for %i = %zero to %n step %one {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %large = arith.cmpf ogt, %x, %threshold : f32
      %e = math.exp %x {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %d = arith.addf %unit, %e : f32
      %l = math.log %d {kcert.arithmetic = "fp32-log-hw/v1"} : f32
      %q1 = arith.mulf %e, %third : f32
      %q2 = arith.addf %q1, %minus_half : f32
      %q3 = arith.mulf %e, %q2 : f32
      %q4 = arith.addf %unit, %q3 : f32
      %s = arith.mulf %e, %q4 : f32
      %moderate = arith.cmpf ogt, %e, %limit : f32
      %z = arith.select %moderate, %l, %s : f32
      %y = arith.select %large, %x, %z : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
