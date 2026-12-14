module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @softsign(%input, %output, %n) {kcert.stage = "softsign"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @softsign(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %lower = arith.constant 0 : index
    %step = arith.constant 1 : index
    %zero = arith.constant 0.0 : f32
    %one = arith.constant 1.0 : f32
    %minus_one = arith.constant -1.0 : f32
    scf.for %i = %lower to %n step %step {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %nonpositive = arith.cmpf ole, %x, %zero : f32
      %negated = arith.mulf %x, %minus_one : f32
      %magnitude = arith.select %nonpositive, %negated, %x : f32
      %denominator = arith.addf %one, %magnitude : f32
      %y = arith.divf %x, %denominator : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
