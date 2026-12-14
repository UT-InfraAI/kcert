module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @gelu(%input, %output, %n) {kcert.stage = "gelu"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @gelu(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %half = arith.constant 0x3F000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %alpha = arith.constant 0x3F3504F3 : f32
    scf.for %i = %zero to %n step %one {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %z = arith.mulf %x, %alpha : f32
      %e = math.erf %z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h = arith.mulf %x, %half : f32
      %w = arith.addf %fone, %e : f32
      %y = arith.mulf %h, %w : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
