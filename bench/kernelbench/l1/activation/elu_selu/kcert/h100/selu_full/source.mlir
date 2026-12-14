module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    func.call @selu(%input, %output, %n) {kcert.stage = "selu"} : (memref<1610612736xf32>, memref<1610612736xf32>, index) -> ()
    return
  }

  func.func @selu(%input: memref<1610612736xf32>, %output: memref<1610612736xf32>, %n: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0.0 : f32
    %fone = arith.constant 1.0 : f32
    %scale = arith.constant 0x3F867D5F : f32
    %negcoef = arith.constant 0x3FE10966 : f32
    scf.for %i = %zero to %n step %one {
      %x = memref.load %input[%i] : memref<1610612736xf32>
      %positive = arith.cmpf ogt, %x, %fzero : f32
      %ordered_nonpositive = arith.cmpf ole, %x, %fzero : f32
      %unordered = arith.cmpf uno, %x, %x : f32
      %nonpositive = arith.ori %ordered_nonpositive, %unordered : i1
      %e = scf.if %nonpositive -> (f32) {
        %exp = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
        scf.yield %exp : f32
      } else {
        scf.yield %x : f32
      }
      %expm1 = arith.subf %e, %fone : f32
      %negative = arith.mulf %expm1, %negcoef : f32
      %scaled = arith.mulf %x, %scale : f32
      %y = arith.select %positive, %scaled, %negative : f32
      memref.store %y, %output[%i] : memref<1610612736xf32>
    } {kcert.id = "elem"}
    return
  }
}
