module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @new_gelu(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1.0 : f32
      %two = arith.constant 2.0 : f32
      %minus_two = arith.constant -2.0 : f32
      %half = arith.constant 0.5 : f32
      %cubic = arith.constant 0x3D372713 : f32
      %scale = arith.constant 0x3F4C422A : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %square = arith.mulf %x, %x : f32
        %cube = arith.mulf %square, %x : f32
        %scaled_cube = arith.mulf %cube, %cubic : f32
        %inner = arith.addf %x, %scaled_cube : f32
        %z = arith.mulf %inner, %scale : f32
        %w = arith.mulf %z, %minus_two : f32
        %e = math.exp %w {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %denominator = arith.addf %e, %one : f32
        %complement = arith.divf %two, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %half_x = arith.mulf %x, %half : f32
        %y = arith.mulf %half_x, %complement : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
