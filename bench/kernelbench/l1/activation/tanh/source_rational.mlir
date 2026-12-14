module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @tanh(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1.0 : f32
      %clamp = arith.constant 0x40FCF84F : f32
      %negative_clamp = arith.constant 0xC0FCF84F : f32
      %p_k0 = arith.constant 0x3BA059DD : f32
      %p_k1 = arith.constant 0x3A270DED : f32
      %p_k2 = arith.constant 0x3779434A : f32
      %p_k3 = arith.constant 0x335C0041 : f32
      %p_k4 = arith.constant 0xAEBD37FF : f32
      %p_k5 = arith.constant 0x2A61337E : f32
      %p_k6 = arith.constant 0xA59F25C0 : f32
      %q_k0 = arith.constant 0x3BA059DD : f32
      %q_k1 = arith.constant 0x3B14AA05 : f32
      %q_k2 = arith.constant 0x38F895D6 : f32
      %q_k3 = arith.constant 0x35A0D3D8 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %value = arith.mulf %x, %one : f32
        %above = arith.cmpf ogt, %value, %clamp : f32
        %upper = arith.select %above, %clamp, %value : f32
        %below = arith.cmpf ogt, %negative_clamp, %upper : f32
        %c = arith.select %below, %negative_clamp, %upper : f32
        %c2 = arith.mulf %c, %c : f32
        %p6 = arith.mulf %p_k6, %c2 : f32
        %p5 = arith.addf %p6, %p_k5 : f32
        %p4x = arith.mulf %p5, %c2 : f32
        %p4 = arith.addf %p4x, %p_k4 : f32
        %p3x = arith.mulf %p4, %c2 : f32
        %p3 = arith.addf %p3x, %p_k3 : f32
        %p2x = arith.mulf %p3, %c2 : f32
        %p2 = arith.addf %p2x, %p_k2 : f32
        %p1x = arith.mulf %p2, %c2 : f32
        %p1 = arith.addf %p1x, %p_k1 : f32
        %p0x = arith.mulf %p1, %c2 : f32
        %p0 = arith.addf %p0x, %p_k0 : f32
        %q3 = arith.mulf %q_k3, %c2 : f32
        %q2 = arith.addf %q3, %q_k2 : f32
        %q1x = arith.mulf %q2, %c2 : f32
        %q1 = arith.addf %q1x, %q_k1 : f32
        %q0x = arith.mulf %q1, %c2 : f32
        %q0 = arith.addf %q0x, %q_k0 : f32
        %ratio = arith.divf %p0, %q0 : f32
        %y = arith.mulf %c, %ratio : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
