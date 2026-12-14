module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @prelay(%w: memref<27648xf32>, %wp: memref<27648xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %two = arith.constant 2 : index
      %three = arith.constant 3 : index
      %nine = arith.constant 9 : index
      %taps = arith.constant 27 : index
      %in_channels = arith.constant 16 : index
      %out_channels = arith.constant 64 : index
      scf.for %i = %zero to %count step %one {
        %tap = arith.remui %i, %taps : index
        %rest = arith.divui %i, %taps : index
        %ic = arith.remui %rest, %in_channels : index
        %oc = arith.divui %rest, %in_channels : index
        %kd = arith.divui %tap, %nine : index
        %hw = arith.remui %tap, %nine : index
        %a = arith.divui %hw, %three : index
        %c = arith.remui %hw, %three : index
        %a2 = arith.muli %a, %two : index
        %a22 = arith.addi %a2, %two : index
        %kh = arith.remui %a22, %three : index
        %c2 = arith.muli %c, %two : index
        %c22 = arith.addi %c2, %two : index
        %kw = arith.remui %c22, %three : index
        %row0 = arith.muli %ic, %out_channels : index
        %row = arith.addi %row0, %oc : index
        %base = arith.muli %row, %taps : index
        %kd9 = arith.muli %kd, %nine : index
        %kh3 = arith.muli %kh, %three : index
        %kdh = arith.addi %kd9, %kh3 : index
        %kdhw = arith.addi %kdh, %kw : index
        %index = arith.addi %base, %kdhw : index
        %wv = memref.load %w[%index] : memref<27648xf32>
        memref.store %wv, %wp[%i] : memref<27648xf32>
      }
      gpu.return
    }
  }
}
