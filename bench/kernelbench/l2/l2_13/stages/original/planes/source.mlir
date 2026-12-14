module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @depth_planes(%total: memref<4194304xf32>, %x: memref<134217728xf32>, %planes: memref<12979200xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %two = arith.constant 2 : index
      %three = arith.constant 3 : index
      %padded_plane = arith.constant 16900 : index
      %padded_width = arith.constant 130 : index
      %height = arith.constant 128 : index
      %width = arith.constant 128 : index
      %height_less = arith.constant 127 : index
      %width_less = arith.constant 127 : index
      %plane = arith.constant 16384 : index
      %depth_stride = arith.constant 524288 : index
      %last = arith.constant 507904 : index
      %fzero = arith.constant 0.0 : f32
      scf.for %i = %zero to %count step %one {
        %pcol = arith.remui %i, %padded_plane : index
        %q = arith.divui %i, %padded_plane : index
        %hp = arith.divui %pcol, %padded_width : index
        %wp = arith.remui %pcol, %padded_width : index
        %hs = arith.addi %hp, %height_less : index
        %h = arith.remui %hs, %height : index
        %ws = arith.addi %wp, %width_less : index
        %w = arith.remui %ws, %width : index
        %h_low = arith.cmpi uge, %hp, %one : index
        %h_high = arith.cmpi ule, %hp, %height : index
        %w_low = arith.cmpi uge, %wp, %one : index
        %w_high = arith.cmpi ule, %wp, %width : index
        %in_h = arith.andi %h_low, %h_high : i1
        %in_w = arith.andi %w_low, %w_high : i1
        %inside = arith.andi %in_h, %in_w : i1
        %k = arith.remui %q, %three : index
        %row = arith.divui %q, %three : index
        %hrow = arith.muli %h, %width : index
        %col = arith.addi %hrow, %w : index
        %tbase = arith.muli %row, %plane : index
        %tindex = arith.addi %tbase, %col : index
        %t = memref.load %total[%tindex] : memref<4194304xf32>
        %half = arith.divui %k, %two : index
        %edge = arith.muli %half, %last : index
        %xbase = arith.muli %row, %depth_stride : index
        %xrow = arith.addi %xbase, %edge : index
        %xindex = arith.addi %xrow, %col : index
        %e = memref.load %x[%xindex] : memref<134217728xf32>
        %d = arith.subf %t, %e : f32
        %middle = arith.cmpi eq, %k, %one : index
        %sum = arith.select %middle, %t, %d : f32
        %v = arith.select %inside, %sum, %fzero : f32
        memref.store %v, %planes[%i] : memref<12979200xf32>
      }
      gpu.return
    }
  }
}
