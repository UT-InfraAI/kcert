module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<536870912xf32>, %output: memref<534775808xf32>, %channels: index) {
    func.call @max_pool2d(%input, %output, %channels) {kcert.stage = "max_pool2d"} : (memref<536870912xf32>, memref<534775808xf32>, index) -> ()
    return
  }

  func.func @max_pool2d(%input: memref<536870912xf32>, %output: memref<534775808xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 512 : index
    %width = arith.constant 512 : index
    %outputs = arith.constant 261121 : index
    %output_width = arith.constant 511 : index
    %window_width = arith.constant 4 : index
    %window_count = arith.constant 16 : index
    %stride_h = arith.constant 1 : index
    %stride_w = arith.constant 1 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 511 : index
    %bias_w = arith.constant 511 : index
    %twice_height = arith.constant 1024 : index
    %twice_width = arith.constant 1024 : index
    %plane = arith.constant 262144 : index
    %padding = arith.constant 0xFF800000 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %plane : index
      %out_base = arith.muli %channel, %outputs : index
      scf.for %position = %zero to %outputs step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %padding) -> (f32) {
          %row = arith.divui %position, %output_width : index
          %column = arith.remui %position, %output_width : index
          %lane_row = arith.divui %lane, %window_width : index
          %lane_column = arith.remui %lane, %window_width : index
          %start_h = arith.muli %row, %stride_h : index
          %start_w = arith.muli %column, %stride_w : index
          %offset_h = arith.muli %lane_row, %dilation_h : index
          %offset_w = arith.muli %lane_column, %dilation_w : index
          %unbiased_h = arith.addi %start_h, %offset_h : index
          %unbiased_w = arith.addi %start_w, %offset_w : index
          %biased_h = arith.addi %unbiased_h, %bias_h : index
          %biased_w = arith.addi %unbiased_w, %bias_w : index
          %safe_h = arith.remui %biased_h, %height : index
          %safe_w = arith.remui %biased_w, %width : index
          %safe_row = arith.muli %safe_h, %width : index
          %safe_local = arith.addi %safe_row, %safe_w : index
          %address = arith.addi %base, %safe_local : index
          %loaded = memref.load %input[%address] : memref<536870912xf32>
          %top_pad = arith.cmpi ult, %biased_h, %height : index
          %bottom_pad = arith.cmpi uge, %biased_h, %twice_height : index
          %left_pad = arith.cmpi ult, %biased_w, %width : index
          %right_pad = arith.cmpi uge, %biased_w, %twice_width : index
          %invalid_h = arith.ori %top_pad, %bottom_pad : i1
          %invalid_w = arith.ori %left_pad, %right_pad : i1
          %invalid = arith.ori %invalid_h, %invalid_w : i1
          %x = arith.select %invalid, %padding, %loaded : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %x, %acc : f32
          %picked = arith.select %keep_acc, %acc, %x : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %x, %x : f32
          %next = arith.select %x_ordered, %retain_nan, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<534775808xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
