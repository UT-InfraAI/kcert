module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<2147483648xf32>, %output: memref<268435456xf32>, %channels: index) {
    func.call @avg_pool3d(%input, %output, %channels) {kcert.stage = "avg_pool3d"} : (memref<2147483648xf32>, memref<268435456xf32>, index) -> ()
    return
  }

  func.func @avg_pool3d(%input: memref<2147483648xf32>, %output: memref<268435456xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %depth = arith.constant 128 : index
    %height = arith.constant 128 : index
    %width = arith.constant 256 : index
    %outputs = arith.constant 524288 : index
    %output_hw = arith.constant 8192 : index
    %output_width = arith.constant 128 : index
    %window_hw = arith.constant 9 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 27 : index
    %stride_d = arith.constant 2 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %bias_d = arith.constant 127 : index
    %bias_h = arith.constant 127 : index
    %bias_w = arith.constant 255 : index
    %twice_depth = arith.constant 256 : index
    %twice_height = arith.constant 256 : index
    %twice_width = arith.constant 512 : index
    %input_hw = arith.constant 32768 : index
    %volume = arith.constant 4194304 : index
    %zero_float = arith.constant 0.0 : f32
    %divisor = arith.constant 27.0 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %volume : index
      %out_base = arith.muli %channel, %outputs : index
      scf.for %position = %zero to %outputs step %one {
        %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {
          %out_d = arith.divui %position, %output_hw : index
          %out_hw = arith.remui %position, %output_hw : index
          %out_h = arith.divui %out_hw, %output_width : index
          %out_w = arith.remui %out_hw, %output_width : index
          %lane_d = arith.divui %lane, %window_hw : index
          %lane_hw = arith.remui %lane, %window_hw : index
          %lane_h = arith.divui %lane_hw, %window_width : index
          %lane_w = arith.remui %lane_hw, %window_width : index
          %start_d = arith.muli %out_d, %stride_d : index
          %unbiased_d = arith.addi %start_d, %lane_d : index
          %biased_d = arith.addi %unbiased_d, %bias_d : index
          %safe_d = arith.remui %biased_d, %depth : index
          %start_h = arith.muli %out_h, %stride_h : index
          %unbiased_h = arith.addi %start_h, %lane_h : index
          %biased_h = arith.addi %unbiased_h, %bias_h : index
          %safe_h = arith.remui %biased_h, %height : index
          %start_w = arith.muli %out_w, %stride_w : index
          %unbiased_w = arith.addi %start_w, %lane_w : index
          %biased_w = arith.addi %unbiased_w, %bias_w : index
          %safe_w = arith.remui %biased_w, %width : index
          %safe_plane = arith.muli %safe_d, %input_hw : index
          %safe_row = arith.muli %safe_h, %width : index
          %safe_dh = arith.addi %safe_plane, %safe_row : index
          %safe_local = arith.addi %safe_dh, %safe_w : index
          %address = arith.addi %base, %safe_local : index
          %loaded = memref.load %input[%address] : memref<2147483648xf32>
          %low_d = arith.cmpi ult, %biased_d, %depth : index
          %high_d = arith.cmpi uge, %biased_d, %twice_depth : index
          %invalid_d = arith.ori %low_d, %high_d : i1
          %low_h = arith.cmpi ult, %biased_h, %height : index
          %high_h = arith.cmpi uge, %biased_h, %twice_height : index
          %invalid_h = arith.ori %low_h, %high_h : i1
          %low_w = arith.cmpi ult, %biased_w, %width : index
          %high_w = arith.cmpi uge, %biased_w, %twice_width : index
          %invalid_w = arith.ori %low_w, %high_w : i1
          %invalid_dh = arith.ori %invalid_d, %invalid_h : i1
          %invalid = arith.ori %invalid_dh, %invalid_w : i1
          %x = arith.select %invalid, %zero_float, %loaded : f32
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
