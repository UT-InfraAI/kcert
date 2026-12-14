module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<3456xf32>, %conv_bias: memref<16xf32>, %bias: memref<16xf32>, %out: memref<128xf32>, %rows: index, %batches: index) {
    %y = memref.alloc() : memref<110215168xf32>
    %m = memref.alloc() : memref<13776896xf32>
    %p = memref.alloc() : memref<63488xf32>
    %a = memref.alloc() : memref<2048xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<3456xf32>, memref<110215168xf32>, index) -> ()
    func.call @conv_pool(%y, %conv_bias, %m, %rows) {kcert.stage = "pool"} : (memref<110215168xf32>, memref<16xf32>, memref<13776896xf32>, index) -> ()
    func.call @pool_partial(%m, %p, %rows) {kcert.stage = "partial"} : (memref<13776896xf32>, memref<63488xf32>, index) -> ()
    func.call @pool_mean(%p, %bias, %a, %rows) {kcert.stage = "mean"} : (memref<63488xf32>, memref<16xf32>, memref<2048xf32>, index) -> ()
    func.call @channel_sum(%a, %out, %batches) {kcert.stage = "sum"} : (memref<2048xf32>, memref<128xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<67108864xf32>, %weight: memref<3456xf32>, %output: memref<110215168xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 53816 : index
    %terms = arith.constant 216 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 62 : index
    %out_w = arith.constant 62 : index
    %stride_d = arith.constant 4096 : index
    %stride_h = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
          %ic = arith.divui %t, %taps : index
          %tap = arith.remui %t, %taps : index
          %row = arith.muli %ic, %plane : index
          %kw = arith.remui %tap, %kernel_w : index
          %kw_rest = arith.divui %tap, %kernel_w : index
          %kh = arith.remui %kw_rest, %kernel_h : index
          %kd = arith.divui %kw_rest, %kernel_h : index
          %ow = arith.remui %position, %out_w : index
          %ow_rest = arith.divui %position, %out_w : index
          %oh = arith.remui %ow_rest, %out_h : index
          %od = arith.divui %ow_rest, %out_h : index
          %cd = arith.addi %od, %kd : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<3456xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<110215168xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pool(%input: memref<110215168xf32>, %conv_bias: memref<16xf32>, %output: memref<13776896xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 53816 : index
    %positions = arith.constant 6727 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 961 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 3844 : index
    %pooled_w = arith.constant 31 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 62 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %c_divisor = arith.constant 2.0 : f32
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_d = arith.divui %position, %pooled_h : index
          %out_rest_d = arith.remui %position, %pooled_h : index
          %lane_d = arith.divui %lane, %window_h : index
          %lane_rest_d = arith.remui %lane, %window_h : index
          %start_d = arith.muli %out_d, %step_d : index
          %in_d = arith.addi %start_d, %lane_d : index
          %out_h = arith.divui %out_rest_d, %pooled_w : index
          %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
          %lane_h = arith.divui %lane_rest_d, %window_w : index
          %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_d = arith.muli %in_d, %pitch_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_h = arith.addi %off_d, %off_h : index
          %sum_w = arith.addi %sum_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<110215168xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %pre1 = arith.divf %pre0, %c_divisor : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %pre1, %acc : f32
          %picked = arith.select %keep_acc, %acc, %pre1 : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %pre1, %pre1 : f32
          %next = arith.select %x_ordered, %retain_nan, %pre1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<13776896xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_partial(%input: memref<13776896xf32>, %output: memref<63488xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 31 : index
    %count = arith.constant 217 : index
    %pitch = arith.constant 31 : index
    %row_stride = arith.constant 6727 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<13776896xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<63488xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_mean(%input: memref<63488xf32>, %bias: memref<16xf32>, %output: memref<2048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 31 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 31 : index
    %channels = arith.constant 16 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 6727.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      scf.for %column = %zero to %columns step %one {
        %bias_value = memref.load %bias[%channel] : memref<16xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<63488xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %post0 = arith.addf %averaged, %bias_value : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %post0, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_sum(%input: memref<2048xf32>, %output: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 16 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 16 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<2048xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
