module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<9437184xf32>, %w: memref<1944xf32>, %conv_bias: memref<24xf32>, %out: memref<2764800xf32>, %rows: index, %rows_min: index, %batches: index) {
    %y = memref.alloc() : memref<60825600xf32>
    %m = memref.alloc() : memref<2764800xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<9437184xf32>, memref<1944xf32>, memref<60825600xf32>, index) -> ()
    func.call @conv_min(%y, %conv_bias, %m, %rows_min) {kcert.stage = "min"} : (memref<60825600xf32>, memref<24xf32>, memref<2764800xf32>, index) -> ()
    func.call @channel_softmax(%m, %out, %batches) {kcert.stage = "softmax"} : (memref<2764800xf32>, memref<2764800xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<9437184xf32>, %weight: memref<1944xf32>, %output: memref<60825600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 24576 : index
    %batch_stride = arith.constant 73728 : index
    %out_length = arith.constant 19800 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 30 : index
    %out_w = arith.constant 30 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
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
          %x = memref.load %input[%address] : memref<9437184xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1944xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<60825600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_min(%input: memref<60825600xf32>, %conv_bias: memref<24xf32>, %output: memref<2764800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 900 : index
    %count = arith.constant 22 : index
    %pitch = arith.constant 900 : index
    %row_stride = arith.constant 19800 : index
    %channels = arith.constant 24 : index
    %initial = arith.constant 0x7F800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      scf.for %column = %zero to %columns step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<24xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<60825600xf32>
          %pre0 = arith.addf %x, %conv_bias_value : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %acc, %pre0 : f32
          %picked = arith.select %keep_acc, %acc, %pre0 : f32
          %next = arith.select %acc_ordered, %picked, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<2764800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_softmax(%input: memref<2764800xf32>, %output: memref<2764800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 24 : index
    %columns = arith.constant 900 : index
    %row_stride = arith.constant 21600 : index
    %slot_0 = arith.constant 0 : index
    %slot_1 = arith.constant 900 : index
    %slot_2 = arith.constant 1800 : index
    %slot_3 = arith.constant 2700 : index
    %slot_4 = arith.constant 3600 : index
    %slot_5 = arith.constant 4500 : index
    %slot_6 = arith.constant 5400 : index
    %slot_7 = arith.constant 6300 : index
    %slot_8 = arith.constant 7200 : index
    %slot_9 = arith.constant 8100 : index
    %slot_10 = arith.constant 9000 : index
    %slot_11 = arith.constant 9900 : index
    %slot_12 = arith.constant 10800 : index
    %slot_13 = arith.constant 11700 : index
    %slot_14 = arith.constant 12600 : index
    %slot_15 = arith.constant 13500 : index
    %slot_16 = arith.constant 14400 : index
    %slot_17 = arith.constant 15300 : index
    %slot_18 = arith.constant 16200 : index
    %slot_19 = arith.constant 17100 : index
    %slot_20 = arith.constant 18000 : index
    %slot_21 = arith.constant 18900 : index
    %slot_22 = arith.constant 19800 : index
    %slot_23 = arith.constant 20700 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      scf.for %column = %zero to %columns step %one {
        %column_base = arith.addi %base, %column : index
        %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<2764800xf32>
          %greater = arith.cmpf ogt, %x, %running_max : f32
          %unordered = arith.cmpf uno, %x, %x : f32
          %ordered_max = arith.select %greater, %x, %running_max : f32
          %next_max = arith.select %unordered, %x, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<2764800xf32>
          %shifted = arith.subf %x, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %slot_base_0 = arith.addi %base, %slot_0 : index
        %index_0 = arith.addi %slot_base_0, %column : index
        %x_0 = memref.load %input[%index_0] : memref<2764800xf32>
        %shifted_0 = arith.subf %x_0, %maximum : f32
        %e_0 = math.exp %shifted_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_0 = arith.divf %e_0, %sum : f32
        memref.store %y_0, %output[%index_0] : memref<2764800xf32>
        %slot_base_1 = arith.addi %base, %slot_1 : index
        %index_1 = arith.addi %slot_base_1, %column : index
        %x_1 = memref.load %input[%index_1] : memref<2764800xf32>
        %shifted_1 = arith.subf %x_1, %maximum : f32
        %e_1 = math.exp %shifted_1 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_1 = arith.divf %e_1, %sum : f32
        memref.store %y_1, %output[%index_1] : memref<2764800xf32>
        %slot_base_2 = arith.addi %base, %slot_2 : index
        %index_2 = arith.addi %slot_base_2, %column : index
        %x_2 = memref.load %input[%index_2] : memref<2764800xf32>
        %shifted_2 = arith.subf %x_2, %maximum : f32
        %e_2 = math.exp %shifted_2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_2 = arith.divf %e_2, %sum : f32
        memref.store %y_2, %output[%index_2] : memref<2764800xf32>
        %slot_base_3 = arith.addi %base, %slot_3 : index
        %index_3 = arith.addi %slot_base_3, %column : index
        %x_3 = memref.load %input[%index_3] : memref<2764800xf32>
        %shifted_3 = arith.subf %x_3, %maximum : f32
        %e_3 = math.exp %shifted_3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_3 = arith.divf %e_3, %sum : f32
        memref.store %y_3, %output[%index_3] : memref<2764800xf32>
        %slot_base_4 = arith.addi %base, %slot_4 : index
        %index_4 = arith.addi %slot_base_4, %column : index
        %x_4 = memref.load %input[%index_4] : memref<2764800xf32>
        %shifted_4 = arith.subf %x_4, %maximum : f32
        %e_4 = math.exp %shifted_4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_4 = arith.divf %e_4, %sum : f32
        memref.store %y_4, %output[%index_4] : memref<2764800xf32>
        %slot_base_5 = arith.addi %base, %slot_5 : index
        %index_5 = arith.addi %slot_base_5, %column : index
        %x_5 = memref.load %input[%index_5] : memref<2764800xf32>
        %shifted_5 = arith.subf %x_5, %maximum : f32
        %e_5 = math.exp %shifted_5 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_5 = arith.divf %e_5, %sum : f32
        memref.store %y_5, %output[%index_5] : memref<2764800xf32>
        %slot_base_6 = arith.addi %base, %slot_6 : index
        %index_6 = arith.addi %slot_base_6, %column : index
        %x_6 = memref.load %input[%index_6] : memref<2764800xf32>
        %shifted_6 = arith.subf %x_6, %maximum : f32
        %e_6 = math.exp %shifted_6 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_6 = arith.divf %e_6, %sum : f32
        memref.store %y_6, %output[%index_6] : memref<2764800xf32>
        %slot_base_7 = arith.addi %base, %slot_7 : index
        %index_7 = arith.addi %slot_base_7, %column : index
        %x_7 = memref.load %input[%index_7] : memref<2764800xf32>
        %shifted_7 = arith.subf %x_7, %maximum : f32
        %e_7 = math.exp %shifted_7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_7 = arith.divf %e_7, %sum : f32
        memref.store %y_7, %output[%index_7] : memref<2764800xf32>
        %slot_base_8 = arith.addi %base, %slot_8 : index
        %index_8 = arith.addi %slot_base_8, %column : index
        %x_8 = memref.load %input[%index_8] : memref<2764800xf32>
        %shifted_8 = arith.subf %x_8, %maximum : f32
        %e_8 = math.exp %shifted_8 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_8 = arith.divf %e_8, %sum : f32
        memref.store %y_8, %output[%index_8] : memref<2764800xf32>
        %slot_base_9 = arith.addi %base, %slot_9 : index
        %index_9 = arith.addi %slot_base_9, %column : index
        %x_9 = memref.load %input[%index_9] : memref<2764800xf32>
        %shifted_9 = arith.subf %x_9, %maximum : f32
        %e_9 = math.exp %shifted_9 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_9 = arith.divf %e_9, %sum : f32
        memref.store %y_9, %output[%index_9] : memref<2764800xf32>
        %slot_base_10 = arith.addi %base, %slot_10 : index
        %index_10 = arith.addi %slot_base_10, %column : index
        %x_10 = memref.load %input[%index_10] : memref<2764800xf32>
        %shifted_10 = arith.subf %x_10, %maximum : f32
        %e_10 = math.exp %shifted_10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_10 = arith.divf %e_10, %sum : f32
        memref.store %y_10, %output[%index_10] : memref<2764800xf32>
        %slot_base_11 = arith.addi %base, %slot_11 : index
        %index_11 = arith.addi %slot_base_11, %column : index
        %x_11 = memref.load %input[%index_11] : memref<2764800xf32>
        %shifted_11 = arith.subf %x_11, %maximum : f32
        %e_11 = math.exp %shifted_11 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_11 = arith.divf %e_11, %sum : f32
        memref.store %y_11, %output[%index_11] : memref<2764800xf32>
        %slot_base_12 = arith.addi %base, %slot_12 : index
        %index_12 = arith.addi %slot_base_12, %column : index
        %x_12 = memref.load %input[%index_12] : memref<2764800xf32>
        %shifted_12 = arith.subf %x_12, %maximum : f32
        %e_12 = math.exp %shifted_12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_12 = arith.divf %e_12, %sum : f32
        memref.store %y_12, %output[%index_12] : memref<2764800xf32>
        %slot_base_13 = arith.addi %base, %slot_13 : index
        %index_13 = arith.addi %slot_base_13, %column : index
        %x_13 = memref.load %input[%index_13] : memref<2764800xf32>
        %shifted_13 = arith.subf %x_13, %maximum : f32
        %e_13 = math.exp %shifted_13 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_13 = arith.divf %e_13, %sum : f32
        memref.store %y_13, %output[%index_13] : memref<2764800xf32>
        %slot_base_14 = arith.addi %base, %slot_14 : index
        %index_14 = arith.addi %slot_base_14, %column : index
        %x_14 = memref.load %input[%index_14] : memref<2764800xf32>
        %shifted_14 = arith.subf %x_14, %maximum : f32
        %e_14 = math.exp %shifted_14 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_14 = arith.divf %e_14, %sum : f32
        memref.store %y_14, %output[%index_14] : memref<2764800xf32>
        %slot_base_15 = arith.addi %base, %slot_15 : index
        %index_15 = arith.addi %slot_base_15, %column : index
        %x_15 = memref.load %input[%index_15] : memref<2764800xf32>
        %shifted_15 = arith.subf %x_15, %maximum : f32
        %e_15 = math.exp %shifted_15 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_15 = arith.divf %e_15, %sum : f32
        memref.store %y_15, %output[%index_15] : memref<2764800xf32>
        %slot_base_16 = arith.addi %base, %slot_16 : index
        %index_16 = arith.addi %slot_base_16, %column : index
        %x_16 = memref.load %input[%index_16] : memref<2764800xf32>
        %shifted_16 = arith.subf %x_16, %maximum : f32
        %e_16 = math.exp %shifted_16 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_16 = arith.divf %e_16, %sum : f32
        memref.store %y_16, %output[%index_16] : memref<2764800xf32>
        %slot_base_17 = arith.addi %base, %slot_17 : index
        %index_17 = arith.addi %slot_base_17, %column : index
        %x_17 = memref.load %input[%index_17] : memref<2764800xf32>
        %shifted_17 = arith.subf %x_17, %maximum : f32
        %e_17 = math.exp %shifted_17 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_17 = arith.divf %e_17, %sum : f32
        memref.store %y_17, %output[%index_17] : memref<2764800xf32>
        %slot_base_18 = arith.addi %base, %slot_18 : index
        %index_18 = arith.addi %slot_base_18, %column : index
        %x_18 = memref.load %input[%index_18] : memref<2764800xf32>
        %shifted_18 = arith.subf %x_18, %maximum : f32
        %e_18 = math.exp %shifted_18 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_18 = arith.divf %e_18, %sum : f32
        memref.store %y_18, %output[%index_18] : memref<2764800xf32>
        %slot_base_19 = arith.addi %base, %slot_19 : index
        %index_19 = arith.addi %slot_base_19, %column : index
        %x_19 = memref.load %input[%index_19] : memref<2764800xf32>
        %shifted_19 = arith.subf %x_19, %maximum : f32
        %e_19 = math.exp %shifted_19 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_19 = arith.divf %e_19, %sum : f32
        memref.store %y_19, %output[%index_19] : memref<2764800xf32>
        %slot_base_20 = arith.addi %base, %slot_20 : index
        %index_20 = arith.addi %slot_base_20, %column : index
        %x_20 = memref.load %input[%index_20] : memref<2764800xf32>
        %shifted_20 = arith.subf %x_20, %maximum : f32
        %e_20 = math.exp %shifted_20 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_20 = arith.divf %e_20, %sum : f32
        memref.store %y_20, %output[%index_20] : memref<2764800xf32>
        %slot_base_21 = arith.addi %base, %slot_21 : index
        %index_21 = arith.addi %slot_base_21, %column : index
        %x_21 = memref.load %input[%index_21] : memref<2764800xf32>
        %shifted_21 = arith.subf %x_21, %maximum : f32
        %e_21 = math.exp %shifted_21 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_21 = arith.divf %e_21, %sum : f32
        memref.store %y_21, %output[%index_21] : memref<2764800xf32>
        %slot_base_22 = arith.addi %base, %slot_22 : index
        %index_22 = arith.addi %slot_base_22, %column : index
        %x_22 = memref.load %input[%index_22] : memref<2764800xf32>
        %shifted_22 = arith.subf %x_22, %maximum : f32
        %e_22 = math.exp %shifted_22 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_22 = arith.divf %e_22, %sum : f32
        memref.store %y_22, %output[%index_22] : memref<2764800xf32>
        %slot_base_23 = arith.addi %base, %slot_23 : index
        %index_23 = arith.addi %slot_base_23, %column : index
        %x_23 = memref.load %input[%index_23] : memref<2764800xf32>
        %shifted_23 = arith.subf %x_23, %maximum : f32
        %e_23 = math.exp %shifted_23 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y_23 = arith.divf %e_23, %sum : f32
        memref.store %y_23, %output[%index_23] : memref<2764800xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
