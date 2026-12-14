module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1879048192xf32>, %output: memref<1879048192xf32>, %batches: index) {
    func.call @rmsnorm(%input, %output, %batches) {kcert.stage = "rmsnorm"} : (memref<1879048192xf32>, memref<1879048192xf32>, index) -> ()
    return
  }

  func.func @rmsnorm(%input: memref<1879048192xf32>, %output: memref<1879048192xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %features = arith.constant 64 : index
    %columns = arith.constant 262144 : index
    %batch_pitch = arith.constant 16777216 : index
    %initial = arith.constant 0.0 : f32
    %count = arith.constant 0x42800000 : f32
    %eps = arith.constant 0x3727C5AC : f32
    %feature_offset_1 = arith.constant 262144 : index
    %feature_offset_2 = arith.constant 524288 : index
    %feature_offset_3 = arith.constant 786432 : index
    %feature_offset_4 = arith.constant 1048576 : index
    %feature_offset_5 = arith.constant 1310720 : index
    %feature_offset_6 = arith.constant 1572864 : index
    %feature_offset_7 = arith.constant 1835008 : index
    %feature_offset_8 = arith.constant 2097152 : index
    %feature_offset_9 = arith.constant 2359296 : index
    %feature_offset_10 = arith.constant 2621440 : index
    %feature_offset_11 = arith.constant 2883584 : index
    %feature_offset_12 = arith.constant 3145728 : index
    %feature_offset_13 = arith.constant 3407872 : index
    %feature_offset_14 = arith.constant 3670016 : index
    %feature_offset_15 = arith.constant 3932160 : index
    %feature_offset_16 = arith.constant 4194304 : index
    %feature_offset_17 = arith.constant 4456448 : index
    %feature_offset_18 = arith.constant 4718592 : index
    %feature_offset_19 = arith.constant 4980736 : index
    %feature_offset_20 = arith.constant 5242880 : index
    %feature_offset_21 = arith.constant 5505024 : index
    %feature_offset_22 = arith.constant 5767168 : index
    %feature_offset_23 = arith.constant 6029312 : index
    %feature_offset_24 = arith.constant 6291456 : index
    %feature_offset_25 = arith.constant 6553600 : index
    %feature_offset_26 = arith.constant 6815744 : index
    %feature_offset_27 = arith.constant 7077888 : index
    %feature_offset_28 = arith.constant 7340032 : index
    %feature_offset_29 = arith.constant 7602176 : index
    %feature_offset_30 = arith.constant 7864320 : index
    %feature_offset_31 = arith.constant 8126464 : index
    %feature_offset_32 = arith.constant 8388608 : index
    %feature_offset_33 = arith.constant 8650752 : index
    %feature_offset_34 = arith.constant 8912896 : index
    %feature_offset_35 = arith.constant 9175040 : index
    %feature_offset_36 = arith.constant 9437184 : index
    %feature_offset_37 = arith.constant 9699328 : index
    %feature_offset_38 = arith.constant 9961472 : index
    %feature_offset_39 = arith.constant 10223616 : index
    %feature_offset_40 = arith.constant 10485760 : index
    %feature_offset_41 = arith.constant 10747904 : index
    %feature_offset_42 = arith.constant 11010048 : index
    %feature_offset_43 = arith.constant 11272192 : index
    %feature_offset_44 = arith.constant 11534336 : index
    %feature_offset_45 = arith.constant 11796480 : index
    %feature_offset_46 = arith.constant 12058624 : index
    %feature_offset_47 = arith.constant 12320768 : index
    %feature_offset_48 = arith.constant 12582912 : index
    %feature_offset_49 = arith.constant 12845056 : index
    %feature_offset_50 = arith.constant 13107200 : index
    %feature_offset_51 = arith.constant 13369344 : index
    %feature_offset_52 = arith.constant 13631488 : index
    %feature_offset_53 = arith.constant 13893632 : index
    %feature_offset_54 = arith.constant 14155776 : index
    %feature_offset_55 = arith.constant 14417920 : index
    %feature_offset_56 = arith.constant 14680064 : index
    %feature_offset_57 = arith.constant 14942208 : index
    %feature_offset_58 = arith.constant 15204352 : index
    %feature_offset_59 = arith.constant 15466496 : index
    %feature_offset_60 = arith.constant 15728640 : index
    %feature_offset_61 = arith.constant 15990784 : index
    %feature_offset_62 = arith.constant 16252928 : index
    %feature_offset_63 = arith.constant 16515072 : index
    scf.for %batch = %zero to %batches step %one {
      %base = arith.muli %batch, %batch_pitch : index
      scf.for %column = %zero to %columns step %one {
        %total = scf.for %feature = %zero to %features step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %feature, %columns : index
          %feature_base = arith.addi %base, %offset : index
          %index = arith.addi %feature_base, %column : index
          %x = memref.load %input[%index] : memref<1879048192xf32>
          %square = arith.mulf %x, %x : f32
          %next = arith.addf %acc, %square : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %total, %count : f32
        %shifted = arith.addf %mean, %eps : f32
        %rms = math.sqrt %shifted : f32
        %index_0 = arith.addi %base, %column : index
        %value_0 = memref.load %input[%index_0] : memref<1879048192xf32>
        %normalized_0 = arith.divf %value_0, %rms : f32
        memref.store %normalized_0, %output[%index_0] : memref<1879048192xf32>
        %feature_base_1 = arith.addi %base, %feature_offset_1 : index
        %index_1 = arith.addi %feature_base_1, %column : index
        %value_1 = memref.load %input[%index_1] : memref<1879048192xf32>
        %normalized_1 = arith.divf %value_1, %rms : f32
        memref.store %normalized_1, %output[%index_1] : memref<1879048192xf32>
        %feature_base_2 = arith.addi %base, %feature_offset_2 : index
        %index_2 = arith.addi %feature_base_2, %column : index
        %value_2 = memref.load %input[%index_2] : memref<1879048192xf32>
        %normalized_2 = arith.divf %value_2, %rms : f32
        memref.store %normalized_2, %output[%index_2] : memref<1879048192xf32>
        %feature_base_3 = arith.addi %base, %feature_offset_3 : index
        %index_3 = arith.addi %feature_base_3, %column : index
        %value_3 = memref.load %input[%index_3] : memref<1879048192xf32>
        %normalized_3 = arith.divf %value_3, %rms : f32
        memref.store %normalized_3, %output[%index_3] : memref<1879048192xf32>
        %feature_base_4 = arith.addi %base, %feature_offset_4 : index
        %index_4 = arith.addi %feature_base_4, %column : index
        %value_4 = memref.load %input[%index_4] : memref<1879048192xf32>
        %normalized_4 = arith.divf %value_4, %rms : f32
        memref.store %normalized_4, %output[%index_4] : memref<1879048192xf32>
        %feature_base_5 = arith.addi %base, %feature_offset_5 : index
        %index_5 = arith.addi %feature_base_5, %column : index
        %value_5 = memref.load %input[%index_5] : memref<1879048192xf32>
        %normalized_5 = arith.divf %value_5, %rms : f32
        memref.store %normalized_5, %output[%index_5] : memref<1879048192xf32>
        %feature_base_6 = arith.addi %base, %feature_offset_6 : index
        %index_6 = arith.addi %feature_base_6, %column : index
        %value_6 = memref.load %input[%index_6] : memref<1879048192xf32>
        %normalized_6 = arith.divf %value_6, %rms : f32
        memref.store %normalized_6, %output[%index_6] : memref<1879048192xf32>
        %feature_base_7 = arith.addi %base, %feature_offset_7 : index
        %index_7 = arith.addi %feature_base_7, %column : index
        %value_7 = memref.load %input[%index_7] : memref<1879048192xf32>
        %normalized_7 = arith.divf %value_7, %rms : f32
        memref.store %normalized_7, %output[%index_7] : memref<1879048192xf32>
        %feature_base_8 = arith.addi %base, %feature_offset_8 : index
        %index_8 = arith.addi %feature_base_8, %column : index
        %value_8 = memref.load %input[%index_8] : memref<1879048192xf32>
        %normalized_8 = arith.divf %value_8, %rms : f32
        memref.store %normalized_8, %output[%index_8] : memref<1879048192xf32>
        %feature_base_9 = arith.addi %base, %feature_offset_9 : index
        %index_9 = arith.addi %feature_base_9, %column : index
        %value_9 = memref.load %input[%index_9] : memref<1879048192xf32>
        %normalized_9 = arith.divf %value_9, %rms : f32
        memref.store %normalized_9, %output[%index_9] : memref<1879048192xf32>
        %feature_base_10 = arith.addi %base, %feature_offset_10 : index
        %index_10 = arith.addi %feature_base_10, %column : index
        %value_10 = memref.load %input[%index_10] : memref<1879048192xf32>
        %normalized_10 = arith.divf %value_10, %rms : f32
        memref.store %normalized_10, %output[%index_10] : memref<1879048192xf32>
        %feature_base_11 = arith.addi %base, %feature_offset_11 : index
        %index_11 = arith.addi %feature_base_11, %column : index
        %value_11 = memref.load %input[%index_11] : memref<1879048192xf32>
        %normalized_11 = arith.divf %value_11, %rms : f32
        memref.store %normalized_11, %output[%index_11] : memref<1879048192xf32>
        %feature_base_12 = arith.addi %base, %feature_offset_12 : index
        %index_12 = arith.addi %feature_base_12, %column : index
        %value_12 = memref.load %input[%index_12] : memref<1879048192xf32>
        %normalized_12 = arith.divf %value_12, %rms : f32
        memref.store %normalized_12, %output[%index_12] : memref<1879048192xf32>
        %feature_base_13 = arith.addi %base, %feature_offset_13 : index
        %index_13 = arith.addi %feature_base_13, %column : index
        %value_13 = memref.load %input[%index_13] : memref<1879048192xf32>
        %normalized_13 = arith.divf %value_13, %rms : f32
        memref.store %normalized_13, %output[%index_13] : memref<1879048192xf32>
        %feature_base_14 = arith.addi %base, %feature_offset_14 : index
        %index_14 = arith.addi %feature_base_14, %column : index
        %value_14 = memref.load %input[%index_14] : memref<1879048192xf32>
        %normalized_14 = arith.divf %value_14, %rms : f32
        memref.store %normalized_14, %output[%index_14] : memref<1879048192xf32>
        %feature_base_15 = arith.addi %base, %feature_offset_15 : index
        %index_15 = arith.addi %feature_base_15, %column : index
        %value_15 = memref.load %input[%index_15] : memref<1879048192xf32>
        %normalized_15 = arith.divf %value_15, %rms : f32
        memref.store %normalized_15, %output[%index_15] : memref<1879048192xf32>
        %feature_base_16 = arith.addi %base, %feature_offset_16 : index
        %index_16 = arith.addi %feature_base_16, %column : index
        %value_16 = memref.load %input[%index_16] : memref<1879048192xf32>
        %normalized_16 = arith.divf %value_16, %rms : f32
        memref.store %normalized_16, %output[%index_16] : memref<1879048192xf32>
        %feature_base_17 = arith.addi %base, %feature_offset_17 : index
        %index_17 = arith.addi %feature_base_17, %column : index
        %value_17 = memref.load %input[%index_17] : memref<1879048192xf32>
        %normalized_17 = arith.divf %value_17, %rms : f32
        memref.store %normalized_17, %output[%index_17] : memref<1879048192xf32>
        %feature_base_18 = arith.addi %base, %feature_offset_18 : index
        %index_18 = arith.addi %feature_base_18, %column : index
        %value_18 = memref.load %input[%index_18] : memref<1879048192xf32>
        %normalized_18 = arith.divf %value_18, %rms : f32
        memref.store %normalized_18, %output[%index_18] : memref<1879048192xf32>
        %feature_base_19 = arith.addi %base, %feature_offset_19 : index
        %index_19 = arith.addi %feature_base_19, %column : index
        %value_19 = memref.load %input[%index_19] : memref<1879048192xf32>
        %normalized_19 = arith.divf %value_19, %rms : f32
        memref.store %normalized_19, %output[%index_19] : memref<1879048192xf32>
        %feature_base_20 = arith.addi %base, %feature_offset_20 : index
        %index_20 = arith.addi %feature_base_20, %column : index
        %value_20 = memref.load %input[%index_20] : memref<1879048192xf32>
        %normalized_20 = arith.divf %value_20, %rms : f32
        memref.store %normalized_20, %output[%index_20] : memref<1879048192xf32>
        %feature_base_21 = arith.addi %base, %feature_offset_21 : index
        %index_21 = arith.addi %feature_base_21, %column : index
        %value_21 = memref.load %input[%index_21] : memref<1879048192xf32>
        %normalized_21 = arith.divf %value_21, %rms : f32
        memref.store %normalized_21, %output[%index_21] : memref<1879048192xf32>
        %feature_base_22 = arith.addi %base, %feature_offset_22 : index
        %index_22 = arith.addi %feature_base_22, %column : index
        %value_22 = memref.load %input[%index_22] : memref<1879048192xf32>
        %normalized_22 = arith.divf %value_22, %rms : f32
        memref.store %normalized_22, %output[%index_22] : memref<1879048192xf32>
        %feature_base_23 = arith.addi %base, %feature_offset_23 : index
        %index_23 = arith.addi %feature_base_23, %column : index
        %value_23 = memref.load %input[%index_23] : memref<1879048192xf32>
        %normalized_23 = arith.divf %value_23, %rms : f32
        memref.store %normalized_23, %output[%index_23] : memref<1879048192xf32>
        %feature_base_24 = arith.addi %base, %feature_offset_24 : index
        %index_24 = arith.addi %feature_base_24, %column : index
        %value_24 = memref.load %input[%index_24] : memref<1879048192xf32>
        %normalized_24 = arith.divf %value_24, %rms : f32
        memref.store %normalized_24, %output[%index_24] : memref<1879048192xf32>
        %feature_base_25 = arith.addi %base, %feature_offset_25 : index
        %index_25 = arith.addi %feature_base_25, %column : index
        %value_25 = memref.load %input[%index_25] : memref<1879048192xf32>
        %normalized_25 = arith.divf %value_25, %rms : f32
        memref.store %normalized_25, %output[%index_25] : memref<1879048192xf32>
        %feature_base_26 = arith.addi %base, %feature_offset_26 : index
        %index_26 = arith.addi %feature_base_26, %column : index
        %value_26 = memref.load %input[%index_26] : memref<1879048192xf32>
        %normalized_26 = arith.divf %value_26, %rms : f32
        memref.store %normalized_26, %output[%index_26] : memref<1879048192xf32>
        %feature_base_27 = arith.addi %base, %feature_offset_27 : index
        %index_27 = arith.addi %feature_base_27, %column : index
        %value_27 = memref.load %input[%index_27] : memref<1879048192xf32>
        %normalized_27 = arith.divf %value_27, %rms : f32
        memref.store %normalized_27, %output[%index_27] : memref<1879048192xf32>
        %feature_base_28 = arith.addi %base, %feature_offset_28 : index
        %index_28 = arith.addi %feature_base_28, %column : index
        %value_28 = memref.load %input[%index_28] : memref<1879048192xf32>
        %normalized_28 = arith.divf %value_28, %rms : f32
        memref.store %normalized_28, %output[%index_28] : memref<1879048192xf32>
        %feature_base_29 = arith.addi %base, %feature_offset_29 : index
        %index_29 = arith.addi %feature_base_29, %column : index
        %value_29 = memref.load %input[%index_29] : memref<1879048192xf32>
        %normalized_29 = arith.divf %value_29, %rms : f32
        memref.store %normalized_29, %output[%index_29] : memref<1879048192xf32>
        %feature_base_30 = arith.addi %base, %feature_offset_30 : index
        %index_30 = arith.addi %feature_base_30, %column : index
        %value_30 = memref.load %input[%index_30] : memref<1879048192xf32>
        %normalized_30 = arith.divf %value_30, %rms : f32
        memref.store %normalized_30, %output[%index_30] : memref<1879048192xf32>
        %feature_base_31 = arith.addi %base, %feature_offset_31 : index
        %index_31 = arith.addi %feature_base_31, %column : index
        %value_31 = memref.load %input[%index_31] : memref<1879048192xf32>
        %normalized_31 = arith.divf %value_31, %rms : f32
        memref.store %normalized_31, %output[%index_31] : memref<1879048192xf32>
        %feature_base_32 = arith.addi %base, %feature_offset_32 : index
        %index_32 = arith.addi %feature_base_32, %column : index
        %value_32 = memref.load %input[%index_32] : memref<1879048192xf32>
        %normalized_32 = arith.divf %value_32, %rms : f32
        memref.store %normalized_32, %output[%index_32] : memref<1879048192xf32>
        %feature_base_33 = arith.addi %base, %feature_offset_33 : index
        %index_33 = arith.addi %feature_base_33, %column : index
        %value_33 = memref.load %input[%index_33] : memref<1879048192xf32>
        %normalized_33 = arith.divf %value_33, %rms : f32
        memref.store %normalized_33, %output[%index_33] : memref<1879048192xf32>
        %feature_base_34 = arith.addi %base, %feature_offset_34 : index
        %index_34 = arith.addi %feature_base_34, %column : index
        %value_34 = memref.load %input[%index_34] : memref<1879048192xf32>
        %normalized_34 = arith.divf %value_34, %rms : f32
        memref.store %normalized_34, %output[%index_34] : memref<1879048192xf32>
        %feature_base_35 = arith.addi %base, %feature_offset_35 : index
        %index_35 = arith.addi %feature_base_35, %column : index
        %value_35 = memref.load %input[%index_35] : memref<1879048192xf32>
        %normalized_35 = arith.divf %value_35, %rms : f32
        memref.store %normalized_35, %output[%index_35] : memref<1879048192xf32>
        %feature_base_36 = arith.addi %base, %feature_offset_36 : index
        %index_36 = arith.addi %feature_base_36, %column : index
        %value_36 = memref.load %input[%index_36] : memref<1879048192xf32>
        %normalized_36 = arith.divf %value_36, %rms : f32
        memref.store %normalized_36, %output[%index_36] : memref<1879048192xf32>
        %feature_base_37 = arith.addi %base, %feature_offset_37 : index
        %index_37 = arith.addi %feature_base_37, %column : index
        %value_37 = memref.load %input[%index_37] : memref<1879048192xf32>
        %normalized_37 = arith.divf %value_37, %rms : f32
        memref.store %normalized_37, %output[%index_37] : memref<1879048192xf32>
        %feature_base_38 = arith.addi %base, %feature_offset_38 : index
        %index_38 = arith.addi %feature_base_38, %column : index
        %value_38 = memref.load %input[%index_38] : memref<1879048192xf32>
        %normalized_38 = arith.divf %value_38, %rms : f32
        memref.store %normalized_38, %output[%index_38] : memref<1879048192xf32>
        %feature_base_39 = arith.addi %base, %feature_offset_39 : index
        %index_39 = arith.addi %feature_base_39, %column : index
        %value_39 = memref.load %input[%index_39] : memref<1879048192xf32>
        %normalized_39 = arith.divf %value_39, %rms : f32
        memref.store %normalized_39, %output[%index_39] : memref<1879048192xf32>
        %feature_base_40 = arith.addi %base, %feature_offset_40 : index
        %index_40 = arith.addi %feature_base_40, %column : index
        %value_40 = memref.load %input[%index_40] : memref<1879048192xf32>
        %normalized_40 = arith.divf %value_40, %rms : f32
        memref.store %normalized_40, %output[%index_40] : memref<1879048192xf32>
        %feature_base_41 = arith.addi %base, %feature_offset_41 : index
        %index_41 = arith.addi %feature_base_41, %column : index
        %value_41 = memref.load %input[%index_41] : memref<1879048192xf32>
        %normalized_41 = arith.divf %value_41, %rms : f32
        memref.store %normalized_41, %output[%index_41] : memref<1879048192xf32>
        %feature_base_42 = arith.addi %base, %feature_offset_42 : index
        %index_42 = arith.addi %feature_base_42, %column : index
        %value_42 = memref.load %input[%index_42] : memref<1879048192xf32>
        %normalized_42 = arith.divf %value_42, %rms : f32
        memref.store %normalized_42, %output[%index_42] : memref<1879048192xf32>
        %feature_base_43 = arith.addi %base, %feature_offset_43 : index
        %index_43 = arith.addi %feature_base_43, %column : index
        %value_43 = memref.load %input[%index_43] : memref<1879048192xf32>
        %normalized_43 = arith.divf %value_43, %rms : f32
        memref.store %normalized_43, %output[%index_43] : memref<1879048192xf32>
        %feature_base_44 = arith.addi %base, %feature_offset_44 : index
        %index_44 = arith.addi %feature_base_44, %column : index
        %value_44 = memref.load %input[%index_44] : memref<1879048192xf32>
        %normalized_44 = arith.divf %value_44, %rms : f32
        memref.store %normalized_44, %output[%index_44] : memref<1879048192xf32>
        %feature_base_45 = arith.addi %base, %feature_offset_45 : index
        %index_45 = arith.addi %feature_base_45, %column : index
        %value_45 = memref.load %input[%index_45] : memref<1879048192xf32>
        %normalized_45 = arith.divf %value_45, %rms : f32
        memref.store %normalized_45, %output[%index_45] : memref<1879048192xf32>
        %feature_base_46 = arith.addi %base, %feature_offset_46 : index
        %index_46 = arith.addi %feature_base_46, %column : index
        %value_46 = memref.load %input[%index_46] : memref<1879048192xf32>
        %normalized_46 = arith.divf %value_46, %rms : f32
        memref.store %normalized_46, %output[%index_46] : memref<1879048192xf32>
        %feature_base_47 = arith.addi %base, %feature_offset_47 : index
        %index_47 = arith.addi %feature_base_47, %column : index
        %value_47 = memref.load %input[%index_47] : memref<1879048192xf32>
        %normalized_47 = arith.divf %value_47, %rms : f32
        memref.store %normalized_47, %output[%index_47] : memref<1879048192xf32>
        %feature_base_48 = arith.addi %base, %feature_offset_48 : index
        %index_48 = arith.addi %feature_base_48, %column : index
        %value_48 = memref.load %input[%index_48] : memref<1879048192xf32>
        %normalized_48 = arith.divf %value_48, %rms : f32
        memref.store %normalized_48, %output[%index_48] : memref<1879048192xf32>
        %feature_base_49 = arith.addi %base, %feature_offset_49 : index
        %index_49 = arith.addi %feature_base_49, %column : index
        %value_49 = memref.load %input[%index_49] : memref<1879048192xf32>
        %normalized_49 = arith.divf %value_49, %rms : f32
        memref.store %normalized_49, %output[%index_49] : memref<1879048192xf32>
        %feature_base_50 = arith.addi %base, %feature_offset_50 : index
        %index_50 = arith.addi %feature_base_50, %column : index
        %value_50 = memref.load %input[%index_50] : memref<1879048192xf32>
        %normalized_50 = arith.divf %value_50, %rms : f32
        memref.store %normalized_50, %output[%index_50] : memref<1879048192xf32>
        %feature_base_51 = arith.addi %base, %feature_offset_51 : index
        %index_51 = arith.addi %feature_base_51, %column : index
        %value_51 = memref.load %input[%index_51] : memref<1879048192xf32>
        %normalized_51 = arith.divf %value_51, %rms : f32
        memref.store %normalized_51, %output[%index_51] : memref<1879048192xf32>
        %feature_base_52 = arith.addi %base, %feature_offset_52 : index
        %index_52 = arith.addi %feature_base_52, %column : index
        %value_52 = memref.load %input[%index_52] : memref<1879048192xf32>
        %normalized_52 = arith.divf %value_52, %rms : f32
        memref.store %normalized_52, %output[%index_52] : memref<1879048192xf32>
        %feature_base_53 = arith.addi %base, %feature_offset_53 : index
        %index_53 = arith.addi %feature_base_53, %column : index
        %value_53 = memref.load %input[%index_53] : memref<1879048192xf32>
        %normalized_53 = arith.divf %value_53, %rms : f32
        memref.store %normalized_53, %output[%index_53] : memref<1879048192xf32>
        %feature_base_54 = arith.addi %base, %feature_offset_54 : index
        %index_54 = arith.addi %feature_base_54, %column : index
        %value_54 = memref.load %input[%index_54] : memref<1879048192xf32>
        %normalized_54 = arith.divf %value_54, %rms : f32
        memref.store %normalized_54, %output[%index_54] : memref<1879048192xf32>
        %feature_base_55 = arith.addi %base, %feature_offset_55 : index
        %index_55 = arith.addi %feature_base_55, %column : index
        %value_55 = memref.load %input[%index_55] : memref<1879048192xf32>
        %normalized_55 = arith.divf %value_55, %rms : f32
        memref.store %normalized_55, %output[%index_55] : memref<1879048192xf32>
        %feature_base_56 = arith.addi %base, %feature_offset_56 : index
        %index_56 = arith.addi %feature_base_56, %column : index
        %value_56 = memref.load %input[%index_56] : memref<1879048192xf32>
        %normalized_56 = arith.divf %value_56, %rms : f32
        memref.store %normalized_56, %output[%index_56] : memref<1879048192xf32>
        %feature_base_57 = arith.addi %base, %feature_offset_57 : index
        %index_57 = arith.addi %feature_base_57, %column : index
        %value_57 = memref.load %input[%index_57] : memref<1879048192xf32>
        %normalized_57 = arith.divf %value_57, %rms : f32
        memref.store %normalized_57, %output[%index_57] : memref<1879048192xf32>
        %feature_base_58 = arith.addi %base, %feature_offset_58 : index
        %index_58 = arith.addi %feature_base_58, %column : index
        %value_58 = memref.load %input[%index_58] : memref<1879048192xf32>
        %normalized_58 = arith.divf %value_58, %rms : f32
        memref.store %normalized_58, %output[%index_58] : memref<1879048192xf32>
        %feature_base_59 = arith.addi %base, %feature_offset_59 : index
        %index_59 = arith.addi %feature_base_59, %column : index
        %value_59 = memref.load %input[%index_59] : memref<1879048192xf32>
        %normalized_59 = arith.divf %value_59, %rms : f32
        memref.store %normalized_59, %output[%index_59] : memref<1879048192xf32>
        %feature_base_60 = arith.addi %base, %feature_offset_60 : index
        %index_60 = arith.addi %feature_base_60, %column : index
        %value_60 = memref.load %input[%index_60] : memref<1879048192xf32>
        %normalized_60 = arith.divf %value_60, %rms : f32
        memref.store %normalized_60, %output[%index_60] : memref<1879048192xf32>
        %feature_base_61 = arith.addi %base, %feature_offset_61 : index
        %index_61 = arith.addi %feature_base_61, %column : index
        %value_61 = memref.load %input[%index_61] : memref<1879048192xf32>
        %normalized_61 = arith.divf %value_61, %rms : f32
        memref.store %normalized_61, %output[%index_61] : memref<1879048192xf32>
        %feature_base_62 = arith.addi %base, %feature_offset_62 : index
        %index_62 = arith.addi %feature_base_62, %column : index
        %value_62 = memref.load %input[%index_62] : memref<1879048192xf32>
        %normalized_62 = arith.divf %value_62, %rms : f32
        memref.store %normalized_62, %output[%index_62] : memref<1879048192xf32>
        %feature_base_63 = arith.addi %base, %feature_offset_63 : index
        %index_63 = arith.addi %feature_base_63, %column : index
        %value_63 = memref.load %input[%index_63] : memref<1879048192xf32>
        %normalized_63 = arith.divf %value_63, %rms : f32
        memref.store %normalized_63, %output[%index_63] : memref<1879048192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
