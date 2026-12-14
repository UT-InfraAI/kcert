module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s13: memref<50331648xf32>, %s0: memref<768xf32>, %s1: memref<768xf32>, %s14: memref<50331648xf32>, %s2: memref<1769472xf32>, %s3: memref<2304xf32>, %s18: memref<50331648xf32>, %s19: memref<50331648xf32>, %s12: memref<1048576xf32>, %s24: memref<268435456xf32>, %s25: memref<50331648xf32>, %s27: memref<50331648xf32>, %s4: memref<589824xf32>, %s5: memref<768xf32>, %s6: memref<768xf32>, %s7: memref<768xf32>, %s30: memref<50331648xf32>, %s8: memref<2359296xf32>, %s9: memref<3072xf32>, %s41: memref<201326592xf32>, %s10: memref<2359296xf32>, %s11: memref<768xf32>, %s43: memref<50331648xf32>) {
    %c65536 = arith.constant 65536 : index
    %c2304 = arith.constant 2304 : index
    %c768 = arith.constant 768 : index
    %c0 = arith.constant 0 : index
    %c50331648 = arith.constant 50331648 : index
    %c524288 = arith.constant 524288 : index
    %c512 = arith.constant 512 : index
    %c96 = arith.constant 96 : index
    %c262144 = arith.constant 262144 : index
    %c268435456 = arith.constant 268435456 : index
    %c1536 = arith.constant 1536 : index
    %c3072 = arith.constant 3072 : index
    %c201326592 = arith.constant 201326592 : index
    %s17 = memref.alloc() : memref<150994944xf32>
    %s20 = memref.alloc() : memref<268435456xf32>
    %s22 = memref.alloc() : memref<262144xi8>
    %s21 = memref.alloc() : memref<268435456xf32>
    %s23 = memref.alloc() : memref<268435456xf32>
    %s26 = memref.alloc() : memref<50331648xf32>
    %s28 = memref.alloc() : memref<50331648xf32>
    %s29 = memref.alloc() : memref<50331648xf32>
    %s33 = memref.alloc() : memref<201326592xf32>
    %s34 = memref.alloc() : memref<201326592xf32>
    %s35 = memref.alloc() : memref<201326592xf32>
    %s36 = memref.alloc() : memref<201326592xf32>
    %s37 = memref.alloc() : memref<201326592xf32>
    %s38 = memref.alloc() : memref<201326592xf32>
    %s39 = memref.alloc() : memref<201326592xf32>
    %s40 = memref.alloc() : memref<201326592xf32>
    %s42 = memref.alloc() : memref<50331648xf32>
    %sv_s17_0 = memref.subview %s17[%c0][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    %sv_s17_768 = memref.subview %s17[%c768][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    %sv_s12_0 = memref.subview %s12[%c0][523776][1] : memref<1048576xf32> to memref<523776xf32, strided<[1], offset: ?>>
    %sv_s17_1536 = memref.subview %s17[%c1536][150993408][1] : memref<150994944xf32> to memref<150993408xf32, strided<[1], offset: ?>>
    func.call @layernorm_row(%s13, %s0, %s1, %s14, %c65536) {kcert.stage = "s0_archived_layernorm_row"} : (memref<50331648xf32>, memref<768xf32>, memref<768xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials(%s14, %s2, %s17, %s3, %c65536, %c2304, %c768) {kcert.stage = "s2_archived_gemm_splitk"} : (memref<50331648xf32>, memref<1769472xf32>, memref<150994944xf32>, memref<2304xf32>, index, index, index) -> ()
    func.call @tensor_op(%sv_s17_0, %s18, %c50331648) {kcert.stage = "s3_archived_elementwise"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @tensor_op_0(%sv_s17_768, %s19, %c50331648) {kcert.stage = "s4_archived_elementwise"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @l3_bmm(%s18, %s19, %s20, %c524288, %c512, %c96) {kcert.stage = "s5_archived_bmm_single"} : (memref<50331648xf32>, memref<50331648xf32>, memref<268435456xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%sv_s12_0, %s22, %c262144) {kcert.stage = "s6_eq_Scalar"} : (memref<523776xf32, strided<[1], offset: ?>>, memref<262144xi8>, index) -> ()
    func.call @tensor_op_2(%s20, %s21, %c268435456) {kcert.stage = "s7_mul_Tensor"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @tensor_op_3(%s21, %s22, %s23, %c268435456) {kcert.stage = "s8_masked_fill_Scalar"} : (memref<268435456xf32>, memref<262144xi8>, memref<268435456xf32>, index) -> ()
    func.call @softmax_row(%s23, %s24, %c524288) {kcert.stage = "s9_softmax"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @tensor_op(%sv_s17_1536, %s25, %c50331648) {kcert.stage = "s11_archived_elementwise"} : (memref<150993408xf32, strided<[1], offset: ?>>, memref<50331648xf32>, index) -> ()
    func.call @l3_bmm_sub(%s24, %s25, %s26) {kcert.stage = "s12_archived_bmm_tf32_sub"} : (memref<268435456xf32>, memref<50331648xf32>, memref<50331648xf32>) -> ()
    func.call @tensor_op_4(%s26, %s27, %c50331648) {kcert.stage = "s13_archived_elementwise"} : (memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials_0(%s27, %s4, %s28, %s5, %c65536, %c768, %c768) {kcert.stage = "s14_archived_gemm_splitk"} : (memref<50331648xf32>, memref<589824xf32>, memref<50331648xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s13, %s28, %s29, %c50331648) {kcert.stage = "s15_archived_elementwise"} : (memref<50331648xf32>, memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @layernorm_row(%s29, %s6, %s7, %s30, %c65536) {kcert.stage = "s16_archived_layernorm_row"} : (memref<50331648xf32>, memref<768xf32>, memref<768xf32>, memref<50331648xf32>, index) -> ()
    func.call @split_partials_1(%s30, %s8, %s33, %s9, %c65536, %c3072, %c768) {kcert.stage = "s18_archived_gemm_splitk"} : (memref<50331648xf32>, memref<2359296xf32>, memref<201326592xf32>, memref<3072xf32>, index, index, index) -> ()
    func.call @tensor_op_6(%s33, %s34, %c201326592) {kcert.stage = "s19_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_7(%s33, %s35, %c201326592) {kcert.stage = "s20_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_8(%s35, %s36, %c201326592) {kcert.stage = "s21_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_9(%s33, %s36, %s37, %c201326592) {kcert.stage = "s22_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_10(%s37, %s38, %c201326592) {kcert.stage = "s23_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_11(%s38, %s39, %c201326592) {kcert.stage = "s24_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_12(%s39, %s40, %c201326592) {kcert.stage = "s25_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @tensor_op_13(%s34, %s40, %s41, %c201326592) {kcert.stage = "s26_archived_elementwise"} : (memref<201326592xf32>, memref<201326592xf32>, memref<201326592xf32>, index) -> ()
    func.call @split_partials_2(%s41, %s10, %s42, %s11, %c65536, %c768, %c3072) {kcert.stage = "s27_archived_gemm_splitk"} : (memref<201326592xf32>, memref<2359296xf32>, memref<50331648xf32>, memref<768xf32>, index, index, index) -> ()
    func.call @tensor_op_5(%s29, %s42, %s43, %c50331648) {kcert.stage = "s28_archived_elementwise"} : (memref<50331648xf32>, memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    return
  }

  func.func @layernorm_row(%x: memref<50331648xf32>, %gamma: memref<768xf32>, %beta: memref<768xf32>, %y: memref<50331648xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 768 : index
    %steps = arith.constant 24 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %width_word = arith.constant 0x44400000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %unit = arith.constant 0x3F800000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %anchor_index = arith.addi %base, %zero : index
        %anchor = memref.load %x[%anchor_index] : memref<50331648xf32>
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %svalue0 = memref.load %x[%sindex0] : memref<50331648xf32>
          %sdelta0 = arith.subf %svalue0, %anchor : f32
          %snext0 = arith.addf %scarry0, %sdelta0 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %svalue1 = memref.load %x[%sindex1] : memref<50331648xf32>
          %sdelta1 = arith.subf %svalue1, %anchor : f32
          %snext1 = arith.addf %scarry1, %sdelta1 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %svalue2 = memref.load %x[%sindex2] : memref<50331648xf32>
          %sdelta2 = arith.subf %svalue2, %anchor : f32
          %snext2 = arith.addf %scarry2, %sdelta2 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %svalue3 = memref.load %x[%sindex3] : memref<50331648xf32>
          %sdelta3 = arith.subf %svalue3, %anchor : f32
          %snext3 = arith.addf %scarry3, %sdelta3 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %svalue4 = memref.load %x[%sindex4] : memref<50331648xf32>
          %sdelta4 = arith.subf %svalue4, %anchor : f32
          %snext4 = arith.addf %scarry4, %sdelta4 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %svalue5 = memref.load %x[%sindex5] : memref<50331648xf32>
          %sdelta5 = arith.subf %svalue5, %anchor : f32
          %snext5 = arith.addf %scarry5, %sdelta5 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %svalue6 = memref.load %x[%sindex6] : memref<50331648xf32>
          %sdelta6 = arith.subf %svalue6, %anchor : f32
          %snext6 = arith.addf %scarry6, %sdelta6 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %svalue7 = memref.load %x[%sindex7] : memref<50331648xf32>
          %sdelta7 = arith.subf %svalue7, %anchor : f32
          %snext7 = arith.addf %scarry7, %sdelta7 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %svalue8 = memref.load %x[%sindex8] : memref<50331648xf32>
          %sdelta8 = arith.subf %svalue8, %anchor : f32
          %snext8 = arith.addf %scarry8, %sdelta8 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %svalue9 = memref.load %x[%sindex9] : memref<50331648xf32>
          %sdelta9 = arith.subf %svalue9, %anchor : f32
          %snext9 = arith.addf %scarry9, %sdelta9 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %svalue10 = memref.load %x[%sindex10] : memref<50331648xf32>
          %sdelta10 = arith.subf %svalue10, %anchor : f32
          %snext10 = arith.addf %scarry10, %sdelta10 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %svalue11 = memref.load %x[%sindex11] : memref<50331648xf32>
          %sdelta11 = arith.subf %svalue11, %anchor : f32
          %snext11 = arith.addf %scarry11, %sdelta11 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %svalue12 = memref.load %x[%sindex12] : memref<50331648xf32>
          %sdelta12 = arith.subf %svalue12, %anchor : f32
          %snext12 = arith.addf %scarry12, %sdelta12 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %svalue13 = memref.load %x[%sindex13] : memref<50331648xf32>
          %sdelta13 = arith.subf %svalue13, %anchor : f32
          %snext13 = arith.addf %scarry13, %sdelta13 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %svalue14 = memref.load %x[%sindex14] : memref<50331648xf32>
          %sdelta14 = arith.subf %svalue14, %anchor : f32
          %snext14 = arith.addf %scarry14, %sdelta14 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %svalue15 = memref.load %x[%sindex15] : memref<50331648xf32>
          %sdelta15 = arith.subf %svalue15, %anchor : f32
          %snext15 = arith.addf %scarry15, %sdelta15 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %svalue16 = memref.load %x[%sindex16] : memref<50331648xf32>
          %sdelta16 = arith.subf %svalue16, %anchor : f32
          %snext16 = arith.addf %scarry16, %sdelta16 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %svalue17 = memref.load %x[%sindex17] : memref<50331648xf32>
          %sdelta17 = arith.subf %svalue17, %anchor : f32
          %snext17 = arith.addf %scarry17, %sdelta17 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %svalue18 = memref.load %x[%sindex18] : memref<50331648xf32>
          %sdelta18 = arith.subf %svalue18, %anchor : f32
          %snext18 = arith.addf %scarry18, %sdelta18 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %svalue19 = memref.load %x[%sindex19] : memref<50331648xf32>
          %sdelta19 = arith.subf %svalue19, %anchor : f32
          %snext19 = arith.addf %scarry19, %sdelta19 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %svalue20 = memref.load %x[%sindex20] : memref<50331648xf32>
          %sdelta20 = arith.subf %svalue20, %anchor : f32
          %snext20 = arith.addf %scarry20, %sdelta20 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %svalue21 = memref.load %x[%sindex21] : memref<50331648xf32>
          %sdelta21 = arith.subf %svalue21, %anchor : f32
          %snext21 = arith.addf %scarry21, %sdelta21 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %svalue22 = memref.load %x[%sindex22] : memref<50331648xf32>
          %sdelta22 = arith.subf %svalue22, %anchor : f32
          %snext22 = arith.addf %scarry22, %sdelta22 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %svalue23 = memref.load %x[%sindex23] : memref<50331648xf32>
          %sdelta23 = arith.subf %svalue23, %anchor : f32
          %snext23 = arith.addf %scarry23, %sdelta23 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %svalue24 = memref.load %x[%sindex24] : memref<50331648xf32>
          %sdelta24 = arith.subf %svalue24, %anchor : f32
          %snext24 = arith.addf %scarry24, %sdelta24 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %svalue25 = memref.load %x[%sindex25] : memref<50331648xf32>
          %sdelta25 = arith.subf %svalue25, %anchor : f32
          %snext25 = arith.addf %scarry25, %sdelta25 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %svalue26 = memref.load %x[%sindex26] : memref<50331648xf32>
          %sdelta26 = arith.subf %svalue26, %anchor : f32
          %snext26 = arith.addf %scarry26, %sdelta26 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %svalue27 = memref.load %x[%sindex27] : memref<50331648xf32>
          %sdelta27 = arith.subf %svalue27, %anchor : f32
          %snext27 = arith.addf %scarry27, %sdelta27 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %svalue28 = memref.load %x[%sindex28] : memref<50331648xf32>
          %sdelta28 = arith.subf %svalue28, %anchor : f32
          %snext28 = arith.addf %scarry28, %sdelta28 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %svalue29 = memref.load %x[%sindex29] : memref<50331648xf32>
          %sdelta29 = arith.subf %svalue29, %anchor : f32
          %snext29 = arith.addf %scarry29, %sdelta29 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %svalue30 = memref.load %x[%sindex30] : memref<50331648xf32>
          %sdelta30 = arith.subf %svalue30, %anchor : f32
          %snext30 = arith.addf %scarry30, %sdelta30 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %svalue31 = memref.load %x[%sindex31] : memref<50331648xf32>
          %sdelta31 = arith.subf %svalue31, %anchor : f32
          %snext31 = arith.addf %scarry31, %sdelta31 : f32
          scf.yield %snext0, %snext1, %snext2, %snext3, %snext4, %snext5, %snext6, %snext7, %snext8, %snext9, %snext10, %snext11, %snext12, %snext13, %snext14, %snext15, %snext16, %snext17, %snext18, %snext19, %snext20, %snext21, %snext22, %snext23, %snext24, %snext25, %snext26, %snext27, %snext28, %snext29, %snext30, %snext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %sumtree0_0 = arith.addf %sresult0, %sresult16 : f32
        %sumtree0_1 = arith.addf %sresult1, %sresult17 : f32
        %sumtree0_2 = arith.addf %sresult2, %sresult18 : f32
        %sumtree0_3 = arith.addf %sresult3, %sresult19 : f32
        %sumtree0_4 = arith.addf %sresult4, %sresult20 : f32
        %sumtree0_5 = arith.addf %sresult5, %sresult21 : f32
        %sumtree0_6 = arith.addf %sresult6, %sresult22 : f32
        %sumtree0_7 = arith.addf %sresult7, %sresult23 : f32
        %sumtree0_8 = arith.addf %sresult8, %sresult24 : f32
        %sumtree0_9 = arith.addf %sresult9, %sresult25 : f32
        %sumtree0_10 = arith.addf %sresult10, %sresult26 : f32
        %sumtree0_11 = arith.addf %sresult11, %sresult27 : f32
        %sumtree0_12 = arith.addf %sresult12, %sresult28 : f32
        %sumtree0_13 = arith.addf %sresult13, %sresult29 : f32
        %sumtree0_14 = arith.addf %sresult14, %sresult30 : f32
        %sumtree0_15 = arith.addf %sresult15, %sresult31 : f32
        %sumtree1_0 = arith.addf %sumtree0_0, %sumtree0_8 : f32
        %sumtree1_1 = arith.addf %sumtree0_1, %sumtree0_9 : f32
        %sumtree1_2 = arith.addf %sumtree0_2, %sumtree0_10 : f32
        %sumtree1_3 = arith.addf %sumtree0_3, %sumtree0_11 : f32
        %sumtree1_4 = arith.addf %sumtree0_4, %sumtree0_12 : f32
        %sumtree1_5 = arith.addf %sumtree0_5, %sumtree0_13 : f32
        %sumtree1_6 = arith.addf %sumtree0_6, %sumtree0_14 : f32
        %sumtree1_7 = arith.addf %sumtree0_7, %sumtree0_15 : f32
        %sumtree2_0 = arith.addf %sumtree1_0, %sumtree1_4 : f32
        %sumtree2_1 = arith.addf %sumtree1_1, %sumtree1_5 : f32
        %sumtree2_2 = arith.addf %sumtree1_2, %sumtree1_6 : f32
        %sumtree2_3 = arith.addf %sumtree1_3, %sumtree1_7 : f32
        %sumtree3_0 = arith.addf %sumtree2_0, %sumtree2_2 : f32
        %sumtree3_1 = arith.addf %sumtree2_1, %sumtree2_3 : f32
        %sumtree4_0 = arith.addf %sumtree3_0, %sumtree3_1 : f32
        %mean_delta = arith.divf %sumtree4_0, %width_word : f32
        %mean = arith.addf %anchor, %mean_delta : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %qvalue0 = memref.load %x[%qindex0] : memref<50331648xf32>
          %qdelta0 = arith.subf %qvalue0, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %qvalue1 = memref.load %x[%qindex1] : memref<50331648xf32>
          %qdelta1 = arith.subf %qvalue1, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %qvalue2 = memref.load %x[%qindex2] : memref<50331648xf32>
          %qdelta2 = arith.subf %qvalue2, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %qvalue3 = memref.load %x[%qindex3] : memref<50331648xf32>
          %qdelta3 = arith.subf %qvalue3, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %qvalue4 = memref.load %x[%qindex4] : memref<50331648xf32>
          %qdelta4 = arith.subf %qvalue4, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %qvalue5 = memref.load %x[%qindex5] : memref<50331648xf32>
          %qdelta5 = arith.subf %qvalue5, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %qvalue6 = memref.load %x[%qindex6] : memref<50331648xf32>
          %qdelta6 = arith.subf %qvalue6, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %qvalue7 = memref.load %x[%qindex7] : memref<50331648xf32>
          %qdelta7 = arith.subf %qvalue7, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %qvalue8 = memref.load %x[%qindex8] : memref<50331648xf32>
          %qdelta8 = arith.subf %qvalue8, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %qvalue9 = memref.load %x[%qindex9] : memref<50331648xf32>
          %qdelta9 = arith.subf %qvalue9, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %qvalue10 = memref.load %x[%qindex10] : memref<50331648xf32>
          %qdelta10 = arith.subf %qvalue10, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %qvalue11 = memref.load %x[%qindex11] : memref<50331648xf32>
          %qdelta11 = arith.subf %qvalue11, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %qvalue12 = memref.load %x[%qindex12] : memref<50331648xf32>
          %qdelta12 = arith.subf %qvalue12, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %qvalue13 = memref.load %x[%qindex13] : memref<50331648xf32>
          %qdelta13 = arith.subf %qvalue13, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %qvalue14 = memref.load %x[%qindex14] : memref<50331648xf32>
          %qdelta14 = arith.subf %qvalue14, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %qvalue15 = memref.load %x[%qindex15] : memref<50331648xf32>
          %qdelta15 = arith.subf %qvalue15, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %qvalue16 = memref.load %x[%qindex16] : memref<50331648xf32>
          %qdelta16 = arith.subf %qvalue16, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %qvalue17 = memref.load %x[%qindex17] : memref<50331648xf32>
          %qdelta17 = arith.subf %qvalue17, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %qvalue18 = memref.load %x[%qindex18] : memref<50331648xf32>
          %qdelta18 = arith.subf %qvalue18, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %qvalue19 = memref.load %x[%qindex19] : memref<50331648xf32>
          %qdelta19 = arith.subf %qvalue19, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %qvalue20 = memref.load %x[%qindex20] : memref<50331648xf32>
          %qdelta20 = arith.subf %qvalue20, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %qvalue21 = memref.load %x[%qindex21] : memref<50331648xf32>
          %qdelta21 = arith.subf %qvalue21, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %qvalue22 = memref.load %x[%qindex22] : memref<50331648xf32>
          %qdelta22 = arith.subf %qvalue22, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %qvalue23 = memref.load %x[%qindex23] : memref<50331648xf32>
          %qdelta23 = arith.subf %qvalue23, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %qvalue24 = memref.load %x[%qindex24] : memref<50331648xf32>
          %qdelta24 = arith.subf %qvalue24, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %qvalue25 = memref.load %x[%qindex25] : memref<50331648xf32>
          %qdelta25 = arith.subf %qvalue25, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %qvalue26 = memref.load %x[%qindex26] : memref<50331648xf32>
          %qdelta26 = arith.subf %qvalue26, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %qvalue27 = memref.load %x[%qindex27] : memref<50331648xf32>
          %qdelta27 = arith.subf %qvalue27, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %qvalue28 = memref.load %x[%qindex28] : memref<50331648xf32>
          %qdelta28 = arith.subf %qvalue28, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %qvalue29 = memref.load %x[%qindex29] : memref<50331648xf32>
          %qdelta29 = arith.subf %qvalue29, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %qvalue30 = memref.load %x[%qindex30] : memref<50331648xf32>
          %qdelta30 = arith.subf %qvalue30, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %qvalue31 = memref.load %x[%qindex31] : memref<50331648xf32>
          %qdelta31 = arith.subf %qvalue31, %mean : f32
          %qsquare31 = arith.mulf %qdelta31, %qdelta31 : f32
          %qnext31 = arith.addf %qcarry31, %qsquare31 : f32
          scf.yield %qnext0, %qnext1, %qnext2, %qnext3, %qnext4, %qnext5, %qnext6, %qnext7, %qnext8, %qnext9, %qnext10, %qnext11, %qnext12, %qnext13, %qnext14, %qnext15, %qnext16, %qnext17, %qnext18, %qnext19, %qnext20, %qnext21, %qnext22, %qnext23, %qnext24, %qnext25, %qnext26, %qnext27, %qnext28, %qnext29, %qnext30, %qnext31 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %sqtree0_0 = arith.addf %qresult0, %qresult16 : f32
        %sqtree0_1 = arith.addf %qresult1, %qresult17 : f32
        %sqtree0_2 = arith.addf %qresult2, %qresult18 : f32
        %sqtree0_3 = arith.addf %qresult3, %qresult19 : f32
        %sqtree0_4 = arith.addf %qresult4, %qresult20 : f32
        %sqtree0_5 = arith.addf %qresult5, %qresult21 : f32
        %sqtree0_6 = arith.addf %qresult6, %qresult22 : f32
        %sqtree0_7 = arith.addf %qresult7, %qresult23 : f32
        %sqtree0_8 = arith.addf %qresult8, %qresult24 : f32
        %sqtree0_9 = arith.addf %qresult9, %qresult25 : f32
        %sqtree0_10 = arith.addf %qresult10, %qresult26 : f32
        %sqtree0_11 = arith.addf %qresult11, %qresult27 : f32
        %sqtree0_12 = arith.addf %qresult12, %qresult28 : f32
        %sqtree0_13 = arith.addf %qresult13, %qresult29 : f32
        %sqtree0_14 = arith.addf %qresult14, %qresult30 : f32
        %sqtree0_15 = arith.addf %qresult15, %qresult31 : f32
        %sqtree1_0 = arith.addf %sqtree0_0, %sqtree0_8 : f32
        %sqtree1_1 = arith.addf %sqtree0_1, %sqtree0_9 : f32
        %sqtree1_2 = arith.addf %sqtree0_2, %sqtree0_10 : f32
        %sqtree1_3 = arith.addf %sqtree0_3, %sqtree0_11 : f32
        %sqtree1_4 = arith.addf %sqtree0_4, %sqtree0_12 : f32
        %sqtree1_5 = arith.addf %sqtree0_5, %sqtree0_13 : f32
        %sqtree1_6 = arith.addf %sqtree0_6, %sqtree0_14 : f32
        %sqtree1_7 = arith.addf %sqtree0_7, %sqtree0_15 : f32
        %sqtree2_0 = arith.addf %sqtree1_0, %sqtree1_4 : f32
        %sqtree2_1 = arith.addf %sqtree1_1, %sqtree1_5 : f32
        %sqtree2_2 = arith.addf %sqtree1_2, %sqtree1_6 : f32
        %sqtree2_3 = arith.addf %sqtree1_3, %sqtree1_7 : f32
        %sqtree3_0 = arith.addf %sqtree2_0, %sqtree2_2 : f32
        %sqtree3_1 = arith.addf %sqtree2_1, %sqtree2_3 : f32
        %sqtree4_0 = arith.addf %sqtree3_0, %sqtree3_1 : f32
        %variance = arith.divf %sqtree4_0, %width_word : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %inverse = arith.divf %unit, %root : f32
        %index = arith.addi %base, %column : index
        %value = memref.load %x[%index] : memref<50331648xf32>
        %delta = arith.subf %value, %mean : f32
        %normalized = arith.mulf %delta, %inverse : f32
        %weight = memref.load %gamma[%column] : memref<768xf32>
        %bias = memref.load %beta[%column] : memref<768xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %result = arith.addf %scaled, %bias : f32
        memref.store %result, %y[%index] : memref<50331648xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @split_partials(%a: memref<50331648xf32>, %b: memref<1769472xf32>, %c: memref<150994944xf32>, %bias: memref<2304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 2304 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<1769472xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<2304xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<150994944xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<150993408xf32, strided<[1], offset: ?>>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c2304 = arith.constant 2304 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    %c1179648 = arith.constant 1179648 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c96 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c96 : index
      %a0_c2 = arith.remui %a0_q2, %c512 : index
      %a0_t2 = arith.muli %a0_c2, %c2304 : index
      %a0_q1 = arith.divui %i, %c49152 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c1179648 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<150993408xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<150993408xf32, strided<[1], offset: ?>>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c2304 = arith.constant 2304 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    %c1179648 = arith.constant 1179648 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c512 : index
      %a0_t3 = arith.muli %a0_c3, %c2304 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c96 : index
      %a0_t2 = arith.muli %a0_c2, %c1 : index
      %a0_q1 = arith.divui %i, %c49152 : index
      %a0_c1 = arith.remui %a0_q1, %c8 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c1179648 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<150993408xf32, strided<[1], offset: ?>>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_bmm(%a: memref<50331648xf32>, %b: memref<50331648xf32>, %c: memref<268435456xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 512 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 49152 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<50331648xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<523776xf32, strided<[1], offset: ?>>, %buf1: memref<262144xi8>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %fc = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c512 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c512 : index
      %a0_c2 = arith.remui %a0_q2, %c512 : index
      %a0_t2 = arith.muli %a0_c2, %c1024 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %x0 = memref.load %buf0[%a0_s0] : memref<523776xf32, strided<[1], offset: ?>>
      %lo = arith.cmpf ole, %x0, %fc : f32
      %hi = arith.cmpf ole, %fc, %x0 : f32
      %p = arith.andi %lo, %hi : i1
      %r = arith.extui %p : i1 to i8
      memref.store %r, %buf1[%i] : memref<262144xi8>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_2(%buf0: memref<268435456xf32>, %buf1: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3DD105EC : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<268435456xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_3(%buf0: memref<268435456xf32>, %buf1: memref<262144xi8>, %buf2: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c512 = arith.constant 512 : index
    %fv = arith.constant 0xFF800000 : f32
    %zb = arith.constant 0 : i8
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<268435456xf32>
      %a1_q3 = arith.addi %i, %zero : index
      %a1_c3 = arith.remui %a1_q3, %c512 : index
      %a1_t3 = arith.muli %a1_c3, %c1 : index
      %a1_q2 = arith.divui %i, %c512 : index
      %a1_c2 = arith.remui %a1_q2, %c512 : index
      %a1_t2 = arith.muli %a1_c2, %c512 : index
      %a1_s0 = arith.addi %a1_t3, %a1_t2 : index
      %x1 = memref.load %buf1[%a1_s0] : memref<262144xi8>
      %m = arith.cmpi ne, %x1, %zb : i8
      %r = arith.select %m, %fv, %x0 : f32
      memref.store %r, %buf2[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @softmax_row(%x: memref<268435456xf32>, %y: memref<268435456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 512 : index
    %steps = arith.constant 16 : index
    %step_pitch = arith.constant 32 : index
    %col0 = arith.constant 0 : index
    %col1 = arith.constant 1 : index
    %col2 = arith.constant 2 : index
    %col3 = arith.constant 3 : index
    %col4 = arith.constant 4 : index
    %col5 = arith.constant 5 : index
    %col6 = arith.constant 6 : index
    %col7 = arith.constant 7 : index
    %col8 = arith.constant 8 : index
    %col9 = arith.constant 9 : index
    %col10 = arith.constant 10 : index
    %col11 = arith.constant 11 : index
    %col12 = arith.constant 12 : index
    %col13 = arith.constant 13 : index
    %col14 = arith.constant 14 : index
    %col15 = arith.constant 15 : index
    %col16 = arith.constant 16 : index
    %col17 = arith.constant 17 : index
    %col18 = arith.constant 18 : index
    %col19 = arith.constant 19 : index
    %col20 = arith.constant 20 : index
    %col21 = arith.constant 21 : index
    %col22 = arith.constant 22 : index
    %col23 = arith.constant 23 : index
    %col24 = arith.constant 24 : index
    %col25 = arith.constant 25 : index
    %col26 = arith.constant 26 : index
    %col27 = arith.constant 27 : index
    %col28 = arith.constant 28 : index
    %col29 = arith.constant 29 : index
    %col30 = arith.constant 30 : index
    %col31 = arith.constant 31 : index
    %negative_infinity = arith.constant 0xFF800000 : f32
    %positive_zero = arith.constant 0.0 : f32
    %unit = arith.constant 1.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %m0, %m1, %m2, %m3, %m4, %m5, %m6, %m7, %m8, %m9, %m10, %m11, %m12, %m13, %m14, %m15, %m16, %m17, %m18, %m19, %m20, %m21, %m22, %m23, %m24, %m25, %m26, %m27, %m28, %m29, %m30, %m31 = scf.for %pstep = %zero to %steps step %one iter_args(%a0 = %negative_infinity, %a1 = %negative_infinity, %a2 = %negative_infinity, %a3 = %negative_infinity, %a4 = %negative_infinity, %a5 = %negative_infinity, %a6 = %negative_infinity, %a7 = %negative_infinity, %a8 = %negative_infinity, %a9 = %negative_infinity, %a10 = %negative_infinity, %a11 = %negative_infinity, %a12 = %negative_infinity, %a13 = %negative_infinity, %a14 = %negative_infinity, %a15 = %negative_infinity, %a16 = %negative_infinity, %a17 = %negative_infinity, %a18 = %negative_infinity, %a19 = %negative_infinity, %a20 = %negative_infinity, %a21 = %negative_infinity, %a22 = %negative_infinity, %a23 = %negative_infinity, %a24 = %negative_infinity, %a25 = %negative_infinity, %a26 = %negative_infinity, %a27 = %negative_infinity, %a28 = %negative_infinity, %a29 = %negative_infinity, %a30 = %negative_infinity, %a31 = %negative_infinity) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %poffset = arith.muli %pstep, %step_pitch : index
          %pstep_base = arith.addi %base, %poffset : index
          %ip0_0 = arith.addi %pstep_base, %col0 : index
          %vp0_0 = memref.load %x[%ip0_0] : memref<268435456xf32>
          %gtp0_0 = arith.cmpf ogt, %vp0_0, %a0 : f32
          %unp0_0 = arith.cmpf uno, %vp0_0, %vp0_0 : f32
          %orp0_0 = arith.select %gtp0_0, %vp0_0, %a0 : f32
          %np0_0 = arith.select %unp0_0, %vp0_0, %orp0_0 : f32
          %ip1_0 = arith.addi %pstep_base, %col1 : index
          %vp1_0 = memref.load %x[%ip1_0] : memref<268435456xf32>
          %gtp1_0 = arith.cmpf ogt, %vp1_0, %a1 : f32
          %unp1_0 = arith.cmpf uno, %vp1_0, %vp1_0 : f32
          %orp1_0 = arith.select %gtp1_0, %vp1_0, %a1 : f32
          %np1_0 = arith.select %unp1_0, %vp1_0, %orp1_0 : f32
          %ip2_0 = arith.addi %pstep_base, %col2 : index
          %vp2_0 = memref.load %x[%ip2_0] : memref<268435456xf32>
          %gtp2_0 = arith.cmpf ogt, %vp2_0, %a2 : f32
          %unp2_0 = arith.cmpf uno, %vp2_0, %vp2_0 : f32
          %orp2_0 = arith.select %gtp2_0, %vp2_0, %a2 : f32
          %np2_0 = arith.select %unp2_0, %vp2_0, %orp2_0 : f32
          %ip3_0 = arith.addi %pstep_base, %col3 : index
          %vp3_0 = memref.load %x[%ip3_0] : memref<268435456xf32>
          %gtp3_0 = arith.cmpf ogt, %vp3_0, %a3 : f32
          %unp3_0 = arith.cmpf uno, %vp3_0, %vp3_0 : f32
          %orp3_0 = arith.select %gtp3_0, %vp3_0, %a3 : f32
          %np3_0 = arith.select %unp3_0, %vp3_0, %orp3_0 : f32
          %ip4_0 = arith.addi %pstep_base, %col4 : index
          %vp4_0 = memref.load %x[%ip4_0] : memref<268435456xf32>
          %gtp4_0 = arith.cmpf ogt, %vp4_0, %a4 : f32
          %unp4_0 = arith.cmpf uno, %vp4_0, %vp4_0 : f32
          %orp4_0 = arith.select %gtp4_0, %vp4_0, %a4 : f32
          %np4_0 = arith.select %unp4_0, %vp4_0, %orp4_0 : f32
          %ip5_0 = arith.addi %pstep_base, %col5 : index
          %vp5_0 = memref.load %x[%ip5_0] : memref<268435456xf32>
          %gtp5_0 = arith.cmpf ogt, %vp5_0, %a5 : f32
          %unp5_0 = arith.cmpf uno, %vp5_0, %vp5_0 : f32
          %orp5_0 = arith.select %gtp5_0, %vp5_0, %a5 : f32
          %np5_0 = arith.select %unp5_0, %vp5_0, %orp5_0 : f32
          %ip6_0 = arith.addi %pstep_base, %col6 : index
          %vp6_0 = memref.load %x[%ip6_0] : memref<268435456xf32>
          %gtp6_0 = arith.cmpf ogt, %vp6_0, %a6 : f32
          %unp6_0 = arith.cmpf uno, %vp6_0, %vp6_0 : f32
          %orp6_0 = arith.select %gtp6_0, %vp6_0, %a6 : f32
          %np6_0 = arith.select %unp6_0, %vp6_0, %orp6_0 : f32
          %ip7_0 = arith.addi %pstep_base, %col7 : index
          %vp7_0 = memref.load %x[%ip7_0] : memref<268435456xf32>
          %gtp7_0 = arith.cmpf ogt, %vp7_0, %a7 : f32
          %unp7_0 = arith.cmpf uno, %vp7_0, %vp7_0 : f32
          %orp7_0 = arith.select %gtp7_0, %vp7_0, %a7 : f32
          %np7_0 = arith.select %unp7_0, %vp7_0, %orp7_0 : f32
          %ip8_0 = arith.addi %pstep_base, %col8 : index
          %vp8_0 = memref.load %x[%ip8_0] : memref<268435456xf32>
          %gtp8_0 = arith.cmpf ogt, %vp8_0, %a8 : f32
          %unp8_0 = arith.cmpf uno, %vp8_0, %vp8_0 : f32
          %orp8_0 = arith.select %gtp8_0, %vp8_0, %a8 : f32
          %np8_0 = arith.select %unp8_0, %vp8_0, %orp8_0 : f32
          %ip9_0 = arith.addi %pstep_base, %col9 : index
          %vp9_0 = memref.load %x[%ip9_0] : memref<268435456xf32>
          %gtp9_0 = arith.cmpf ogt, %vp9_0, %a9 : f32
          %unp9_0 = arith.cmpf uno, %vp9_0, %vp9_0 : f32
          %orp9_0 = arith.select %gtp9_0, %vp9_0, %a9 : f32
          %np9_0 = arith.select %unp9_0, %vp9_0, %orp9_0 : f32
          %ip10_0 = arith.addi %pstep_base, %col10 : index
          %vp10_0 = memref.load %x[%ip10_0] : memref<268435456xf32>
          %gtp10_0 = arith.cmpf ogt, %vp10_0, %a10 : f32
          %unp10_0 = arith.cmpf uno, %vp10_0, %vp10_0 : f32
          %orp10_0 = arith.select %gtp10_0, %vp10_0, %a10 : f32
          %np10_0 = arith.select %unp10_0, %vp10_0, %orp10_0 : f32
          %ip11_0 = arith.addi %pstep_base, %col11 : index
          %vp11_0 = memref.load %x[%ip11_0] : memref<268435456xf32>
          %gtp11_0 = arith.cmpf ogt, %vp11_0, %a11 : f32
          %unp11_0 = arith.cmpf uno, %vp11_0, %vp11_0 : f32
          %orp11_0 = arith.select %gtp11_0, %vp11_0, %a11 : f32
          %np11_0 = arith.select %unp11_0, %vp11_0, %orp11_0 : f32
          %ip12_0 = arith.addi %pstep_base, %col12 : index
          %vp12_0 = memref.load %x[%ip12_0] : memref<268435456xf32>
          %gtp12_0 = arith.cmpf ogt, %vp12_0, %a12 : f32
          %unp12_0 = arith.cmpf uno, %vp12_0, %vp12_0 : f32
          %orp12_0 = arith.select %gtp12_0, %vp12_0, %a12 : f32
          %np12_0 = arith.select %unp12_0, %vp12_0, %orp12_0 : f32
          %ip13_0 = arith.addi %pstep_base, %col13 : index
          %vp13_0 = memref.load %x[%ip13_0] : memref<268435456xf32>
          %gtp13_0 = arith.cmpf ogt, %vp13_0, %a13 : f32
          %unp13_0 = arith.cmpf uno, %vp13_0, %vp13_0 : f32
          %orp13_0 = arith.select %gtp13_0, %vp13_0, %a13 : f32
          %np13_0 = arith.select %unp13_0, %vp13_0, %orp13_0 : f32
          %ip14_0 = arith.addi %pstep_base, %col14 : index
          %vp14_0 = memref.load %x[%ip14_0] : memref<268435456xf32>
          %gtp14_0 = arith.cmpf ogt, %vp14_0, %a14 : f32
          %unp14_0 = arith.cmpf uno, %vp14_0, %vp14_0 : f32
          %orp14_0 = arith.select %gtp14_0, %vp14_0, %a14 : f32
          %np14_0 = arith.select %unp14_0, %vp14_0, %orp14_0 : f32
          %ip15_0 = arith.addi %pstep_base, %col15 : index
          %vp15_0 = memref.load %x[%ip15_0] : memref<268435456xf32>
          %gtp15_0 = arith.cmpf ogt, %vp15_0, %a15 : f32
          %unp15_0 = arith.cmpf uno, %vp15_0, %vp15_0 : f32
          %orp15_0 = arith.select %gtp15_0, %vp15_0, %a15 : f32
          %np15_0 = arith.select %unp15_0, %vp15_0, %orp15_0 : f32
          %ip16_0 = arith.addi %pstep_base, %col16 : index
          %vp16_0 = memref.load %x[%ip16_0] : memref<268435456xf32>
          %gtp16_0 = arith.cmpf ogt, %vp16_0, %a16 : f32
          %unp16_0 = arith.cmpf uno, %vp16_0, %vp16_0 : f32
          %orp16_0 = arith.select %gtp16_0, %vp16_0, %a16 : f32
          %np16_0 = arith.select %unp16_0, %vp16_0, %orp16_0 : f32
          %ip17_0 = arith.addi %pstep_base, %col17 : index
          %vp17_0 = memref.load %x[%ip17_0] : memref<268435456xf32>
          %gtp17_0 = arith.cmpf ogt, %vp17_0, %a17 : f32
          %unp17_0 = arith.cmpf uno, %vp17_0, %vp17_0 : f32
          %orp17_0 = arith.select %gtp17_0, %vp17_0, %a17 : f32
          %np17_0 = arith.select %unp17_0, %vp17_0, %orp17_0 : f32
          %ip18_0 = arith.addi %pstep_base, %col18 : index
          %vp18_0 = memref.load %x[%ip18_0] : memref<268435456xf32>
          %gtp18_0 = arith.cmpf ogt, %vp18_0, %a18 : f32
          %unp18_0 = arith.cmpf uno, %vp18_0, %vp18_0 : f32
          %orp18_0 = arith.select %gtp18_0, %vp18_0, %a18 : f32
          %np18_0 = arith.select %unp18_0, %vp18_0, %orp18_0 : f32
          %ip19_0 = arith.addi %pstep_base, %col19 : index
          %vp19_0 = memref.load %x[%ip19_0] : memref<268435456xf32>
          %gtp19_0 = arith.cmpf ogt, %vp19_0, %a19 : f32
          %unp19_0 = arith.cmpf uno, %vp19_0, %vp19_0 : f32
          %orp19_0 = arith.select %gtp19_0, %vp19_0, %a19 : f32
          %np19_0 = arith.select %unp19_0, %vp19_0, %orp19_0 : f32
          %ip20_0 = arith.addi %pstep_base, %col20 : index
          %vp20_0 = memref.load %x[%ip20_0] : memref<268435456xf32>
          %gtp20_0 = arith.cmpf ogt, %vp20_0, %a20 : f32
          %unp20_0 = arith.cmpf uno, %vp20_0, %vp20_0 : f32
          %orp20_0 = arith.select %gtp20_0, %vp20_0, %a20 : f32
          %np20_0 = arith.select %unp20_0, %vp20_0, %orp20_0 : f32
          %ip21_0 = arith.addi %pstep_base, %col21 : index
          %vp21_0 = memref.load %x[%ip21_0] : memref<268435456xf32>
          %gtp21_0 = arith.cmpf ogt, %vp21_0, %a21 : f32
          %unp21_0 = arith.cmpf uno, %vp21_0, %vp21_0 : f32
          %orp21_0 = arith.select %gtp21_0, %vp21_0, %a21 : f32
          %np21_0 = arith.select %unp21_0, %vp21_0, %orp21_0 : f32
          %ip22_0 = arith.addi %pstep_base, %col22 : index
          %vp22_0 = memref.load %x[%ip22_0] : memref<268435456xf32>
          %gtp22_0 = arith.cmpf ogt, %vp22_0, %a22 : f32
          %unp22_0 = arith.cmpf uno, %vp22_0, %vp22_0 : f32
          %orp22_0 = arith.select %gtp22_0, %vp22_0, %a22 : f32
          %np22_0 = arith.select %unp22_0, %vp22_0, %orp22_0 : f32
          %ip23_0 = arith.addi %pstep_base, %col23 : index
          %vp23_0 = memref.load %x[%ip23_0] : memref<268435456xf32>
          %gtp23_0 = arith.cmpf ogt, %vp23_0, %a23 : f32
          %unp23_0 = arith.cmpf uno, %vp23_0, %vp23_0 : f32
          %orp23_0 = arith.select %gtp23_0, %vp23_0, %a23 : f32
          %np23_0 = arith.select %unp23_0, %vp23_0, %orp23_0 : f32
          %ip24_0 = arith.addi %pstep_base, %col24 : index
          %vp24_0 = memref.load %x[%ip24_0] : memref<268435456xf32>
          %gtp24_0 = arith.cmpf ogt, %vp24_0, %a24 : f32
          %unp24_0 = arith.cmpf uno, %vp24_0, %vp24_0 : f32
          %orp24_0 = arith.select %gtp24_0, %vp24_0, %a24 : f32
          %np24_0 = arith.select %unp24_0, %vp24_0, %orp24_0 : f32
          %ip25_0 = arith.addi %pstep_base, %col25 : index
          %vp25_0 = memref.load %x[%ip25_0] : memref<268435456xf32>
          %gtp25_0 = arith.cmpf ogt, %vp25_0, %a25 : f32
          %unp25_0 = arith.cmpf uno, %vp25_0, %vp25_0 : f32
          %orp25_0 = arith.select %gtp25_0, %vp25_0, %a25 : f32
          %np25_0 = arith.select %unp25_0, %vp25_0, %orp25_0 : f32
          %ip26_0 = arith.addi %pstep_base, %col26 : index
          %vp26_0 = memref.load %x[%ip26_0] : memref<268435456xf32>
          %gtp26_0 = arith.cmpf ogt, %vp26_0, %a26 : f32
          %unp26_0 = arith.cmpf uno, %vp26_0, %vp26_0 : f32
          %orp26_0 = arith.select %gtp26_0, %vp26_0, %a26 : f32
          %np26_0 = arith.select %unp26_0, %vp26_0, %orp26_0 : f32
          %ip27_0 = arith.addi %pstep_base, %col27 : index
          %vp27_0 = memref.load %x[%ip27_0] : memref<268435456xf32>
          %gtp27_0 = arith.cmpf ogt, %vp27_0, %a27 : f32
          %unp27_0 = arith.cmpf uno, %vp27_0, %vp27_0 : f32
          %orp27_0 = arith.select %gtp27_0, %vp27_0, %a27 : f32
          %np27_0 = arith.select %unp27_0, %vp27_0, %orp27_0 : f32
          %ip28_0 = arith.addi %pstep_base, %col28 : index
          %vp28_0 = memref.load %x[%ip28_0] : memref<268435456xf32>
          %gtp28_0 = arith.cmpf ogt, %vp28_0, %a28 : f32
          %unp28_0 = arith.cmpf uno, %vp28_0, %vp28_0 : f32
          %orp28_0 = arith.select %gtp28_0, %vp28_0, %a28 : f32
          %np28_0 = arith.select %unp28_0, %vp28_0, %orp28_0 : f32
          %ip29_0 = arith.addi %pstep_base, %col29 : index
          %vp29_0 = memref.load %x[%ip29_0] : memref<268435456xf32>
          %gtp29_0 = arith.cmpf ogt, %vp29_0, %a29 : f32
          %unp29_0 = arith.cmpf uno, %vp29_0, %vp29_0 : f32
          %orp29_0 = arith.select %gtp29_0, %vp29_0, %a29 : f32
          %np29_0 = arith.select %unp29_0, %vp29_0, %orp29_0 : f32
          %ip30_0 = arith.addi %pstep_base, %col30 : index
          %vp30_0 = memref.load %x[%ip30_0] : memref<268435456xf32>
          %gtp30_0 = arith.cmpf ogt, %vp30_0, %a30 : f32
          %unp30_0 = arith.cmpf uno, %vp30_0, %vp30_0 : f32
          %orp30_0 = arith.select %gtp30_0, %vp30_0, %a30 : f32
          %np30_0 = arith.select %unp30_0, %vp30_0, %orp30_0 : f32
          %ip31_0 = arith.addi %pstep_base, %col31 : index
          %vp31_0 = memref.load %x[%ip31_0] : memref<268435456xf32>
          %gtp31_0 = arith.cmpf ogt, %vp31_0, %a31 : f32
          %unp31_0 = arith.cmpf uno, %vp31_0, %vp31_0 : f32
          %orp31_0 = arith.select %gtp31_0, %vp31_0, %a31 : f32
          %np31_0 = arith.select %unp31_0, %vp31_0, %orp31_0 : f32
          scf.yield %np0_0, %np1_0, %np2_0, %np3_0, %np4_0, %np5_0, %np6_0, %np7_0, %np8_0, %np9_0, %np10_0, %np11_0, %np12_0, %np13_0, %np14_0, %np15_0, %np16_0, %np17_0, %np18_0, %np19_0, %np20_0, %np21_0, %np22_0, %np23_0, %np24_0, %np25_0, %np26_0, %np27_0, %np28_0, %np29_0, %np30_0, %np31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.0"}
        %gtmt0_0 = arith.cmpf ogt, %m16, %m0 : f32
        %unmt0_0 = arith.cmpf uno, %m16, %m16 : f32
        %ormt0_0 = arith.select %gtmt0_0, %m16, %m0 : f32
        %mt0_0 = arith.select %unmt0_0, %m16, %ormt0_0 : f32
        %gtmt0_1 = arith.cmpf ogt, %m17, %m1 : f32
        %unmt0_1 = arith.cmpf uno, %m17, %m17 : f32
        %ormt0_1 = arith.select %gtmt0_1, %m17, %m1 : f32
        %mt0_1 = arith.select %unmt0_1, %m17, %ormt0_1 : f32
        %gtmt0_2 = arith.cmpf ogt, %m18, %m2 : f32
        %unmt0_2 = arith.cmpf uno, %m18, %m18 : f32
        %ormt0_2 = arith.select %gtmt0_2, %m18, %m2 : f32
        %mt0_2 = arith.select %unmt0_2, %m18, %ormt0_2 : f32
        %gtmt0_3 = arith.cmpf ogt, %m19, %m3 : f32
        %unmt0_3 = arith.cmpf uno, %m19, %m19 : f32
        %ormt0_3 = arith.select %gtmt0_3, %m19, %m3 : f32
        %mt0_3 = arith.select %unmt0_3, %m19, %ormt0_3 : f32
        %gtmt0_4 = arith.cmpf ogt, %m20, %m4 : f32
        %unmt0_4 = arith.cmpf uno, %m20, %m20 : f32
        %ormt0_4 = arith.select %gtmt0_4, %m20, %m4 : f32
        %mt0_4 = arith.select %unmt0_4, %m20, %ormt0_4 : f32
        %gtmt0_5 = arith.cmpf ogt, %m21, %m5 : f32
        %unmt0_5 = arith.cmpf uno, %m21, %m21 : f32
        %ormt0_5 = arith.select %gtmt0_5, %m21, %m5 : f32
        %mt0_5 = arith.select %unmt0_5, %m21, %ormt0_5 : f32
        %gtmt0_6 = arith.cmpf ogt, %m22, %m6 : f32
        %unmt0_6 = arith.cmpf uno, %m22, %m22 : f32
        %ormt0_6 = arith.select %gtmt0_6, %m22, %m6 : f32
        %mt0_6 = arith.select %unmt0_6, %m22, %ormt0_6 : f32
        %gtmt0_7 = arith.cmpf ogt, %m23, %m7 : f32
        %unmt0_7 = arith.cmpf uno, %m23, %m23 : f32
        %ormt0_7 = arith.select %gtmt0_7, %m23, %m7 : f32
        %mt0_7 = arith.select %unmt0_7, %m23, %ormt0_7 : f32
        %gtmt0_8 = arith.cmpf ogt, %m24, %m8 : f32
        %unmt0_8 = arith.cmpf uno, %m24, %m24 : f32
        %ormt0_8 = arith.select %gtmt0_8, %m24, %m8 : f32
        %mt0_8 = arith.select %unmt0_8, %m24, %ormt0_8 : f32
        %gtmt0_9 = arith.cmpf ogt, %m25, %m9 : f32
        %unmt0_9 = arith.cmpf uno, %m25, %m25 : f32
        %ormt0_9 = arith.select %gtmt0_9, %m25, %m9 : f32
        %mt0_9 = arith.select %unmt0_9, %m25, %ormt0_9 : f32
        %gtmt0_10 = arith.cmpf ogt, %m26, %m10 : f32
        %unmt0_10 = arith.cmpf uno, %m26, %m26 : f32
        %ormt0_10 = arith.select %gtmt0_10, %m26, %m10 : f32
        %mt0_10 = arith.select %unmt0_10, %m26, %ormt0_10 : f32
        %gtmt0_11 = arith.cmpf ogt, %m27, %m11 : f32
        %unmt0_11 = arith.cmpf uno, %m27, %m27 : f32
        %ormt0_11 = arith.select %gtmt0_11, %m27, %m11 : f32
        %mt0_11 = arith.select %unmt0_11, %m27, %ormt0_11 : f32
        %gtmt0_12 = arith.cmpf ogt, %m28, %m12 : f32
        %unmt0_12 = arith.cmpf uno, %m28, %m28 : f32
        %ormt0_12 = arith.select %gtmt0_12, %m28, %m12 : f32
        %mt0_12 = arith.select %unmt0_12, %m28, %ormt0_12 : f32
        %gtmt0_13 = arith.cmpf ogt, %m29, %m13 : f32
        %unmt0_13 = arith.cmpf uno, %m29, %m29 : f32
        %ormt0_13 = arith.select %gtmt0_13, %m29, %m13 : f32
        %mt0_13 = arith.select %unmt0_13, %m29, %ormt0_13 : f32
        %gtmt0_14 = arith.cmpf ogt, %m30, %m14 : f32
        %unmt0_14 = arith.cmpf uno, %m30, %m30 : f32
        %ormt0_14 = arith.select %gtmt0_14, %m30, %m14 : f32
        %mt0_14 = arith.select %unmt0_14, %m30, %ormt0_14 : f32
        %gtmt0_15 = arith.cmpf ogt, %m31, %m15 : f32
        %unmt0_15 = arith.cmpf uno, %m31, %m31 : f32
        %ormt0_15 = arith.select %gtmt0_15, %m31, %m15 : f32
        %mt0_15 = arith.select %unmt0_15, %m31, %ormt0_15 : f32
        %gtmt1_0 = arith.cmpf ogt, %mt0_8, %mt0_0 : f32
        %unmt1_0 = arith.cmpf uno, %mt0_8, %mt0_8 : f32
        %ormt1_0 = arith.select %gtmt1_0, %mt0_8, %mt0_0 : f32
        %mt1_0 = arith.select %unmt1_0, %mt0_8, %ormt1_0 : f32
        %gtmt1_1 = arith.cmpf ogt, %mt0_9, %mt0_1 : f32
        %unmt1_1 = arith.cmpf uno, %mt0_9, %mt0_9 : f32
        %ormt1_1 = arith.select %gtmt1_1, %mt0_9, %mt0_1 : f32
        %mt1_1 = arith.select %unmt1_1, %mt0_9, %ormt1_1 : f32
        %gtmt1_2 = arith.cmpf ogt, %mt0_10, %mt0_2 : f32
        %unmt1_2 = arith.cmpf uno, %mt0_10, %mt0_10 : f32
        %ormt1_2 = arith.select %gtmt1_2, %mt0_10, %mt0_2 : f32
        %mt1_2 = arith.select %unmt1_2, %mt0_10, %ormt1_2 : f32
        %gtmt1_3 = arith.cmpf ogt, %mt0_11, %mt0_3 : f32
        %unmt1_3 = arith.cmpf uno, %mt0_11, %mt0_11 : f32
        %ormt1_3 = arith.select %gtmt1_3, %mt0_11, %mt0_3 : f32
        %mt1_3 = arith.select %unmt1_3, %mt0_11, %ormt1_3 : f32
        %gtmt1_4 = arith.cmpf ogt, %mt0_12, %mt0_4 : f32
        %unmt1_4 = arith.cmpf uno, %mt0_12, %mt0_12 : f32
        %ormt1_4 = arith.select %gtmt1_4, %mt0_12, %mt0_4 : f32
        %mt1_4 = arith.select %unmt1_4, %mt0_12, %ormt1_4 : f32
        %gtmt1_5 = arith.cmpf ogt, %mt0_13, %mt0_5 : f32
        %unmt1_5 = arith.cmpf uno, %mt0_13, %mt0_13 : f32
        %ormt1_5 = arith.select %gtmt1_5, %mt0_13, %mt0_5 : f32
        %mt1_5 = arith.select %unmt1_5, %mt0_13, %ormt1_5 : f32
        %gtmt1_6 = arith.cmpf ogt, %mt0_14, %mt0_6 : f32
        %unmt1_6 = arith.cmpf uno, %mt0_14, %mt0_14 : f32
        %ormt1_6 = arith.select %gtmt1_6, %mt0_14, %mt0_6 : f32
        %mt1_6 = arith.select %unmt1_6, %mt0_14, %ormt1_6 : f32
        %gtmt1_7 = arith.cmpf ogt, %mt0_15, %mt0_7 : f32
        %unmt1_7 = arith.cmpf uno, %mt0_15, %mt0_15 : f32
        %ormt1_7 = arith.select %gtmt1_7, %mt0_15, %mt0_7 : f32
        %mt1_7 = arith.select %unmt1_7, %mt0_15, %ormt1_7 : f32
        %gtmt2_0 = arith.cmpf ogt, %mt1_4, %mt1_0 : f32
        %unmt2_0 = arith.cmpf uno, %mt1_4, %mt1_4 : f32
        %ormt2_0 = arith.select %gtmt2_0, %mt1_4, %mt1_0 : f32
        %mt2_0 = arith.select %unmt2_0, %mt1_4, %ormt2_0 : f32
        %gtmt2_1 = arith.cmpf ogt, %mt1_5, %mt1_1 : f32
        %unmt2_1 = arith.cmpf uno, %mt1_5, %mt1_5 : f32
        %ormt2_1 = arith.select %gtmt2_1, %mt1_5, %mt1_1 : f32
        %mt2_1 = arith.select %unmt2_1, %mt1_5, %ormt2_1 : f32
        %gtmt2_2 = arith.cmpf ogt, %mt1_6, %mt1_2 : f32
        %unmt2_2 = arith.cmpf uno, %mt1_6, %mt1_6 : f32
        %ormt2_2 = arith.select %gtmt2_2, %mt1_6, %mt1_2 : f32
        %mt2_2 = arith.select %unmt2_2, %mt1_6, %ormt2_2 : f32
        %gtmt2_3 = arith.cmpf ogt, %mt1_7, %mt1_3 : f32
        %unmt2_3 = arith.cmpf uno, %mt1_7, %mt1_7 : f32
        %ormt2_3 = arith.select %gtmt2_3, %mt1_7, %mt1_3 : f32
        %mt2_3 = arith.select %unmt2_3, %mt1_7, %ormt2_3 : f32
        %gtmt3_0 = arith.cmpf ogt, %mt2_2, %mt2_0 : f32
        %unmt3_0 = arith.cmpf uno, %mt2_2, %mt2_2 : f32
        %ormt3_0 = arith.select %gtmt3_0, %mt2_2, %mt2_0 : f32
        %mt3_0 = arith.select %unmt3_0, %mt2_2, %ormt3_0 : f32
        %gtmt3_1 = arith.cmpf ogt, %mt2_3, %mt2_1 : f32
        %unmt3_1 = arith.cmpf uno, %mt2_3, %mt2_3 : f32
        %ormt3_1 = arith.select %gtmt3_1, %mt2_3, %mt2_1 : f32
        %mt3_1 = arith.select %unmt3_1, %mt2_3, %ormt3_1 : f32
        %gtmt4_0 = arith.cmpf ogt, %mt3_1, %mt3_0 : f32
        %unmt4_0 = arith.cmpf uno, %mt3_1, %mt3_1 : f32
        %ormt4_0 = arith.select %gtmt4_0, %mt3_1, %mt3_0 : f32
        %mt4_0 = arith.select %unmt4_0, %mt3_1, %ormt4_0 : f32
        %s0, %s1, %s2, %s3, %s4, %s5, %s6, %s7, %s8, %s9, %s10, %s11, %s12, %s13, %s14, %s15, %s16, %s17, %s18, %s19, %s20, %s21, %s22, %s23, %s24, %s25, %s26, %s27, %s28, %s29, %s30, %s31 = scf.for %qstep = %zero to %steps step %one iter_args(%b0 = %positive_zero, %b1 = %positive_zero, %b2 = %positive_zero, %b3 = %positive_zero, %b4 = %positive_zero, %b5 = %positive_zero, %b6 = %positive_zero, %b7 = %positive_zero, %b8 = %positive_zero, %b9 = %positive_zero, %b10 = %positive_zero, %b11 = %positive_zero, %b12 = %positive_zero, %b13 = %positive_zero, %b14 = %positive_zero, %b15 = %positive_zero, %b16 = %positive_zero, %b17 = %positive_zero, %b18 = %positive_zero, %b19 = %positive_zero, %b20 = %positive_zero, %b21 = %positive_zero, %b22 = %positive_zero, %b23 = %positive_zero, %b24 = %positive_zero, %b25 = %positive_zero, %b26 = %positive_zero, %b27 = %positive_zero, %b28 = %positive_zero, %b29 = %positive_zero, %b30 = %positive_zero, %b31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %iq0_0 = arith.addi %qstep_base, %col0 : index
          %vq0_0 = memref.load %x[%iq0_0] : memref<268435456xf32>
          %dq0_0 = arith.subf %vq0_0, %mt4_0 : f32
          %eq0_0 = math.exp %dq0_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq0_0 = arith.addf %b0, %eq0_0 : f32
          %iq1_0 = arith.addi %qstep_base, %col1 : index
          %vq1_0 = memref.load %x[%iq1_0] : memref<268435456xf32>
          %dq1_0 = arith.subf %vq1_0, %mt4_0 : f32
          %eq1_0 = math.exp %dq1_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq1_0 = arith.addf %b1, %eq1_0 : f32
          %iq2_0 = arith.addi %qstep_base, %col2 : index
          %vq2_0 = memref.load %x[%iq2_0] : memref<268435456xf32>
          %dq2_0 = arith.subf %vq2_0, %mt4_0 : f32
          %eq2_0 = math.exp %dq2_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq2_0 = arith.addf %b2, %eq2_0 : f32
          %iq3_0 = arith.addi %qstep_base, %col3 : index
          %vq3_0 = memref.load %x[%iq3_0] : memref<268435456xf32>
          %dq3_0 = arith.subf %vq3_0, %mt4_0 : f32
          %eq3_0 = math.exp %dq3_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq3_0 = arith.addf %b3, %eq3_0 : f32
          %iq4_0 = arith.addi %qstep_base, %col4 : index
          %vq4_0 = memref.load %x[%iq4_0] : memref<268435456xf32>
          %dq4_0 = arith.subf %vq4_0, %mt4_0 : f32
          %eq4_0 = math.exp %dq4_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq4_0 = arith.addf %b4, %eq4_0 : f32
          %iq5_0 = arith.addi %qstep_base, %col5 : index
          %vq5_0 = memref.load %x[%iq5_0] : memref<268435456xf32>
          %dq5_0 = arith.subf %vq5_0, %mt4_0 : f32
          %eq5_0 = math.exp %dq5_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq5_0 = arith.addf %b5, %eq5_0 : f32
          %iq6_0 = arith.addi %qstep_base, %col6 : index
          %vq6_0 = memref.load %x[%iq6_0] : memref<268435456xf32>
          %dq6_0 = arith.subf %vq6_0, %mt4_0 : f32
          %eq6_0 = math.exp %dq6_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq6_0 = arith.addf %b6, %eq6_0 : f32
          %iq7_0 = arith.addi %qstep_base, %col7 : index
          %vq7_0 = memref.load %x[%iq7_0] : memref<268435456xf32>
          %dq7_0 = arith.subf %vq7_0, %mt4_0 : f32
          %eq7_0 = math.exp %dq7_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq7_0 = arith.addf %b7, %eq7_0 : f32
          %iq8_0 = arith.addi %qstep_base, %col8 : index
          %vq8_0 = memref.load %x[%iq8_0] : memref<268435456xf32>
          %dq8_0 = arith.subf %vq8_0, %mt4_0 : f32
          %eq8_0 = math.exp %dq8_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq8_0 = arith.addf %b8, %eq8_0 : f32
          %iq9_0 = arith.addi %qstep_base, %col9 : index
          %vq9_0 = memref.load %x[%iq9_0] : memref<268435456xf32>
          %dq9_0 = arith.subf %vq9_0, %mt4_0 : f32
          %eq9_0 = math.exp %dq9_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq9_0 = arith.addf %b9, %eq9_0 : f32
          %iq10_0 = arith.addi %qstep_base, %col10 : index
          %vq10_0 = memref.load %x[%iq10_0] : memref<268435456xf32>
          %dq10_0 = arith.subf %vq10_0, %mt4_0 : f32
          %eq10_0 = math.exp %dq10_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq10_0 = arith.addf %b10, %eq10_0 : f32
          %iq11_0 = arith.addi %qstep_base, %col11 : index
          %vq11_0 = memref.load %x[%iq11_0] : memref<268435456xf32>
          %dq11_0 = arith.subf %vq11_0, %mt4_0 : f32
          %eq11_0 = math.exp %dq11_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq11_0 = arith.addf %b11, %eq11_0 : f32
          %iq12_0 = arith.addi %qstep_base, %col12 : index
          %vq12_0 = memref.load %x[%iq12_0] : memref<268435456xf32>
          %dq12_0 = arith.subf %vq12_0, %mt4_0 : f32
          %eq12_0 = math.exp %dq12_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq12_0 = arith.addf %b12, %eq12_0 : f32
          %iq13_0 = arith.addi %qstep_base, %col13 : index
          %vq13_0 = memref.load %x[%iq13_0] : memref<268435456xf32>
          %dq13_0 = arith.subf %vq13_0, %mt4_0 : f32
          %eq13_0 = math.exp %dq13_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq13_0 = arith.addf %b13, %eq13_0 : f32
          %iq14_0 = arith.addi %qstep_base, %col14 : index
          %vq14_0 = memref.load %x[%iq14_0] : memref<268435456xf32>
          %dq14_0 = arith.subf %vq14_0, %mt4_0 : f32
          %eq14_0 = math.exp %dq14_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq14_0 = arith.addf %b14, %eq14_0 : f32
          %iq15_0 = arith.addi %qstep_base, %col15 : index
          %vq15_0 = memref.load %x[%iq15_0] : memref<268435456xf32>
          %dq15_0 = arith.subf %vq15_0, %mt4_0 : f32
          %eq15_0 = math.exp %dq15_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq15_0 = arith.addf %b15, %eq15_0 : f32
          %iq16_0 = arith.addi %qstep_base, %col16 : index
          %vq16_0 = memref.load %x[%iq16_0] : memref<268435456xf32>
          %dq16_0 = arith.subf %vq16_0, %mt4_0 : f32
          %eq16_0 = math.exp %dq16_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq16_0 = arith.addf %b16, %eq16_0 : f32
          %iq17_0 = arith.addi %qstep_base, %col17 : index
          %vq17_0 = memref.load %x[%iq17_0] : memref<268435456xf32>
          %dq17_0 = arith.subf %vq17_0, %mt4_0 : f32
          %eq17_0 = math.exp %dq17_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq17_0 = arith.addf %b17, %eq17_0 : f32
          %iq18_0 = arith.addi %qstep_base, %col18 : index
          %vq18_0 = memref.load %x[%iq18_0] : memref<268435456xf32>
          %dq18_0 = arith.subf %vq18_0, %mt4_0 : f32
          %eq18_0 = math.exp %dq18_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq18_0 = arith.addf %b18, %eq18_0 : f32
          %iq19_0 = arith.addi %qstep_base, %col19 : index
          %vq19_0 = memref.load %x[%iq19_0] : memref<268435456xf32>
          %dq19_0 = arith.subf %vq19_0, %mt4_0 : f32
          %eq19_0 = math.exp %dq19_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq19_0 = arith.addf %b19, %eq19_0 : f32
          %iq20_0 = arith.addi %qstep_base, %col20 : index
          %vq20_0 = memref.load %x[%iq20_0] : memref<268435456xf32>
          %dq20_0 = arith.subf %vq20_0, %mt4_0 : f32
          %eq20_0 = math.exp %dq20_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq20_0 = arith.addf %b20, %eq20_0 : f32
          %iq21_0 = arith.addi %qstep_base, %col21 : index
          %vq21_0 = memref.load %x[%iq21_0] : memref<268435456xf32>
          %dq21_0 = arith.subf %vq21_0, %mt4_0 : f32
          %eq21_0 = math.exp %dq21_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq21_0 = arith.addf %b21, %eq21_0 : f32
          %iq22_0 = arith.addi %qstep_base, %col22 : index
          %vq22_0 = memref.load %x[%iq22_0] : memref<268435456xf32>
          %dq22_0 = arith.subf %vq22_0, %mt4_0 : f32
          %eq22_0 = math.exp %dq22_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq22_0 = arith.addf %b22, %eq22_0 : f32
          %iq23_0 = arith.addi %qstep_base, %col23 : index
          %vq23_0 = memref.load %x[%iq23_0] : memref<268435456xf32>
          %dq23_0 = arith.subf %vq23_0, %mt4_0 : f32
          %eq23_0 = math.exp %dq23_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq23_0 = arith.addf %b23, %eq23_0 : f32
          %iq24_0 = arith.addi %qstep_base, %col24 : index
          %vq24_0 = memref.load %x[%iq24_0] : memref<268435456xf32>
          %dq24_0 = arith.subf %vq24_0, %mt4_0 : f32
          %eq24_0 = math.exp %dq24_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq24_0 = arith.addf %b24, %eq24_0 : f32
          %iq25_0 = arith.addi %qstep_base, %col25 : index
          %vq25_0 = memref.load %x[%iq25_0] : memref<268435456xf32>
          %dq25_0 = arith.subf %vq25_0, %mt4_0 : f32
          %eq25_0 = math.exp %dq25_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq25_0 = arith.addf %b25, %eq25_0 : f32
          %iq26_0 = arith.addi %qstep_base, %col26 : index
          %vq26_0 = memref.load %x[%iq26_0] : memref<268435456xf32>
          %dq26_0 = arith.subf %vq26_0, %mt4_0 : f32
          %eq26_0 = math.exp %dq26_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq26_0 = arith.addf %b26, %eq26_0 : f32
          %iq27_0 = arith.addi %qstep_base, %col27 : index
          %vq27_0 = memref.load %x[%iq27_0] : memref<268435456xf32>
          %dq27_0 = arith.subf %vq27_0, %mt4_0 : f32
          %eq27_0 = math.exp %dq27_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq27_0 = arith.addf %b27, %eq27_0 : f32
          %iq28_0 = arith.addi %qstep_base, %col28 : index
          %vq28_0 = memref.load %x[%iq28_0] : memref<268435456xf32>
          %dq28_0 = arith.subf %vq28_0, %mt4_0 : f32
          %eq28_0 = math.exp %dq28_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq28_0 = arith.addf %b28, %eq28_0 : f32
          %iq29_0 = arith.addi %qstep_base, %col29 : index
          %vq29_0 = memref.load %x[%iq29_0] : memref<268435456xf32>
          %dq29_0 = arith.subf %vq29_0, %mt4_0 : f32
          %eq29_0 = math.exp %dq29_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq29_0 = arith.addf %b29, %eq29_0 : f32
          %iq30_0 = arith.addi %qstep_base, %col30 : index
          %vq30_0 = memref.load %x[%iq30_0] : memref<268435456xf32>
          %dq30_0 = arith.subf %vq30_0, %mt4_0 : f32
          %eq30_0 = math.exp %dq30_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq30_0 = arith.addf %b30, %eq30_0 : f32
          %iq31_0 = arith.addi %qstep_base, %col31 : index
          %vq31_0 = memref.load %x[%iq31_0] : memref<268435456xf32>
          %dq31_0 = arith.subf %vq31_0, %mt4_0 : f32
          %eq31_0 = math.exp %dq31_0 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %nq31_0 = arith.addf %b31, %eq31_0 : f32
          scf.yield %nq0_0, %nq1_0, %nq2_0, %nq3_0, %nq4_0, %nq5_0, %nq6_0, %nq7_0, %nq8_0, %nq9_0, %nq10_0, %nq11_0, %nq12_0, %nq13_0, %nq14_0, %nq15_0, %nq16_0, %nq17_0, %nq18_0, %nq19_0, %nq20_0, %nq21_0, %nq22_0, %nq23_0, %nq24_0, %nq25_0, %nq26_0, %nq27_0, %nq28_0, %nq29_0, %nq30_0, %nq31_0 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "loop0.0.1"}
        %st0_0 = arith.addf %s0, %s16 : f32
        %st0_1 = arith.addf %s1, %s17 : f32
        %st0_2 = arith.addf %s2, %s18 : f32
        %st0_3 = arith.addf %s3, %s19 : f32
        %st0_4 = arith.addf %s4, %s20 : f32
        %st0_5 = arith.addf %s5, %s21 : f32
        %st0_6 = arith.addf %s6, %s22 : f32
        %st0_7 = arith.addf %s7, %s23 : f32
        %st0_8 = arith.addf %s8, %s24 : f32
        %st0_9 = arith.addf %s9, %s25 : f32
        %st0_10 = arith.addf %s10, %s26 : f32
        %st0_11 = arith.addf %s11, %s27 : f32
        %st0_12 = arith.addf %s12, %s28 : f32
        %st0_13 = arith.addf %s13, %s29 : f32
        %st0_14 = arith.addf %s14, %s30 : f32
        %st0_15 = arith.addf %s15, %s31 : f32
        %st1_0 = arith.addf %st0_0, %st0_8 : f32
        %st1_1 = arith.addf %st0_1, %st0_9 : f32
        %st1_2 = arith.addf %st0_2, %st0_10 : f32
        %st1_3 = arith.addf %st0_3, %st0_11 : f32
        %st1_4 = arith.addf %st0_4, %st0_12 : f32
        %st1_5 = arith.addf %st0_5, %st0_13 : f32
        %st1_6 = arith.addf %st0_6, %st0_14 : f32
        %st1_7 = arith.addf %st0_7, %st0_15 : f32
        %st2_0 = arith.addf %st1_0, %st1_4 : f32
        %st2_1 = arith.addf %st1_1, %st1_5 : f32
        %st2_2 = arith.addf %st1_2, %st1_6 : f32
        %st2_3 = arith.addf %st1_3, %st1_7 : f32
        %st3_0 = arith.addf %st2_0, %st2_2 : f32
        %st3_1 = arith.addf %st2_1, %st2_3 : f32
        %st4_0 = arith.addf %st3_0, %st3_1 : f32
        %inverse = arith.divf %unit, %st4_0 : f32
        %index = arith.addi %base, %column : index
        %xv = memref.load %x[%index] : memref<268435456xf32>
        %difference = arith.subf %xv, %mt4_0 : f32
        %numerator = math.exp %difference {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %q = arith.mulf %numerator, %inverse : f32
        memref.store %q, %y[%index] : memref<268435456xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @l3_bmm_sub(%A: memref<268435456xf32>, %B: memref<50331648xf32>, %C: memref<50331648xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %batches = arith.constant 1024 : index
    %N = arith.constant 96 : index
    %K = arith.constant 512 : index
    %MN = arith.constant 49152 : index
    %P = arith.constant 512 : index
    %Q = arith.constant 512 : index
    %SA = arith.constant 262144 : index
    %SB = arith.constant 49152 : index
    %SC = arith.constant 49152 : index
    %init = arith.constant 0.0 : f32
    scf.for %b = %zero to %batches step %one {
      %a_batch = arith.muli %b, %SA : index
      %c_batch = arith.muli %b, %SC : index
      %b_batch = arith.muli %b, %SB : index
      scf.for %mn = %zero to %MN step %one {
        %m = arith.divui %mn, %N : index
        %n = arith.remui %mn, %N : index
        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {
          %mp = arith.muli %m, %P : index
          %a_in = arith.addi %mp, %k : index
          %a_at = arith.addi %a_batch, %a_in : index
          %kn = arith.muli %k, %N : index
          %b_in = arith.addi %kn, %n : index
          %b_at = arith.addi %b_batch, %b_in : index
          %x = memref.load %A[%a_at] : memref<268435456xf32>
          %y = memref.load %B[%b_at] : memref<50331648xf32>
          %next = math.fma %x, %y, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_at = arith.addi %c_batch, %mn : index
        memref.store %dot, %C[%c_at] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_4(%buf0: memref<50331648xf32>, %buf1: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c96 = arith.constant 96 : index
    %c128 = arith.constant 128 : index
    %c512 = arith.constant 512 : index
    %c768 = arith.constant 768 : index
    %c49152 = arith.constant 49152 : index
    %c393216 = arith.constant 393216 : index
    scf.for %i = %zero to %count step %one {
      %a0_q3 = arith.addi %i, %zero : index
      %a0_c3 = arith.remui %a0_q3, %c96 : index
      %a0_t3 = arith.muli %a0_c3, %c1 : index
      %a0_q2 = arith.divui %i, %c96 : index
      %a0_c2 = arith.remui %a0_q2, %c8 : index
      %a0_t2 = arith.muli %a0_c2, %c49152 : index
      %a0_q1 = arith.divui %i, %c768 : index
      %a0_c1 = arith.remui %a0_q1, %c512 : index
      %a0_t1 = arith.muli %a0_c1, %c96 : index
      %a0_q0 = arith.divui %i, %c393216 : index
      %a0_c0 = arith.remui %a0_q0, %c128 : index
      %a0_t0 = arith.muli %a0_c0, %c393216 : index
      %a0_s0 = arith.addi %a0_t3, %a0_t2 : index
      %a0_s1 = arith.addi %a0_s0, %a0_t1 : index
      %a0_s2 = arith.addi %a0_s1, %a0_t0 : index
      %x0 = memref.load %buf0[%a0_s2] : memref<50331648xf32>
      memref.store %x0, %buf1[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<50331648xf32>, %b: memref<589824xf32>, %c: memref<50331648xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<589824xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_5(%buf0: memref<50331648xf32>, %buf1: memref<50331648xf32>, %buf2: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<50331648xf32>
      %x1 = memref.load %buf1[%i] : memref<50331648xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<50331648xf32>, %b: memref<2359296xf32>, %c: memref<201326592xf32>, %bias: memref<3072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 768 : index
    %n = arith.constant 3072 : index
    %pb = arith.constant 768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<50331648xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<3072xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<201326592xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_6(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_7(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %p_s = arith.mulf %x0, %x0 : f32
      %r = arith.mulf %p_s, %x0 : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_8(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3D372713 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_9(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %buf2: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %x1 = memref.load %buf1[%i] : memref<201326592xf32>
      %r = arith.addf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_10(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F4C422A : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_11(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f0 = arith.constant 0x00000000 : f32
    %f1 = arith.constant 0x3F800000 : f32
    %f2 = arith.constant 0x40000000 : f32
    %fm2 = arith.constant 0xC0000000 : f32
    %fm1 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %t_n = arith.cmpf ogt, %f0, %x0 : f32
      %t_d = arith.mulf %x0, %f2 : f32
      %t_m = arith.mulf %x0, %fm2 : f32
      %t_t = arith.select %t_n, %t_d, %t_m : f32
      %t_e = math.exp %t_t {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %t_a = arith.subf %f1, %t_e : f32
      %t_b = arith.addf %f1, %t_e : f32
      %t_q = arith.divf %t_a, %t_b : f32
      %t_f = arith.mulf %t_q, %fm1 : f32
      %r = arith.select %t_n, %t_f, %t_q : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_12(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %r = arith.addf %x0, %scalar : f32
      memref.store %r, %buf1[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op_13(%buf0: memref<201326592xf32>, %buf1: memref<201326592xf32>, %buf2: memref<201326592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<201326592xf32>
      %x1 = memref.load %buf1[%i] : memref<201326592xf32>
      %r = arith.mulf %x0, %x1 : f32
      memref.store %r, %buf2[%i] : memref<201326592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<201326592xf32>, %b: memref<2359296xf32>, %c: memref<50331648xf32>, %bias: memref<768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 3072 : index
    %n = arith.constant 768 : index
    %pb = arith.constant 3072 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    %lit00000000 = arith.constant 0x00000000 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<201326592xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_z = arith.addf %lit00000000, %dot : f32
        %e_b = memref.load %bias[%column] : memref<768xf32>
        %e_v = arith.addf %e_z, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<50331648xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
