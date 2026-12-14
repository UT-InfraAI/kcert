module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %weight: memref<67108864xf32>, %bias: memref<8192xf32>, %extra: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %gemm_rows: index, %gemm_k: index, %norm_rows: index) {
    %c8192 = arith.constant 8192 : index
    %gemm = memref.alloc() : memref<8388608xf32>
    func.call @gemm(%x, %weight, %gemm, %gemm_rows, %c8192, %gemm_k) {kcert.stage = "gemm"} : (memref<8388608xf32>, memref<67108864xf32>, memref<8388608xf32>, index, index, index) -> ()
    func.call @warp_norm(%gemm, %extra, %bias, %gamma, %beta, %out, %norm_rows) {kcert.stage = "warp_norm"} : (memref<8388608xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8388608xf32>, index) -> ()
    return
  }

  func.func @gemm(%a: memref<8388608xf32>, %b: memref<67108864xf32>, %c: memref<8388608xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 8192 : index
    %n = arith.constant 8192 : index
    %pb = arith.constant 8192 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<8388608xf32>
          %bv = memref.load %b[%b_index] : memref<67108864xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8388608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @warp_norm(%gemm: memref<8388608xf32>, %extra: memref<8192xf32>, %bias: memref<8192xf32>, %gamma: memref<8192xf32>, %beta: memref<8192xf32>, %out: memref<8388608xf32>, %ln_rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 32 : index
    %steps = arith.constant 1 : index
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
    %k_channels = arith.constant 8192 : index
    %affine_size = arith.constant 8192 : index
    %width_word = arith.constant 0x42000000 : f32
    %positive_zero = arith.constant 0x00000000 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    scf.for %row = %zero to %ln_rows step %one {
      %base = arith.muli %row, %columns : index
      scf.for %column = %zero to %columns step %one {
        %sresult0, %sresult1, %sresult2, %sresult3, %sresult4, %sresult5, %sresult6, %sresult7, %sresult8, %sresult9, %sresult10, %sresult11, %sresult12, %sresult13, %sresult14, %sresult15, %sresult16, %sresult17, %sresult18, %sresult19, %sresult20, %sresult21, %sresult22, %sresult23, %sresult24, %sresult25, %sresult26, %sresult27, %sresult28, %sresult29, %sresult30, %sresult31 = scf.for %sstep = %zero to %steps step %one iter_args(%scarry0 = %positive_zero, %scarry1 = %positive_zero, %scarry2 = %positive_zero, %scarry3 = %positive_zero, %scarry4 = %positive_zero, %scarry5 = %positive_zero, %scarry6 = %positive_zero, %scarry7 = %positive_zero, %scarry8 = %positive_zero, %scarry9 = %positive_zero, %scarry10 = %positive_zero, %scarry11 = %positive_zero, %scarry12 = %positive_zero, %scarry13 = %positive_zero, %scarry14 = %positive_zero, %scarry15 = %positive_zero, %scarry16 = %positive_zero, %scarry17 = %positive_zero, %scarry18 = %positive_zero, %scarry19 = %positive_zero, %scarry20 = %positive_zero, %scarry21 = %positive_zero, %scarry22 = %positive_zero, %scarry23 = %positive_zero, %scarry24 = %positive_zero, %scarry25 = %positive_zero, %scarry26 = %positive_zero, %scarry27 = %positive_zero, %scarry28 = %positive_zero, %scarry29 = %positive_zero, %scarry30 = %positive_zero, %scarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %soffset = arith.muli %sstep, %step_pitch : index
          %sstep_base = arith.addi %base, %soffset : index
          %sindex0 = arith.addi %sstep_base, %col0 : index
          %elem_w1 = memref.load %gemm[%sindex0] : memref<8388608xf32>
          %elem_col2 = arith.remui %sindex0, %k_channels : index
          %elem_w3 = memref.load %bias[%elem_col2] : memref<8192xf32>
          %elem_v4 = arith.addf %elem_w1, %elem_w3 : f32
          %elem_w5 = memref.load %extra[%elem_col2] : memref<8192xf32>
          %elem_v6 = arith.addf %elem_v4, %elem_w5 : f32
          %elem_p7 = arith.cmpf ole, %elem_v6, %fbf800000 : f32
          %elem_v8 = arith.select %elem_p7, %fbf800000, %elem_v6 : f32
          %elem_p9 = arith.cmpf ole, %f3f800000, %elem_v8 : f32
          %elem_v10 = arith.select %elem_p9, %f3f800000, %elem_v8 : f32
          %elem_mx11 = math.exp %elem_v10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms12 = math.log1p %elem_mx11 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg13 = arith.cmpf ogt, %f00000000, %elem_ms12 : f32
          %elem_td14 = arith.mulf %elem_ms12, %f40000000 : f32
          %elem_tm15 = arith.mulf %elem_ms12, %fc0000000 : f32
          %elem_tt16 = arith.select %elem_tneg13, %elem_td14, %elem_tm15 : f32
          %elem_tx17 = math.exp %elem_tt16 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn18 = arith.subf %f3f800000, %elem_tx17 : f32
          %elem_tden19 = arith.addf %f3f800000, %elem_tx17 : f32
          %elem_tq20 = arith.divf %elem_tn18, %elem_tden19 : f32
          %elem_tf21 = arith.mulf %elem_tq20, %fbf800000 : f32
          %elem_th22 = arith.select %elem_tneg13, %elem_tf21, %elem_tq20 : f32
          %elem_mish23 = arith.mulf %elem_v10, %elem_th22 : f32
          %snext0 = arith.addf %scarry0, %elem_mish23 : f32
          %sindex1 = arith.addi %sstep_base, %col1 : index
          %elem_w24 = memref.load %gemm[%sindex1] : memref<8388608xf32>
          %elem_col25 = arith.remui %sindex1, %k_channels : index
          %elem_w26 = memref.load %bias[%elem_col25] : memref<8192xf32>
          %elem_v27 = arith.addf %elem_w24, %elem_w26 : f32
          %elem_w28 = memref.load %extra[%elem_col25] : memref<8192xf32>
          %elem_v29 = arith.addf %elem_v27, %elem_w28 : f32
          %elem_p30 = arith.cmpf ole, %elem_v29, %fbf800000 : f32
          %elem_v31 = arith.select %elem_p30, %fbf800000, %elem_v29 : f32
          %elem_p32 = arith.cmpf ole, %f3f800000, %elem_v31 : f32
          %elem_v33 = arith.select %elem_p32, %f3f800000, %elem_v31 : f32
          %elem_mx34 = math.exp %elem_v33 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms35 = math.log1p %elem_mx34 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg36 = arith.cmpf ogt, %f00000000, %elem_ms35 : f32
          %elem_td37 = arith.mulf %elem_ms35, %f40000000 : f32
          %elem_tm38 = arith.mulf %elem_ms35, %fc0000000 : f32
          %elem_tt39 = arith.select %elem_tneg36, %elem_td37, %elem_tm38 : f32
          %elem_tx40 = math.exp %elem_tt39 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn41 = arith.subf %f3f800000, %elem_tx40 : f32
          %elem_tden42 = arith.addf %f3f800000, %elem_tx40 : f32
          %elem_tq43 = arith.divf %elem_tn41, %elem_tden42 : f32
          %elem_tf44 = arith.mulf %elem_tq43, %fbf800000 : f32
          %elem_th45 = arith.select %elem_tneg36, %elem_tf44, %elem_tq43 : f32
          %elem_mish46 = arith.mulf %elem_v33, %elem_th45 : f32
          %snext1 = arith.addf %scarry1, %elem_mish46 : f32
          %sindex2 = arith.addi %sstep_base, %col2 : index
          %elem_w47 = memref.load %gemm[%sindex2] : memref<8388608xf32>
          %elem_col48 = arith.remui %sindex2, %k_channels : index
          %elem_w49 = memref.load %bias[%elem_col48] : memref<8192xf32>
          %elem_v50 = arith.addf %elem_w47, %elem_w49 : f32
          %elem_w51 = memref.load %extra[%elem_col48] : memref<8192xf32>
          %elem_v52 = arith.addf %elem_v50, %elem_w51 : f32
          %elem_p53 = arith.cmpf ole, %elem_v52, %fbf800000 : f32
          %elem_v54 = arith.select %elem_p53, %fbf800000, %elem_v52 : f32
          %elem_p55 = arith.cmpf ole, %f3f800000, %elem_v54 : f32
          %elem_v56 = arith.select %elem_p55, %f3f800000, %elem_v54 : f32
          %elem_mx57 = math.exp %elem_v56 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms58 = math.log1p %elem_mx57 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg59 = arith.cmpf ogt, %f00000000, %elem_ms58 : f32
          %elem_td60 = arith.mulf %elem_ms58, %f40000000 : f32
          %elem_tm61 = arith.mulf %elem_ms58, %fc0000000 : f32
          %elem_tt62 = arith.select %elem_tneg59, %elem_td60, %elem_tm61 : f32
          %elem_tx63 = math.exp %elem_tt62 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn64 = arith.subf %f3f800000, %elem_tx63 : f32
          %elem_tden65 = arith.addf %f3f800000, %elem_tx63 : f32
          %elem_tq66 = arith.divf %elem_tn64, %elem_tden65 : f32
          %elem_tf67 = arith.mulf %elem_tq66, %fbf800000 : f32
          %elem_th68 = arith.select %elem_tneg59, %elem_tf67, %elem_tq66 : f32
          %elem_mish69 = arith.mulf %elem_v56, %elem_th68 : f32
          %snext2 = arith.addf %scarry2, %elem_mish69 : f32
          %sindex3 = arith.addi %sstep_base, %col3 : index
          %elem_w70 = memref.load %gemm[%sindex3] : memref<8388608xf32>
          %elem_col71 = arith.remui %sindex3, %k_channels : index
          %elem_w72 = memref.load %bias[%elem_col71] : memref<8192xf32>
          %elem_v73 = arith.addf %elem_w70, %elem_w72 : f32
          %elem_w74 = memref.load %extra[%elem_col71] : memref<8192xf32>
          %elem_v75 = arith.addf %elem_v73, %elem_w74 : f32
          %elem_p76 = arith.cmpf ole, %elem_v75, %fbf800000 : f32
          %elem_v77 = arith.select %elem_p76, %fbf800000, %elem_v75 : f32
          %elem_p78 = arith.cmpf ole, %f3f800000, %elem_v77 : f32
          %elem_v79 = arith.select %elem_p78, %f3f800000, %elem_v77 : f32
          %elem_mx80 = math.exp %elem_v79 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms81 = math.log1p %elem_mx80 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg82 = arith.cmpf ogt, %f00000000, %elem_ms81 : f32
          %elem_td83 = arith.mulf %elem_ms81, %f40000000 : f32
          %elem_tm84 = arith.mulf %elem_ms81, %fc0000000 : f32
          %elem_tt85 = arith.select %elem_tneg82, %elem_td83, %elem_tm84 : f32
          %elem_tx86 = math.exp %elem_tt85 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn87 = arith.subf %f3f800000, %elem_tx86 : f32
          %elem_tden88 = arith.addf %f3f800000, %elem_tx86 : f32
          %elem_tq89 = arith.divf %elem_tn87, %elem_tden88 : f32
          %elem_tf90 = arith.mulf %elem_tq89, %fbf800000 : f32
          %elem_th91 = arith.select %elem_tneg82, %elem_tf90, %elem_tq89 : f32
          %elem_mish92 = arith.mulf %elem_v79, %elem_th91 : f32
          %snext3 = arith.addf %scarry3, %elem_mish92 : f32
          %sindex4 = arith.addi %sstep_base, %col4 : index
          %elem_w93 = memref.load %gemm[%sindex4] : memref<8388608xf32>
          %elem_col94 = arith.remui %sindex4, %k_channels : index
          %elem_w95 = memref.load %bias[%elem_col94] : memref<8192xf32>
          %elem_v96 = arith.addf %elem_w93, %elem_w95 : f32
          %elem_w97 = memref.load %extra[%elem_col94] : memref<8192xf32>
          %elem_v98 = arith.addf %elem_v96, %elem_w97 : f32
          %elem_p99 = arith.cmpf ole, %elem_v98, %fbf800000 : f32
          %elem_v100 = arith.select %elem_p99, %fbf800000, %elem_v98 : f32
          %elem_p101 = arith.cmpf ole, %f3f800000, %elem_v100 : f32
          %elem_v102 = arith.select %elem_p101, %f3f800000, %elem_v100 : f32
          %elem_mx103 = math.exp %elem_v102 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms104 = math.log1p %elem_mx103 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg105 = arith.cmpf ogt, %f00000000, %elem_ms104 : f32
          %elem_td106 = arith.mulf %elem_ms104, %f40000000 : f32
          %elem_tm107 = arith.mulf %elem_ms104, %fc0000000 : f32
          %elem_tt108 = arith.select %elem_tneg105, %elem_td106, %elem_tm107 : f32
          %elem_tx109 = math.exp %elem_tt108 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn110 = arith.subf %f3f800000, %elem_tx109 : f32
          %elem_tden111 = arith.addf %f3f800000, %elem_tx109 : f32
          %elem_tq112 = arith.divf %elem_tn110, %elem_tden111 : f32
          %elem_tf113 = arith.mulf %elem_tq112, %fbf800000 : f32
          %elem_th114 = arith.select %elem_tneg105, %elem_tf113, %elem_tq112 : f32
          %elem_mish115 = arith.mulf %elem_v102, %elem_th114 : f32
          %snext4 = arith.addf %scarry4, %elem_mish115 : f32
          %sindex5 = arith.addi %sstep_base, %col5 : index
          %elem_w116 = memref.load %gemm[%sindex5] : memref<8388608xf32>
          %elem_col117 = arith.remui %sindex5, %k_channels : index
          %elem_w118 = memref.load %bias[%elem_col117] : memref<8192xf32>
          %elem_v119 = arith.addf %elem_w116, %elem_w118 : f32
          %elem_w120 = memref.load %extra[%elem_col117] : memref<8192xf32>
          %elem_v121 = arith.addf %elem_v119, %elem_w120 : f32
          %elem_p122 = arith.cmpf ole, %elem_v121, %fbf800000 : f32
          %elem_v123 = arith.select %elem_p122, %fbf800000, %elem_v121 : f32
          %elem_p124 = arith.cmpf ole, %f3f800000, %elem_v123 : f32
          %elem_v125 = arith.select %elem_p124, %f3f800000, %elem_v123 : f32
          %elem_mx126 = math.exp %elem_v125 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms127 = math.log1p %elem_mx126 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg128 = arith.cmpf ogt, %f00000000, %elem_ms127 : f32
          %elem_td129 = arith.mulf %elem_ms127, %f40000000 : f32
          %elem_tm130 = arith.mulf %elem_ms127, %fc0000000 : f32
          %elem_tt131 = arith.select %elem_tneg128, %elem_td129, %elem_tm130 : f32
          %elem_tx132 = math.exp %elem_tt131 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn133 = arith.subf %f3f800000, %elem_tx132 : f32
          %elem_tden134 = arith.addf %f3f800000, %elem_tx132 : f32
          %elem_tq135 = arith.divf %elem_tn133, %elem_tden134 : f32
          %elem_tf136 = arith.mulf %elem_tq135, %fbf800000 : f32
          %elem_th137 = arith.select %elem_tneg128, %elem_tf136, %elem_tq135 : f32
          %elem_mish138 = arith.mulf %elem_v125, %elem_th137 : f32
          %snext5 = arith.addf %scarry5, %elem_mish138 : f32
          %sindex6 = arith.addi %sstep_base, %col6 : index
          %elem_w139 = memref.load %gemm[%sindex6] : memref<8388608xf32>
          %elem_col140 = arith.remui %sindex6, %k_channels : index
          %elem_w141 = memref.load %bias[%elem_col140] : memref<8192xf32>
          %elem_v142 = arith.addf %elem_w139, %elem_w141 : f32
          %elem_w143 = memref.load %extra[%elem_col140] : memref<8192xf32>
          %elem_v144 = arith.addf %elem_v142, %elem_w143 : f32
          %elem_p145 = arith.cmpf ole, %elem_v144, %fbf800000 : f32
          %elem_v146 = arith.select %elem_p145, %fbf800000, %elem_v144 : f32
          %elem_p147 = arith.cmpf ole, %f3f800000, %elem_v146 : f32
          %elem_v148 = arith.select %elem_p147, %f3f800000, %elem_v146 : f32
          %elem_mx149 = math.exp %elem_v148 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms150 = math.log1p %elem_mx149 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg151 = arith.cmpf ogt, %f00000000, %elem_ms150 : f32
          %elem_td152 = arith.mulf %elem_ms150, %f40000000 : f32
          %elem_tm153 = arith.mulf %elem_ms150, %fc0000000 : f32
          %elem_tt154 = arith.select %elem_tneg151, %elem_td152, %elem_tm153 : f32
          %elem_tx155 = math.exp %elem_tt154 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn156 = arith.subf %f3f800000, %elem_tx155 : f32
          %elem_tden157 = arith.addf %f3f800000, %elem_tx155 : f32
          %elem_tq158 = arith.divf %elem_tn156, %elem_tden157 : f32
          %elem_tf159 = arith.mulf %elem_tq158, %fbf800000 : f32
          %elem_th160 = arith.select %elem_tneg151, %elem_tf159, %elem_tq158 : f32
          %elem_mish161 = arith.mulf %elem_v148, %elem_th160 : f32
          %snext6 = arith.addf %scarry6, %elem_mish161 : f32
          %sindex7 = arith.addi %sstep_base, %col7 : index
          %elem_w162 = memref.load %gemm[%sindex7] : memref<8388608xf32>
          %elem_col163 = arith.remui %sindex7, %k_channels : index
          %elem_w164 = memref.load %bias[%elem_col163] : memref<8192xf32>
          %elem_v165 = arith.addf %elem_w162, %elem_w164 : f32
          %elem_w166 = memref.load %extra[%elem_col163] : memref<8192xf32>
          %elem_v167 = arith.addf %elem_v165, %elem_w166 : f32
          %elem_p168 = arith.cmpf ole, %elem_v167, %fbf800000 : f32
          %elem_v169 = arith.select %elem_p168, %fbf800000, %elem_v167 : f32
          %elem_p170 = arith.cmpf ole, %f3f800000, %elem_v169 : f32
          %elem_v171 = arith.select %elem_p170, %f3f800000, %elem_v169 : f32
          %elem_mx172 = math.exp %elem_v171 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms173 = math.log1p %elem_mx172 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg174 = arith.cmpf ogt, %f00000000, %elem_ms173 : f32
          %elem_td175 = arith.mulf %elem_ms173, %f40000000 : f32
          %elem_tm176 = arith.mulf %elem_ms173, %fc0000000 : f32
          %elem_tt177 = arith.select %elem_tneg174, %elem_td175, %elem_tm176 : f32
          %elem_tx178 = math.exp %elem_tt177 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn179 = arith.subf %f3f800000, %elem_tx178 : f32
          %elem_tden180 = arith.addf %f3f800000, %elem_tx178 : f32
          %elem_tq181 = arith.divf %elem_tn179, %elem_tden180 : f32
          %elem_tf182 = arith.mulf %elem_tq181, %fbf800000 : f32
          %elem_th183 = arith.select %elem_tneg174, %elem_tf182, %elem_tq181 : f32
          %elem_mish184 = arith.mulf %elem_v171, %elem_th183 : f32
          %snext7 = arith.addf %scarry7, %elem_mish184 : f32
          %sindex8 = arith.addi %sstep_base, %col8 : index
          %elem_w185 = memref.load %gemm[%sindex8] : memref<8388608xf32>
          %elem_col186 = arith.remui %sindex8, %k_channels : index
          %elem_w187 = memref.load %bias[%elem_col186] : memref<8192xf32>
          %elem_v188 = arith.addf %elem_w185, %elem_w187 : f32
          %elem_w189 = memref.load %extra[%elem_col186] : memref<8192xf32>
          %elem_v190 = arith.addf %elem_v188, %elem_w189 : f32
          %elem_p191 = arith.cmpf ole, %elem_v190, %fbf800000 : f32
          %elem_v192 = arith.select %elem_p191, %fbf800000, %elem_v190 : f32
          %elem_p193 = arith.cmpf ole, %f3f800000, %elem_v192 : f32
          %elem_v194 = arith.select %elem_p193, %f3f800000, %elem_v192 : f32
          %elem_mx195 = math.exp %elem_v194 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms196 = math.log1p %elem_mx195 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg197 = arith.cmpf ogt, %f00000000, %elem_ms196 : f32
          %elem_td198 = arith.mulf %elem_ms196, %f40000000 : f32
          %elem_tm199 = arith.mulf %elem_ms196, %fc0000000 : f32
          %elem_tt200 = arith.select %elem_tneg197, %elem_td198, %elem_tm199 : f32
          %elem_tx201 = math.exp %elem_tt200 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn202 = arith.subf %f3f800000, %elem_tx201 : f32
          %elem_tden203 = arith.addf %f3f800000, %elem_tx201 : f32
          %elem_tq204 = arith.divf %elem_tn202, %elem_tden203 : f32
          %elem_tf205 = arith.mulf %elem_tq204, %fbf800000 : f32
          %elem_th206 = arith.select %elem_tneg197, %elem_tf205, %elem_tq204 : f32
          %elem_mish207 = arith.mulf %elem_v194, %elem_th206 : f32
          %snext8 = arith.addf %scarry8, %elem_mish207 : f32
          %sindex9 = arith.addi %sstep_base, %col9 : index
          %elem_w208 = memref.load %gemm[%sindex9] : memref<8388608xf32>
          %elem_col209 = arith.remui %sindex9, %k_channels : index
          %elem_w210 = memref.load %bias[%elem_col209] : memref<8192xf32>
          %elem_v211 = arith.addf %elem_w208, %elem_w210 : f32
          %elem_w212 = memref.load %extra[%elem_col209] : memref<8192xf32>
          %elem_v213 = arith.addf %elem_v211, %elem_w212 : f32
          %elem_p214 = arith.cmpf ole, %elem_v213, %fbf800000 : f32
          %elem_v215 = arith.select %elem_p214, %fbf800000, %elem_v213 : f32
          %elem_p216 = arith.cmpf ole, %f3f800000, %elem_v215 : f32
          %elem_v217 = arith.select %elem_p216, %f3f800000, %elem_v215 : f32
          %elem_mx218 = math.exp %elem_v217 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms219 = math.log1p %elem_mx218 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg220 = arith.cmpf ogt, %f00000000, %elem_ms219 : f32
          %elem_td221 = arith.mulf %elem_ms219, %f40000000 : f32
          %elem_tm222 = arith.mulf %elem_ms219, %fc0000000 : f32
          %elem_tt223 = arith.select %elem_tneg220, %elem_td221, %elem_tm222 : f32
          %elem_tx224 = math.exp %elem_tt223 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn225 = arith.subf %f3f800000, %elem_tx224 : f32
          %elem_tden226 = arith.addf %f3f800000, %elem_tx224 : f32
          %elem_tq227 = arith.divf %elem_tn225, %elem_tden226 : f32
          %elem_tf228 = arith.mulf %elem_tq227, %fbf800000 : f32
          %elem_th229 = arith.select %elem_tneg220, %elem_tf228, %elem_tq227 : f32
          %elem_mish230 = arith.mulf %elem_v217, %elem_th229 : f32
          %snext9 = arith.addf %scarry9, %elem_mish230 : f32
          %sindex10 = arith.addi %sstep_base, %col10 : index
          %elem_w231 = memref.load %gemm[%sindex10] : memref<8388608xf32>
          %elem_col232 = arith.remui %sindex10, %k_channels : index
          %elem_w233 = memref.load %bias[%elem_col232] : memref<8192xf32>
          %elem_v234 = arith.addf %elem_w231, %elem_w233 : f32
          %elem_w235 = memref.load %extra[%elem_col232] : memref<8192xf32>
          %elem_v236 = arith.addf %elem_v234, %elem_w235 : f32
          %elem_p237 = arith.cmpf ole, %elem_v236, %fbf800000 : f32
          %elem_v238 = arith.select %elem_p237, %fbf800000, %elem_v236 : f32
          %elem_p239 = arith.cmpf ole, %f3f800000, %elem_v238 : f32
          %elem_v240 = arith.select %elem_p239, %f3f800000, %elem_v238 : f32
          %elem_mx241 = math.exp %elem_v240 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms242 = math.log1p %elem_mx241 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg243 = arith.cmpf ogt, %f00000000, %elem_ms242 : f32
          %elem_td244 = arith.mulf %elem_ms242, %f40000000 : f32
          %elem_tm245 = arith.mulf %elem_ms242, %fc0000000 : f32
          %elem_tt246 = arith.select %elem_tneg243, %elem_td244, %elem_tm245 : f32
          %elem_tx247 = math.exp %elem_tt246 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn248 = arith.subf %f3f800000, %elem_tx247 : f32
          %elem_tden249 = arith.addf %f3f800000, %elem_tx247 : f32
          %elem_tq250 = arith.divf %elem_tn248, %elem_tden249 : f32
          %elem_tf251 = arith.mulf %elem_tq250, %fbf800000 : f32
          %elem_th252 = arith.select %elem_tneg243, %elem_tf251, %elem_tq250 : f32
          %elem_mish253 = arith.mulf %elem_v240, %elem_th252 : f32
          %snext10 = arith.addf %scarry10, %elem_mish253 : f32
          %sindex11 = arith.addi %sstep_base, %col11 : index
          %elem_w254 = memref.load %gemm[%sindex11] : memref<8388608xf32>
          %elem_col255 = arith.remui %sindex11, %k_channels : index
          %elem_w256 = memref.load %bias[%elem_col255] : memref<8192xf32>
          %elem_v257 = arith.addf %elem_w254, %elem_w256 : f32
          %elem_w258 = memref.load %extra[%elem_col255] : memref<8192xf32>
          %elem_v259 = arith.addf %elem_v257, %elem_w258 : f32
          %elem_p260 = arith.cmpf ole, %elem_v259, %fbf800000 : f32
          %elem_v261 = arith.select %elem_p260, %fbf800000, %elem_v259 : f32
          %elem_p262 = arith.cmpf ole, %f3f800000, %elem_v261 : f32
          %elem_v263 = arith.select %elem_p262, %f3f800000, %elem_v261 : f32
          %elem_mx264 = math.exp %elem_v263 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms265 = math.log1p %elem_mx264 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg266 = arith.cmpf ogt, %f00000000, %elem_ms265 : f32
          %elem_td267 = arith.mulf %elem_ms265, %f40000000 : f32
          %elem_tm268 = arith.mulf %elem_ms265, %fc0000000 : f32
          %elem_tt269 = arith.select %elem_tneg266, %elem_td267, %elem_tm268 : f32
          %elem_tx270 = math.exp %elem_tt269 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn271 = arith.subf %f3f800000, %elem_tx270 : f32
          %elem_tden272 = arith.addf %f3f800000, %elem_tx270 : f32
          %elem_tq273 = arith.divf %elem_tn271, %elem_tden272 : f32
          %elem_tf274 = arith.mulf %elem_tq273, %fbf800000 : f32
          %elem_th275 = arith.select %elem_tneg266, %elem_tf274, %elem_tq273 : f32
          %elem_mish276 = arith.mulf %elem_v263, %elem_th275 : f32
          %snext11 = arith.addf %scarry11, %elem_mish276 : f32
          %sindex12 = arith.addi %sstep_base, %col12 : index
          %elem_w277 = memref.load %gemm[%sindex12] : memref<8388608xf32>
          %elem_col278 = arith.remui %sindex12, %k_channels : index
          %elem_w279 = memref.load %bias[%elem_col278] : memref<8192xf32>
          %elem_v280 = arith.addf %elem_w277, %elem_w279 : f32
          %elem_w281 = memref.load %extra[%elem_col278] : memref<8192xf32>
          %elem_v282 = arith.addf %elem_v280, %elem_w281 : f32
          %elem_p283 = arith.cmpf ole, %elem_v282, %fbf800000 : f32
          %elem_v284 = arith.select %elem_p283, %fbf800000, %elem_v282 : f32
          %elem_p285 = arith.cmpf ole, %f3f800000, %elem_v284 : f32
          %elem_v286 = arith.select %elem_p285, %f3f800000, %elem_v284 : f32
          %elem_mx287 = math.exp %elem_v286 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms288 = math.log1p %elem_mx287 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg289 = arith.cmpf ogt, %f00000000, %elem_ms288 : f32
          %elem_td290 = arith.mulf %elem_ms288, %f40000000 : f32
          %elem_tm291 = arith.mulf %elem_ms288, %fc0000000 : f32
          %elem_tt292 = arith.select %elem_tneg289, %elem_td290, %elem_tm291 : f32
          %elem_tx293 = math.exp %elem_tt292 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn294 = arith.subf %f3f800000, %elem_tx293 : f32
          %elem_tden295 = arith.addf %f3f800000, %elem_tx293 : f32
          %elem_tq296 = arith.divf %elem_tn294, %elem_tden295 : f32
          %elem_tf297 = arith.mulf %elem_tq296, %fbf800000 : f32
          %elem_th298 = arith.select %elem_tneg289, %elem_tf297, %elem_tq296 : f32
          %elem_mish299 = arith.mulf %elem_v286, %elem_th298 : f32
          %snext12 = arith.addf %scarry12, %elem_mish299 : f32
          %sindex13 = arith.addi %sstep_base, %col13 : index
          %elem_w300 = memref.load %gemm[%sindex13] : memref<8388608xf32>
          %elem_col301 = arith.remui %sindex13, %k_channels : index
          %elem_w302 = memref.load %bias[%elem_col301] : memref<8192xf32>
          %elem_v303 = arith.addf %elem_w300, %elem_w302 : f32
          %elem_w304 = memref.load %extra[%elem_col301] : memref<8192xf32>
          %elem_v305 = arith.addf %elem_v303, %elem_w304 : f32
          %elem_p306 = arith.cmpf ole, %elem_v305, %fbf800000 : f32
          %elem_v307 = arith.select %elem_p306, %fbf800000, %elem_v305 : f32
          %elem_p308 = arith.cmpf ole, %f3f800000, %elem_v307 : f32
          %elem_v309 = arith.select %elem_p308, %f3f800000, %elem_v307 : f32
          %elem_mx310 = math.exp %elem_v309 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms311 = math.log1p %elem_mx310 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg312 = arith.cmpf ogt, %f00000000, %elem_ms311 : f32
          %elem_td313 = arith.mulf %elem_ms311, %f40000000 : f32
          %elem_tm314 = arith.mulf %elem_ms311, %fc0000000 : f32
          %elem_tt315 = arith.select %elem_tneg312, %elem_td313, %elem_tm314 : f32
          %elem_tx316 = math.exp %elem_tt315 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn317 = arith.subf %f3f800000, %elem_tx316 : f32
          %elem_tden318 = arith.addf %f3f800000, %elem_tx316 : f32
          %elem_tq319 = arith.divf %elem_tn317, %elem_tden318 : f32
          %elem_tf320 = arith.mulf %elem_tq319, %fbf800000 : f32
          %elem_th321 = arith.select %elem_tneg312, %elem_tf320, %elem_tq319 : f32
          %elem_mish322 = arith.mulf %elem_v309, %elem_th321 : f32
          %snext13 = arith.addf %scarry13, %elem_mish322 : f32
          %sindex14 = arith.addi %sstep_base, %col14 : index
          %elem_w323 = memref.load %gemm[%sindex14] : memref<8388608xf32>
          %elem_col324 = arith.remui %sindex14, %k_channels : index
          %elem_w325 = memref.load %bias[%elem_col324] : memref<8192xf32>
          %elem_v326 = arith.addf %elem_w323, %elem_w325 : f32
          %elem_w327 = memref.load %extra[%elem_col324] : memref<8192xf32>
          %elem_v328 = arith.addf %elem_v326, %elem_w327 : f32
          %elem_p329 = arith.cmpf ole, %elem_v328, %fbf800000 : f32
          %elem_v330 = arith.select %elem_p329, %fbf800000, %elem_v328 : f32
          %elem_p331 = arith.cmpf ole, %f3f800000, %elem_v330 : f32
          %elem_v332 = arith.select %elem_p331, %f3f800000, %elem_v330 : f32
          %elem_mx333 = math.exp %elem_v332 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms334 = math.log1p %elem_mx333 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg335 = arith.cmpf ogt, %f00000000, %elem_ms334 : f32
          %elem_td336 = arith.mulf %elem_ms334, %f40000000 : f32
          %elem_tm337 = arith.mulf %elem_ms334, %fc0000000 : f32
          %elem_tt338 = arith.select %elem_tneg335, %elem_td336, %elem_tm337 : f32
          %elem_tx339 = math.exp %elem_tt338 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn340 = arith.subf %f3f800000, %elem_tx339 : f32
          %elem_tden341 = arith.addf %f3f800000, %elem_tx339 : f32
          %elem_tq342 = arith.divf %elem_tn340, %elem_tden341 : f32
          %elem_tf343 = arith.mulf %elem_tq342, %fbf800000 : f32
          %elem_th344 = arith.select %elem_tneg335, %elem_tf343, %elem_tq342 : f32
          %elem_mish345 = arith.mulf %elem_v332, %elem_th344 : f32
          %snext14 = arith.addf %scarry14, %elem_mish345 : f32
          %sindex15 = arith.addi %sstep_base, %col15 : index
          %elem_w346 = memref.load %gemm[%sindex15] : memref<8388608xf32>
          %elem_col347 = arith.remui %sindex15, %k_channels : index
          %elem_w348 = memref.load %bias[%elem_col347] : memref<8192xf32>
          %elem_v349 = arith.addf %elem_w346, %elem_w348 : f32
          %elem_w350 = memref.load %extra[%elem_col347] : memref<8192xf32>
          %elem_v351 = arith.addf %elem_v349, %elem_w350 : f32
          %elem_p352 = arith.cmpf ole, %elem_v351, %fbf800000 : f32
          %elem_v353 = arith.select %elem_p352, %fbf800000, %elem_v351 : f32
          %elem_p354 = arith.cmpf ole, %f3f800000, %elem_v353 : f32
          %elem_v355 = arith.select %elem_p354, %f3f800000, %elem_v353 : f32
          %elem_mx356 = math.exp %elem_v355 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms357 = math.log1p %elem_mx356 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg358 = arith.cmpf ogt, %f00000000, %elem_ms357 : f32
          %elem_td359 = arith.mulf %elem_ms357, %f40000000 : f32
          %elem_tm360 = arith.mulf %elem_ms357, %fc0000000 : f32
          %elem_tt361 = arith.select %elem_tneg358, %elem_td359, %elem_tm360 : f32
          %elem_tx362 = math.exp %elem_tt361 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn363 = arith.subf %f3f800000, %elem_tx362 : f32
          %elem_tden364 = arith.addf %f3f800000, %elem_tx362 : f32
          %elem_tq365 = arith.divf %elem_tn363, %elem_tden364 : f32
          %elem_tf366 = arith.mulf %elem_tq365, %fbf800000 : f32
          %elem_th367 = arith.select %elem_tneg358, %elem_tf366, %elem_tq365 : f32
          %elem_mish368 = arith.mulf %elem_v355, %elem_th367 : f32
          %snext15 = arith.addf %scarry15, %elem_mish368 : f32
          %sindex16 = arith.addi %sstep_base, %col16 : index
          %elem_w369 = memref.load %gemm[%sindex16] : memref<8388608xf32>
          %elem_col370 = arith.remui %sindex16, %k_channels : index
          %elem_w371 = memref.load %bias[%elem_col370] : memref<8192xf32>
          %elem_v372 = arith.addf %elem_w369, %elem_w371 : f32
          %elem_w373 = memref.load %extra[%elem_col370] : memref<8192xf32>
          %elem_v374 = arith.addf %elem_v372, %elem_w373 : f32
          %elem_p375 = arith.cmpf ole, %elem_v374, %fbf800000 : f32
          %elem_v376 = arith.select %elem_p375, %fbf800000, %elem_v374 : f32
          %elem_p377 = arith.cmpf ole, %f3f800000, %elem_v376 : f32
          %elem_v378 = arith.select %elem_p377, %f3f800000, %elem_v376 : f32
          %elem_mx379 = math.exp %elem_v378 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms380 = math.log1p %elem_mx379 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg381 = arith.cmpf ogt, %f00000000, %elem_ms380 : f32
          %elem_td382 = arith.mulf %elem_ms380, %f40000000 : f32
          %elem_tm383 = arith.mulf %elem_ms380, %fc0000000 : f32
          %elem_tt384 = arith.select %elem_tneg381, %elem_td382, %elem_tm383 : f32
          %elem_tx385 = math.exp %elem_tt384 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn386 = arith.subf %f3f800000, %elem_tx385 : f32
          %elem_tden387 = arith.addf %f3f800000, %elem_tx385 : f32
          %elem_tq388 = arith.divf %elem_tn386, %elem_tden387 : f32
          %elem_tf389 = arith.mulf %elem_tq388, %fbf800000 : f32
          %elem_th390 = arith.select %elem_tneg381, %elem_tf389, %elem_tq388 : f32
          %elem_mish391 = arith.mulf %elem_v378, %elem_th390 : f32
          %snext16 = arith.addf %scarry16, %elem_mish391 : f32
          %sindex17 = arith.addi %sstep_base, %col17 : index
          %elem_w392 = memref.load %gemm[%sindex17] : memref<8388608xf32>
          %elem_col393 = arith.remui %sindex17, %k_channels : index
          %elem_w394 = memref.load %bias[%elem_col393] : memref<8192xf32>
          %elem_v395 = arith.addf %elem_w392, %elem_w394 : f32
          %elem_w396 = memref.load %extra[%elem_col393] : memref<8192xf32>
          %elem_v397 = arith.addf %elem_v395, %elem_w396 : f32
          %elem_p398 = arith.cmpf ole, %elem_v397, %fbf800000 : f32
          %elem_v399 = arith.select %elem_p398, %fbf800000, %elem_v397 : f32
          %elem_p400 = arith.cmpf ole, %f3f800000, %elem_v399 : f32
          %elem_v401 = arith.select %elem_p400, %f3f800000, %elem_v399 : f32
          %elem_mx402 = math.exp %elem_v401 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms403 = math.log1p %elem_mx402 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg404 = arith.cmpf ogt, %f00000000, %elem_ms403 : f32
          %elem_td405 = arith.mulf %elem_ms403, %f40000000 : f32
          %elem_tm406 = arith.mulf %elem_ms403, %fc0000000 : f32
          %elem_tt407 = arith.select %elem_tneg404, %elem_td405, %elem_tm406 : f32
          %elem_tx408 = math.exp %elem_tt407 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn409 = arith.subf %f3f800000, %elem_tx408 : f32
          %elem_tden410 = arith.addf %f3f800000, %elem_tx408 : f32
          %elem_tq411 = arith.divf %elem_tn409, %elem_tden410 : f32
          %elem_tf412 = arith.mulf %elem_tq411, %fbf800000 : f32
          %elem_th413 = arith.select %elem_tneg404, %elem_tf412, %elem_tq411 : f32
          %elem_mish414 = arith.mulf %elem_v401, %elem_th413 : f32
          %snext17 = arith.addf %scarry17, %elem_mish414 : f32
          %sindex18 = arith.addi %sstep_base, %col18 : index
          %elem_w415 = memref.load %gemm[%sindex18] : memref<8388608xf32>
          %elem_col416 = arith.remui %sindex18, %k_channels : index
          %elem_w417 = memref.load %bias[%elem_col416] : memref<8192xf32>
          %elem_v418 = arith.addf %elem_w415, %elem_w417 : f32
          %elem_w419 = memref.load %extra[%elem_col416] : memref<8192xf32>
          %elem_v420 = arith.addf %elem_v418, %elem_w419 : f32
          %elem_p421 = arith.cmpf ole, %elem_v420, %fbf800000 : f32
          %elem_v422 = arith.select %elem_p421, %fbf800000, %elem_v420 : f32
          %elem_p423 = arith.cmpf ole, %f3f800000, %elem_v422 : f32
          %elem_v424 = arith.select %elem_p423, %f3f800000, %elem_v422 : f32
          %elem_mx425 = math.exp %elem_v424 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms426 = math.log1p %elem_mx425 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg427 = arith.cmpf ogt, %f00000000, %elem_ms426 : f32
          %elem_td428 = arith.mulf %elem_ms426, %f40000000 : f32
          %elem_tm429 = arith.mulf %elem_ms426, %fc0000000 : f32
          %elem_tt430 = arith.select %elem_tneg427, %elem_td428, %elem_tm429 : f32
          %elem_tx431 = math.exp %elem_tt430 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn432 = arith.subf %f3f800000, %elem_tx431 : f32
          %elem_tden433 = arith.addf %f3f800000, %elem_tx431 : f32
          %elem_tq434 = arith.divf %elem_tn432, %elem_tden433 : f32
          %elem_tf435 = arith.mulf %elem_tq434, %fbf800000 : f32
          %elem_th436 = arith.select %elem_tneg427, %elem_tf435, %elem_tq434 : f32
          %elem_mish437 = arith.mulf %elem_v424, %elem_th436 : f32
          %snext18 = arith.addf %scarry18, %elem_mish437 : f32
          %sindex19 = arith.addi %sstep_base, %col19 : index
          %elem_w438 = memref.load %gemm[%sindex19] : memref<8388608xf32>
          %elem_col439 = arith.remui %sindex19, %k_channels : index
          %elem_w440 = memref.load %bias[%elem_col439] : memref<8192xf32>
          %elem_v441 = arith.addf %elem_w438, %elem_w440 : f32
          %elem_w442 = memref.load %extra[%elem_col439] : memref<8192xf32>
          %elem_v443 = arith.addf %elem_v441, %elem_w442 : f32
          %elem_p444 = arith.cmpf ole, %elem_v443, %fbf800000 : f32
          %elem_v445 = arith.select %elem_p444, %fbf800000, %elem_v443 : f32
          %elem_p446 = arith.cmpf ole, %f3f800000, %elem_v445 : f32
          %elem_v447 = arith.select %elem_p446, %f3f800000, %elem_v445 : f32
          %elem_mx448 = math.exp %elem_v447 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms449 = math.log1p %elem_mx448 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg450 = arith.cmpf ogt, %f00000000, %elem_ms449 : f32
          %elem_td451 = arith.mulf %elem_ms449, %f40000000 : f32
          %elem_tm452 = arith.mulf %elem_ms449, %fc0000000 : f32
          %elem_tt453 = arith.select %elem_tneg450, %elem_td451, %elem_tm452 : f32
          %elem_tx454 = math.exp %elem_tt453 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn455 = arith.subf %f3f800000, %elem_tx454 : f32
          %elem_tden456 = arith.addf %f3f800000, %elem_tx454 : f32
          %elem_tq457 = arith.divf %elem_tn455, %elem_tden456 : f32
          %elem_tf458 = arith.mulf %elem_tq457, %fbf800000 : f32
          %elem_th459 = arith.select %elem_tneg450, %elem_tf458, %elem_tq457 : f32
          %elem_mish460 = arith.mulf %elem_v447, %elem_th459 : f32
          %snext19 = arith.addf %scarry19, %elem_mish460 : f32
          %sindex20 = arith.addi %sstep_base, %col20 : index
          %elem_w461 = memref.load %gemm[%sindex20] : memref<8388608xf32>
          %elem_col462 = arith.remui %sindex20, %k_channels : index
          %elem_w463 = memref.load %bias[%elem_col462] : memref<8192xf32>
          %elem_v464 = arith.addf %elem_w461, %elem_w463 : f32
          %elem_w465 = memref.load %extra[%elem_col462] : memref<8192xf32>
          %elem_v466 = arith.addf %elem_v464, %elem_w465 : f32
          %elem_p467 = arith.cmpf ole, %elem_v466, %fbf800000 : f32
          %elem_v468 = arith.select %elem_p467, %fbf800000, %elem_v466 : f32
          %elem_p469 = arith.cmpf ole, %f3f800000, %elem_v468 : f32
          %elem_v470 = arith.select %elem_p469, %f3f800000, %elem_v468 : f32
          %elem_mx471 = math.exp %elem_v470 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms472 = math.log1p %elem_mx471 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg473 = arith.cmpf ogt, %f00000000, %elem_ms472 : f32
          %elem_td474 = arith.mulf %elem_ms472, %f40000000 : f32
          %elem_tm475 = arith.mulf %elem_ms472, %fc0000000 : f32
          %elem_tt476 = arith.select %elem_tneg473, %elem_td474, %elem_tm475 : f32
          %elem_tx477 = math.exp %elem_tt476 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn478 = arith.subf %f3f800000, %elem_tx477 : f32
          %elem_tden479 = arith.addf %f3f800000, %elem_tx477 : f32
          %elem_tq480 = arith.divf %elem_tn478, %elem_tden479 : f32
          %elem_tf481 = arith.mulf %elem_tq480, %fbf800000 : f32
          %elem_th482 = arith.select %elem_tneg473, %elem_tf481, %elem_tq480 : f32
          %elem_mish483 = arith.mulf %elem_v470, %elem_th482 : f32
          %snext20 = arith.addf %scarry20, %elem_mish483 : f32
          %sindex21 = arith.addi %sstep_base, %col21 : index
          %elem_w484 = memref.load %gemm[%sindex21] : memref<8388608xf32>
          %elem_col485 = arith.remui %sindex21, %k_channels : index
          %elem_w486 = memref.load %bias[%elem_col485] : memref<8192xf32>
          %elem_v487 = arith.addf %elem_w484, %elem_w486 : f32
          %elem_w488 = memref.load %extra[%elem_col485] : memref<8192xf32>
          %elem_v489 = arith.addf %elem_v487, %elem_w488 : f32
          %elem_p490 = arith.cmpf ole, %elem_v489, %fbf800000 : f32
          %elem_v491 = arith.select %elem_p490, %fbf800000, %elem_v489 : f32
          %elem_p492 = arith.cmpf ole, %f3f800000, %elem_v491 : f32
          %elem_v493 = arith.select %elem_p492, %f3f800000, %elem_v491 : f32
          %elem_mx494 = math.exp %elem_v493 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms495 = math.log1p %elem_mx494 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg496 = arith.cmpf ogt, %f00000000, %elem_ms495 : f32
          %elem_td497 = arith.mulf %elem_ms495, %f40000000 : f32
          %elem_tm498 = arith.mulf %elem_ms495, %fc0000000 : f32
          %elem_tt499 = arith.select %elem_tneg496, %elem_td497, %elem_tm498 : f32
          %elem_tx500 = math.exp %elem_tt499 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn501 = arith.subf %f3f800000, %elem_tx500 : f32
          %elem_tden502 = arith.addf %f3f800000, %elem_tx500 : f32
          %elem_tq503 = arith.divf %elem_tn501, %elem_tden502 : f32
          %elem_tf504 = arith.mulf %elem_tq503, %fbf800000 : f32
          %elem_th505 = arith.select %elem_tneg496, %elem_tf504, %elem_tq503 : f32
          %elem_mish506 = arith.mulf %elem_v493, %elem_th505 : f32
          %snext21 = arith.addf %scarry21, %elem_mish506 : f32
          %sindex22 = arith.addi %sstep_base, %col22 : index
          %elem_w507 = memref.load %gemm[%sindex22] : memref<8388608xf32>
          %elem_col508 = arith.remui %sindex22, %k_channels : index
          %elem_w509 = memref.load %bias[%elem_col508] : memref<8192xf32>
          %elem_v510 = arith.addf %elem_w507, %elem_w509 : f32
          %elem_w511 = memref.load %extra[%elem_col508] : memref<8192xf32>
          %elem_v512 = arith.addf %elem_v510, %elem_w511 : f32
          %elem_p513 = arith.cmpf ole, %elem_v512, %fbf800000 : f32
          %elem_v514 = arith.select %elem_p513, %fbf800000, %elem_v512 : f32
          %elem_p515 = arith.cmpf ole, %f3f800000, %elem_v514 : f32
          %elem_v516 = arith.select %elem_p515, %f3f800000, %elem_v514 : f32
          %elem_mx517 = math.exp %elem_v516 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms518 = math.log1p %elem_mx517 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg519 = arith.cmpf ogt, %f00000000, %elem_ms518 : f32
          %elem_td520 = arith.mulf %elem_ms518, %f40000000 : f32
          %elem_tm521 = arith.mulf %elem_ms518, %fc0000000 : f32
          %elem_tt522 = arith.select %elem_tneg519, %elem_td520, %elem_tm521 : f32
          %elem_tx523 = math.exp %elem_tt522 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn524 = arith.subf %f3f800000, %elem_tx523 : f32
          %elem_tden525 = arith.addf %f3f800000, %elem_tx523 : f32
          %elem_tq526 = arith.divf %elem_tn524, %elem_tden525 : f32
          %elem_tf527 = arith.mulf %elem_tq526, %fbf800000 : f32
          %elem_th528 = arith.select %elem_tneg519, %elem_tf527, %elem_tq526 : f32
          %elem_mish529 = arith.mulf %elem_v516, %elem_th528 : f32
          %snext22 = arith.addf %scarry22, %elem_mish529 : f32
          %sindex23 = arith.addi %sstep_base, %col23 : index
          %elem_w530 = memref.load %gemm[%sindex23] : memref<8388608xf32>
          %elem_col531 = arith.remui %sindex23, %k_channels : index
          %elem_w532 = memref.load %bias[%elem_col531] : memref<8192xf32>
          %elem_v533 = arith.addf %elem_w530, %elem_w532 : f32
          %elem_w534 = memref.load %extra[%elem_col531] : memref<8192xf32>
          %elem_v535 = arith.addf %elem_v533, %elem_w534 : f32
          %elem_p536 = arith.cmpf ole, %elem_v535, %fbf800000 : f32
          %elem_v537 = arith.select %elem_p536, %fbf800000, %elem_v535 : f32
          %elem_p538 = arith.cmpf ole, %f3f800000, %elem_v537 : f32
          %elem_v539 = arith.select %elem_p538, %f3f800000, %elem_v537 : f32
          %elem_mx540 = math.exp %elem_v539 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms541 = math.log1p %elem_mx540 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg542 = arith.cmpf ogt, %f00000000, %elem_ms541 : f32
          %elem_td543 = arith.mulf %elem_ms541, %f40000000 : f32
          %elem_tm544 = arith.mulf %elem_ms541, %fc0000000 : f32
          %elem_tt545 = arith.select %elem_tneg542, %elem_td543, %elem_tm544 : f32
          %elem_tx546 = math.exp %elem_tt545 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn547 = arith.subf %f3f800000, %elem_tx546 : f32
          %elem_tden548 = arith.addf %f3f800000, %elem_tx546 : f32
          %elem_tq549 = arith.divf %elem_tn547, %elem_tden548 : f32
          %elem_tf550 = arith.mulf %elem_tq549, %fbf800000 : f32
          %elem_th551 = arith.select %elem_tneg542, %elem_tf550, %elem_tq549 : f32
          %elem_mish552 = arith.mulf %elem_v539, %elem_th551 : f32
          %snext23 = arith.addf %scarry23, %elem_mish552 : f32
          %sindex24 = arith.addi %sstep_base, %col24 : index
          %elem_w553 = memref.load %gemm[%sindex24] : memref<8388608xf32>
          %elem_col554 = arith.remui %sindex24, %k_channels : index
          %elem_w555 = memref.load %bias[%elem_col554] : memref<8192xf32>
          %elem_v556 = arith.addf %elem_w553, %elem_w555 : f32
          %elem_w557 = memref.load %extra[%elem_col554] : memref<8192xf32>
          %elem_v558 = arith.addf %elem_v556, %elem_w557 : f32
          %elem_p559 = arith.cmpf ole, %elem_v558, %fbf800000 : f32
          %elem_v560 = arith.select %elem_p559, %fbf800000, %elem_v558 : f32
          %elem_p561 = arith.cmpf ole, %f3f800000, %elem_v560 : f32
          %elem_v562 = arith.select %elem_p561, %f3f800000, %elem_v560 : f32
          %elem_mx563 = math.exp %elem_v562 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms564 = math.log1p %elem_mx563 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg565 = arith.cmpf ogt, %f00000000, %elem_ms564 : f32
          %elem_td566 = arith.mulf %elem_ms564, %f40000000 : f32
          %elem_tm567 = arith.mulf %elem_ms564, %fc0000000 : f32
          %elem_tt568 = arith.select %elem_tneg565, %elem_td566, %elem_tm567 : f32
          %elem_tx569 = math.exp %elem_tt568 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn570 = arith.subf %f3f800000, %elem_tx569 : f32
          %elem_tden571 = arith.addf %f3f800000, %elem_tx569 : f32
          %elem_tq572 = arith.divf %elem_tn570, %elem_tden571 : f32
          %elem_tf573 = arith.mulf %elem_tq572, %fbf800000 : f32
          %elem_th574 = arith.select %elem_tneg565, %elem_tf573, %elem_tq572 : f32
          %elem_mish575 = arith.mulf %elem_v562, %elem_th574 : f32
          %snext24 = arith.addf %scarry24, %elem_mish575 : f32
          %sindex25 = arith.addi %sstep_base, %col25 : index
          %elem_w576 = memref.load %gemm[%sindex25] : memref<8388608xf32>
          %elem_col577 = arith.remui %sindex25, %k_channels : index
          %elem_w578 = memref.load %bias[%elem_col577] : memref<8192xf32>
          %elem_v579 = arith.addf %elem_w576, %elem_w578 : f32
          %elem_w580 = memref.load %extra[%elem_col577] : memref<8192xf32>
          %elem_v581 = arith.addf %elem_v579, %elem_w580 : f32
          %elem_p582 = arith.cmpf ole, %elem_v581, %fbf800000 : f32
          %elem_v583 = arith.select %elem_p582, %fbf800000, %elem_v581 : f32
          %elem_p584 = arith.cmpf ole, %f3f800000, %elem_v583 : f32
          %elem_v585 = arith.select %elem_p584, %f3f800000, %elem_v583 : f32
          %elem_mx586 = math.exp %elem_v585 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms587 = math.log1p %elem_mx586 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg588 = arith.cmpf ogt, %f00000000, %elem_ms587 : f32
          %elem_td589 = arith.mulf %elem_ms587, %f40000000 : f32
          %elem_tm590 = arith.mulf %elem_ms587, %fc0000000 : f32
          %elem_tt591 = arith.select %elem_tneg588, %elem_td589, %elem_tm590 : f32
          %elem_tx592 = math.exp %elem_tt591 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn593 = arith.subf %f3f800000, %elem_tx592 : f32
          %elem_tden594 = arith.addf %f3f800000, %elem_tx592 : f32
          %elem_tq595 = arith.divf %elem_tn593, %elem_tden594 : f32
          %elem_tf596 = arith.mulf %elem_tq595, %fbf800000 : f32
          %elem_th597 = arith.select %elem_tneg588, %elem_tf596, %elem_tq595 : f32
          %elem_mish598 = arith.mulf %elem_v585, %elem_th597 : f32
          %snext25 = arith.addf %scarry25, %elem_mish598 : f32
          %sindex26 = arith.addi %sstep_base, %col26 : index
          %elem_w599 = memref.load %gemm[%sindex26] : memref<8388608xf32>
          %elem_col600 = arith.remui %sindex26, %k_channels : index
          %elem_w601 = memref.load %bias[%elem_col600] : memref<8192xf32>
          %elem_v602 = arith.addf %elem_w599, %elem_w601 : f32
          %elem_w603 = memref.load %extra[%elem_col600] : memref<8192xf32>
          %elem_v604 = arith.addf %elem_v602, %elem_w603 : f32
          %elem_p605 = arith.cmpf ole, %elem_v604, %fbf800000 : f32
          %elem_v606 = arith.select %elem_p605, %fbf800000, %elem_v604 : f32
          %elem_p607 = arith.cmpf ole, %f3f800000, %elem_v606 : f32
          %elem_v608 = arith.select %elem_p607, %f3f800000, %elem_v606 : f32
          %elem_mx609 = math.exp %elem_v608 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms610 = math.log1p %elem_mx609 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg611 = arith.cmpf ogt, %f00000000, %elem_ms610 : f32
          %elem_td612 = arith.mulf %elem_ms610, %f40000000 : f32
          %elem_tm613 = arith.mulf %elem_ms610, %fc0000000 : f32
          %elem_tt614 = arith.select %elem_tneg611, %elem_td612, %elem_tm613 : f32
          %elem_tx615 = math.exp %elem_tt614 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn616 = arith.subf %f3f800000, %elem_tx615 : f32
          %elem_tden617 = arith.addf %f3f800000, %elem_tx615 : f32
          %elem_tq618 = arith.divf %elem_tn616, %elem_tden617 : f32
          %elem_tf619 = arith.mulf %elem_tq618, %fbf800000 : f32
          %elem_th620 = arith.select %elem_tneg611, %elem_tf619, %elem_tq618 : f32
          %elem_mish621 = arith.mulf %elem_v608, %elem_th620 : f32
          %snext26 = arith.addf %scarry26, %elem_mish621 : f32
          %sindex27 = arith.addi %sstep_base, %col27 : index
          %elem_w622 = memref.load %gemm[%sindex27] : memref<8388608xf32>
          %elem_col623 = arith.remui %sindex27, %k_channels : index
          %elem_w624 = memref.load %bias[%elem_col623] : memref<8192xf32>
          %elem_v625 = arith.addf %elem_w622, %elem_w624 : f32
          %elem_w626 = memref.load %extra[%elem_col623] : memref<8192xf32>
          %elem_v627 = arith.addf %elem_v625, %elem_w626 : f32
          %elem_p628 = arith.cmpf ole, %elem_v627, %fbf800000 : f32
          %elem_v629 = arith.select %elem_p628, %fbf800000, %elem_v627 : f32
          %elem_p630 = arith.cmpf ole, %f3f800000, %elem_v629 : f32
          %elem_v631 = arith.select %elem_p630, %f3f800000, %elem_v629 : f32
          %elem_mx632 = math.exp %elem_v631 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms633 = math.log1p %elem_mx632 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg634 = arith.cmpf ogt, %f00000000, %elem_ms633 : f32
          %elem_td635 = arith.mulf %elem_ms633, %f40000000 : f32
          %elem_tm636 = arith.mulf %elem_ms633, %fc0000000 : f32
          %elem_tt637 = arith.select %elem_tneg634, %elem_td635, %elem_tm636 : f32
          %elem_tx638 = math.exp %elem_tt637 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn639 = arith.subf %f3f800000, %elem_tx638 : f32
          %elem_tden640 = arith.addf %f3f800000, %elem_tx638 : f32
          %elem_tq641 = arith.divf %elem_tn639, %elem_tden640 : f32
          %elem_tf642 = arith.mulf %elem_tq641, %fbf800000 : f32
          %elem_th643 = arith.select %elem_tneg634, %elem_tf642, %elem_tq641 : f32
          %elem_mish644 = arith.mulf %elem_v631, %elem_th643 : f32
          %snext27 = arith.addf %scarry27, %elem_mish644 : f32
          %sindex28 = arith.addi %sstep_base, %col28 : index
          %elem_w645 = memref.load %gemm[%sindex28] : memref<8388608xf32>
          %elem_col646 = arith.remui %sindex28, %k_channels : index
          %elem_w647 = memref.load %bias[%elem_col646] : memref<8192xf32>
          %elem_v648 = arith.addf %elem_w645, %elem_w647 : f32
          %elem_w649 = memref.load %extra[%elem_col646] : memref<8192xf32>
          %elem_v650 = arith.addf %elem_v648, %elem_w649 : f32
          %elem_p651 = arith.cmpf ole, %elem_v650, %fbf800000 : f32
          %elem_v652 = arith.select %elem_p651, %fbf800000, %elem_v650 : f32
          %elem_p653 = arith.cmpf ole, %f3f800000, %elem_v652 : f32
          %elem_v654 = arith.select %elem_p653, %f3f800000, %elem_v652 : f32
          %elem_mx655 = math.exp %elem_v654 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms656 = math.log1p %elem_mx655 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg657 = arith.cmpf ogt, %f00000000, %elem_ms656 : f32
          %elem_td658 = arith.mulf %elem_ms656, %f40000000 : f32
          %elem_tm659 = arith.mulf %elem_ms656, %fc0000000 : f32
          %elem_tt660 = arith.select %elem_tneg657, %elem_td658, %elem_tm659 : f32
          %elem_tx661 = math.exp %elem_tt660 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn662 = arith.subf %f3f800000, %elem_tx661 : f32
          %elem_tden663 = arith.addf %f3f800000, %elem_tx661 : f32
          %elem_tq664 = arith.divf %elem_tn662, %elem_tden663 : f32
          %elem_tf665 = arith.mulf %elem_tq664, %fbf800000 : f32
          %elem_th666 = arith.select %elem_tneg657, %elem_tf665, %elem_tq664 : f32
          %elem_mish667 = arith.mulf %elem_v654, %elem_th666 : f32
          %snext28 = arith.addf %scarry28, %elem_mish667 : f32
          %sindex29 = arith.addi %sstep_base, %col29 : index
          %elem_w668 = memref.load %gemm[%sindex29] : memref<8388608xf32>
          %elem_col669 = arith.remui %sindex29, %k_channels : index
          %elem_w670 = memref.load %bias[%elem_col669] : memref<8192xf32>
          %elem_v671 = arith.addf %elem_w668, %elem_w670 : f32
          %elem_w672 = memref.load %extra[%elem_col669] : memref<8192xf32>
          %elem_v673 = arith.addf %elem_v671, %elem_w672 : f32
          %elem_p674 = arith.cmpf ole, %elem_v673, %fbf800000 : f32
          %elem_v675 = arith.select %elem_p674, %fbf800000, %elem_v673 : f32
          %elem_p676 = arith.cmpf ole, %f3f800000, %elem_v675 : f32
          %elem_v677 = arith.select %elem_p676, %f3f800000, %elem_v675 : f32
          %elem_mx678 = math.exp %elem_v677 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms679 = math.log1p %elem_mx678 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg680 = arith.cmpf ogt, %f00000000, %elem_ms679 : f32
          %elem_td681 = arith.mulf %elem_ms679, %f40000000 : f32
          %elem_tm682 = arith.mulf %elem_ms679, %fc0000000 : f32
          %elem_tt683 = arith.select %elem_tneg680, %elem_td681, %elem_tm682 : f32
          %elem_tx684 = math.exp %elem_tt683 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn685 = arith.subf %f3f800000, %elem_tx684 : f32
          %elem_tden686 = arith.addf %f3f800000, %elem_tx684 : f32
          %elem_tq687 = arith.divf %elem_tn685, %elem_tden686 : f32
          %elem_tf688 = arith.mulf %elem_tq687, %fbf800000 : f32
          %elem_th689 = arith.select %elem_tneg680, %elem_tf688, %elem_tq687 : f32
          %elem_mish690 = arith.mulf %elem_v677, %elem_th689 : f32
          %snext29 = arith.addf %scarry29, %elem_mish690 : f32
          %sindex30 = arith.addi %sstep_base, %col30 : index
          %elem_w691 = memref.load %gemm[%sindex30] : memref<8388608xf32>
          %elem_col692 = arith.remui %sindex30, %k_channels : index
          %elem_w693 = memref.load %bias[%elem_col692] : memref<8192xf32>
          %elem_v694 = arith.addf %elem_w691, %elem_w693 : f32
          %elem_w695 = memref.load %extra[%elem_col692] : memref<8192xf32>
          %elem_v696 = arith.addf %elem_v694, %elem_w695 : f32
          %elem_p697 = arith.cmpf ole, %elem_v696, %fbf800000 : f32
          %elem_v698 = arith.select %elem_p697, %fbf800000, %elem_v696 : f32
          %elem_p699 = arith.cmpf ole, %f3f800000, %elem_v698 : f32
          %elem_v700 = arith.select %elem_p699, %f3f800000, %elem_v698 : f32
          %elem_mx701 = math.exp %elem_v700 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms702 = math.log1p %elem_mx701 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg703 = arith.cmpf ogt, %f00000000, %elem_ms702 : f32
          %elem_td704 = arith.mulf %elem_ms702, %f40000000 : f32
          %elem_tm705 = arith.mulf %elem_ms702, %fc0000000 : f32
          %elem_tt706 = arith.select %elem_tneg703, %elem_td704, %elem_tm705 : f32
          %elem_tx707 = math.exp %elem_tt706 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn708 = arith.subf %f3f800000, %elem_tx707 : f32
          %elem_tden709 = arith.addf %f3f800000, %elem_tx707 : f32
          %elem_tq710 = arith.divf %elem_tn708, %elem_tden709 : f32
          %elem_tf711 = arith.mulf %elem_tq710, %fbf800000 : f32
          %elem_th712 = arith.select %elem_tneg703, %elem_tf711, %elem_tq710 : f32
          %elem_mish713 = arith.mulf %elem_v700, %elem_th712 : f32
          %snext30 = arith.addf %scarry30, %elem_mish713 : f32
          %sindex31 = arith.addi %sstep_base, %col31 : index
          %elem_w714 = memref.load %gemm[%sindex31] : memref<8388608xf32>
          %elem_col715 = arith.remui %sindex31, %k_channels : index
          %elem_w716 = memref.load %bias[%elem_col715] : memref<8192xf32>
          %elem_v717 = arith.addf %elem_w714, %elem_w716 : f32
          %elem_w718 = memref.load %extra[%elem_col715] : memref<8192xf32>
          %elem_v719 = arith.addf %elem_v717, %elem_w718 : f32
          %elem_p720 = arith.cmpf ole, %elem_v719, %fbf800000 : f32
          %elem_v721 = arith.select %elem_p720, %fbf800000, %elem_v719 : f32
          %elem_p722 = arith.cmpf ole, %f3f800000, %elem_v721 : f32
          %elem_v723 = arith.select %elem_p722, %f3f800000, %elem_v721 : f32
          %elem_mx724 = math.exp %elem_v723 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms725 = math.log1p %elem_mx724 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg726 = arith.cmpf ogt, %f00000000, %elem_ms725 : f32
          %elem_td727 = arith.mulf %elem_ms725, %f40000000 : f32
          %elem_tm728 = arith.mulf %elem_ms725, %fc0000000 : f32
          %elem_tt729 = arith.select %elem_tneg726, %elem_td727, %elem_tm728 : f32
          %elem_tx730 = math.exp %elem_tt729 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn731 = arith.subf %f3f800000, %elem_tx730 : f32
          %elem_tden732 = arith.addf %f3f800000, %elem_tx730 : f32
          %elem_tq733 = arith.divf %elem_tn731, %elem_tden732 : f32
          %elem_tf734 = arith.mulf %elem_tq733, %fbf800000 : f32
          %elem_th735 = arith.select %elem_tneg726, %elem_tf734, %elem_tq733 : f32
          %elem_mish736 = arith.mulf %elem_v723, %elem_th735 : f32
          %snext31 = arith.addf %scarry31, %elem_mish736 : f32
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
        %mean = arith.divf %sumtree4_0, %width_word : f32
        %qresult0, %qresult1, %qresult2, %qresult3, %qresult4, %qresult5, %qresult6, %qresult7, %qresult8, %qresult9, %qresult10, %qresult11, %qresult12, %qresult13, %qresult14, %qresult15, %qresult16, %qresult17, %qresult18, %qresult19, %qresult20, %qresult21, %qresult22, %qresult23, %qresult24, %qresult25, %qresult26, %qresult27, %qresult28, %qresult29, %qresult30, %qresult31 = scf.for %qstep = %zero to %steps step %one iter_args(%qcarry0 = %positive_zero, %qcarry1 = %positive_zero, %qcarry2 = %positive_zero, %qcarry3 = %positive_zero, %qcarry4 = %positive_zero, %qcarry5 = %positive_zero, %qcarry6 = %positive_zero, %qcarry7 = %positive_zero, %qcarry8 = %positive_zero, %qcarry9 = %positive_zero, %qcarry10 = %positive_zero, %qcarry11 = %positive_zero, %qcarry12 = %positive_zero, %qcarry13 = %positive_zero, %qcarry14 = %positive_zero, %qcarry15 = %positive_zero, %qcarry16 = %positive_zero, %qcarry17 = %positive_zero, %qcarry18 = %positive_zero, %qcarry19 = %positive_zero, %qcarry20 = %positive_zero, %qcarry21 = %positive_zero, %qcarry22 = %positive_zero, %qcarry23 = %positive_zero, %qcarry24 = %positive_zero, %qcarry25 = %positive_zero, %qcarry26 = %positive_zero, %qcarry27 = %positive_zero, %qcarry28 = %positive_zero, %qcarry29 = %positive_zero, %qcarry30 = %positive_zero, %qcarry31 = %positive_zero) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %qoffset = arith.muli %qstep, %step_pitch : index
          %qstep_base = arith.addi %base, %qoffset : index
          %qindex0 = arith.addi %qstep_base, %col0 : index
          %elem_w737 = memref.load %gemm[%qindex0] : memref<8388608xf32>
          %elem_col738 = arith.remui %qindex0, %k_channels : index
          %elem_w739 = memref.load %bias[%elem_col738] : memref<8192xf32>
          %elem_v740 = arith.addf %elem_w737, %elem_w739 : f32
          %elem_w741 = memref.load %extra[%elem_col738] : memref<8192xf32>
          %elem_v742 = arith.addf %elem_v740, %elem_w741 : f32
          %elem_p743 = arith.cmpf ole, %elem_v742, %fbf800000 : f32
          %elem_v744 = arith.select %elem_p743, %fbf800000, %elem_v742 : f32
          %elem_p745 = arith.cmpf ole, %f3f800000, %elem_v744 : f32
          %elem_v746 = arith.select %elem_p745, %f3f800000, %elem_v744 : f32
          %elem_mx747 = math.exp %elem_v746 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms748 = math.log1p %elem_mx747 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg749 = arith.cmpf ogt, %f00000000, %elem_ms748 : f32
          %elem_td750 = arith.mulf %elem_ms748, %f40000000 : f32
          %elem_tm751 = arith.mulf %elem_ms748, %fc0000000 : f32
          %elem_tt752 = arith.select %elem_tneg749, %elem_td750, %elem_tm751 : f32
          %elem_tx753 = math.exp %elem_tt752 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn754 = arith.subf %f3f800000, %elem_tx753 : f32
          %elem_tden755 = arith.addf %f3f800000, %elem_tx753 : f32
          %elem_tq756 = arith.divf %elem_tn754, %elem_tden755 : f32
          %elem_tf757 = arith.mulf %elem_tq756, %fbf800000 : f32
          %elem_th758 = arith.select %elem_tneg749, %elem_tf757, %elem_tq756 : f32
          %elem_mish759 = arith.mulf %elem_v746, %elem_th758 : f32
          %qdelta0 = arith.subf %elem_mish759, %mean : f32
          %qsquare0 = arith.mulf %qdelta0, %qdelta0 : f32
          %qnext0 = arith.addf %qcarry0, %qsquare0 : f32
          %qindex1 = arith.addi %qstep_base, %col1 : index
          %elem_w760 = memref.load %gemm[%qindex1] : memref<8388608xf32>
          %elem_col761 = arith.remui %qindex1, %k_channels : index
          %elem_w762 = memref.load %bias[%elem_col761] : memref<8192xf32>
          %elem_v763 = arith.addf %elem_w760, %elem_w762 : f32
          %elem_w764 = memref.load %extra[%elem_col761] : memref<8192xf32>
          %elem_v765 = arith.addf %elem_v763, %elem_w764 : f32
          %elem_p766 = arith.cmpf ole, %elem_v765, %fbf800000 : f32
          %elem_v767 = arith.select %elem_p766, %fbf800000, %elem_v765 : f32
          %elem_p768 = arith.cmpf ole, %f3f800000, %elem_v767 : f32
          %elem_v769 = arith.select %elem_p768, %f3f800000, %elem_v767 : f32
          %elem_mx770 = math.exp %elem_v769 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms771 = math.log1p %elem_mx770 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg772 = arith.cmpf ogt, %f00000000, %elem_ms771 : f32
          %elem_td773 = arith.mulf %elem_ms771, %f40000000 : f32
          %elem_tm774 = arith.mulf %elem_ms771, %fc0000000 : f32
          %elem_tt775 = arith.select %elem_tneg772, %elem_td773, %elem_tm774 : f32
          %elem_tx776 = math.exp %elem_tt775 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn777 = arith.subf %f3f800000, %elem_tx776 : f32
          %elem_tden778 = arith.addf %f3f800000, %elem_tx776 : f32
          %elem_tq779 = arith.divf %elem_tn777, %elem_tden778 : f32
          %elem_tf780 = arith.mulf %elem_tq779, %fbf800000 : f32
          %elem_th781 = arith.select %elem_tneg772, %elem_tf780, %elem_tq779 : f32
          %elem_mish782 = arith.mulf %elem_v769, %elem_th781 : f32
          %qdelta1 = arith.subf %elem_mish782, %mean : f32
          %qsquare1 = arith.mulf %qdelta1, %qdelta1 : f32
          %qnext1 = arith.addf %qcarry1, %qsquare1 : f32
          %qindex2 = arith.addi %qstep_base, %col2 : index
          %elem_w783 = memref.load %gemm[%qindex2] : memref<8388608xf32>
          %elem_col784 = arith.remui %qindex2, %k_channels : index
          %elem_w785 = memref.load %bias[%elem_col784] : memref<8192xf32>
          %elem_v786 = arith.addf %elem_w783, %elem_w785 : f32
          %elem_w787 = memref.load %extra[%elem_col784] : memref<8192xf32>
          %elem_v788 = arith.addf %elem_v786, %elem_w787 : f32
          %elem_p789 = arith.cmpf ole, %elem_v788, %fbf800000 : f32
          %elem_v790 = arith.select %elem_p789, %fbf800000, %elem_v788 : f32
          %elem_p791 = arith.cmpf ole, %f3f800000, %elem_v790 : f32
          %elem_v792 = arith.select %elem_p791, %f3f800000, %elem_v790 : f32
          %elem_mx793 = math.exp %elem_v792 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms794 = math.log1p %elem_mx793 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg795 = arith.cmpf ogt, %f00000000, %elem_ms794 : f32
          %elem_td796 = arith.mulf %elem_ms794, %f40000000 : f32
          %elem_tm797 = arith.mulf %elem_ms794, %fc0000000 : f32
          %elem_tt798 = arith.select %elem_tneg795, %elem_td796, %elem_tm797 : f32
          %elem_tx799 = math.exp %elem_tt798 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn800 = arith.subf %f3f800000, %elem_tx799 : f32
          %elem_tden801 = arith.addf %f3f800000, %elem_tx799 : f32
          %elem_tq802 = arith.divf %elem_tn800, %elem_tden801 : f32
          %elem_tf803 = arith.mulf %elem_tq802, %fbf800000 : f32
          %elem_th804 = arith.select %elem_tneg795, %elem_tf803, %elem_tq802 : f32
          %elem_mish805 = arith.mulf %elem_v792, %elem_th804 : f32
          %qdelta2 = arith.subf %elem_mish805, %mean : f32
          %qsquare2 = arith.mulf %qdelta2, %qdelta2 : f32
          %qnext2 = arith.addf %qcarry2, %qsquare2 : f32
          %qindex3 = arith.addi %qstep_base, %col3 : index
          %elem_w806 = memref.load %gemm[%qindex3] : memref<8388608xf32>
          %elem_col807 = arith.remui %qindex3, %k_channels : index
          %elem_w808 = memref.load %bias[%elem_col807] : memref<8192xf32>
          %elem_v809 = arith.addf %elem_w806, %elem_w808 : f32
          %elem_w810 = memref.load %extra[%elem_col807] : memref<8192xf32>
          %elem_v811 = arith.addf %elem_v809, %elem_w810 : f32
          %elem_p812 = arith.cmpf ole, %elem_v811, %fbf800000 : f32
          %elem_v813 = arith.select %elem_p812, %fbf800000, %elem_v811 : f32
          %elem_p814 = arith.cmpf ole, %f3f800000, %elem_v813 : f32
          %elem_v815 = arith.select %elem_p814, %f3f800000, %elem_v813 : f32
          %elem_mx816 = math.exp %elem_v815 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms817 = math.log1p %elem_mx816 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg818 = arith.cmpf ogt, %f00000000, %elem_ms817 : f32
          %elem_td819 = arith.mulf %elem_ms817, %f40000000 : f32
          %elem_tm820 = arith.mulf %elem_ms817, %fc0000000 : f32
          %elem_tt821 = arith.select %elem_tneg818, %elem_td819, %elem_tm820 : f32
          %elem_tx822 = math.exp %elem_tt821 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn823 = arith.subf %f3f800000, %elem_tx822 : f32
          %elem_tden824 = arith.addf %f3f800000, %elem_tx822 : f32
          %elem_tq825 = arith.divf %elem_tn823, %elem_tden824 : f32
          %elem_tf826 = arith.mulf %elem_tq825, %fbf800000 : f32
          %elem_th827 = arith.select %elem_tneg818, %elem_tf826, %elem_tq825 : f32
          %elem_mish828 = arith.mulf %elem_v815, %elem_th827 : f32
          %qdelta3 = arith.subf %elem_mish828, %mean : f32
          %qsquare3 = arith.mulf %qdelta3, %qdelta3 : f32
          %qnext3 = arith.addf %qcarry3, %qsquare3 : f32
          %qindex4 = arith.addi %qstep_base, %col4 : index
          %elem_w829 = memref.load %gemm[%qindex4] : memref<8388608xf32>
          %elem_col830 = arith.remui %qindex4, %k_channels : index
          %elem_w831 = memref.load %bias[%elem_col830] : memref<8192xf32>
          %elem_v832 = arith.addf %elem_w829, %elem_w831 : f32
          %elem_w833 = memref.load %extra[%elem_col830] : memref<8192xf32>
          %elem_v834 = arith.addf %elem_v832, %elem_w833 : f32
          %elem_p835 = arith.cmpf ole, %elem_v834, %fbf800000 : f32
          %elem_v836 = arith.select %elem_p835, %fbf800000, %elem_v834 : f32
          %elem_p837 = arith.cmpf ole, %f3f800000, %elem_v836 : f32
          %elem_v838 = arith.select %elem_p837, %f3f800000, %elem_v836 : f32
          %elem_mx839 = math.exp %elem_v838 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms840 = math.log1p %elem_mx839 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg841 = arith.cmpf ogt, %f00000000, %elem_ms840 : f32
          %elem_td842 = arith.mulf %elem_ms840, %f40000000 : f32
          %elem_tm843 = arith.mulf %elem_ms840, %fc0000000 : f32
          %elem_tt844 = arith.select %elem_tneg841, %elem_td842, %elem_tm843 : f32
          %elem_tx845 = math.exp %elem_tt844 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn846 = arith.subf %f3f800000, %elem_tx845 : f32
          %elem_tden847 = arith.addf %f3f800000, %elem_tx845 : f32
          %elem_tq848 = arith.divf %elem_tn846, %elem_tden847 : f32
          %elem_tf849 = arith.mulf %elem_tq848, %fbf800000 : f32
          %elem_th850 = arith.select %elem_tneg841, %elem_tf849, %elem_tq848 : f32
          %elem_mish851 = arith.mulf %elem_v838, %elem_th850 : f32
          %qdelta4 = arith.subf %elem_mish851, %mean : f32
          %qsquare4 = arith.mulf %qdelta4, %qdelta4 : f32
          %qnext4 = arith.addf %qcarry4, %qsquare4 : f32
          %qindex5 = arith.addi %qstep_base, %col5 : index
          %elem_w852 = memref.load %gemm[%qindex5] : memref<8388608xf32>
          %elem_col853 = arith.remui %qindex5, %k_channels : index
          %elem_w854 = memref.load %bias[%elem_col853] : memref<8192xf32>
          %elem_v855 = arith.addf %elem_w852, %elem_w854 : f32
          %elem_w856 = memref.load %extra[%elem_col853] : memref<8192xf32>
          %elem_v857 = arith.addf %elem_v855, %elem_w856 : f32
          %elem_p858 = arith.cmpf ole, %elem_v857, %fbf800000 : f32
          %elem_v859 = arith.select %elem_p858, %fbf800000, %elem_v857 : f32
          %elem_p860 = arith.cmpf ole, %f3f800000, %elem_v859 : f32
          %elem_v861 = arith.select %elem_p860, %f3f800000, %elem_v859 : f32
          %elem_mx862 = math.exp %elem_v861 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms863 = math.log1p %elem_mx862 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg864 = arith.cmpf ogt, %f00000000, %elem_ms863 : f32
          %elem_td865 = arith.mulf %elem_ms863, %f40000000 : f32
          %elem_tm866 = arith.mulf %elem_ms863, %fc0000000 : f32
          %elem_tt867 = arith.select %elem_tneg864, %elem_td865, %elem_tm866 : f32
          %elem_tx868 = math.exp %elem_tt867 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn869 = arith.subf %f3f800000, %elem_tx868 : f32
          %elem_tden870 = arith.addf %f3f800000, %elem_tx868 : f32
          %elem_tq871 = arith.divf %elem_tn869, %elem_tden870 : f32
          %elem_tf872 = arith.mulf %elem_tq871, %fbf800000 : f32
          %elem_th873 = arith.select %elem_tneg864, %elem_tf872, %elem_tq871 : f32
          %elem_mish874 = arith.mulf %elem_v861, %elem_th873 : f32
          %qdelta5 = arith.subf %elem_mish874, %mean : f32
          %qsquare5 = arith.mulf %qdelta5, %qdelta5 : f32
          %qnext5 = arith.addf %qcarry5, %qsquare5 : f32
          %qindex6 = arith.addi %qstep_base, %col6 : index
          %elem_w875 = memref.load %gemm[%qindex6] : memref<8388608xf32>
          %elem_col876 = arith.remui %qindex6, %k_channels : index
          %elem_w877 = memref.load %bias[%elem_col876] : memref<8192xf32>
          %elem_v878 = arith.addf %elem_w875, %elem_w877 : f32
          %elem_w879 = memref.load %extra[%elem_col876] : memref<8192xf32>
          %elem_v880 = arith.addf %elem_v878, %elem_w879 : f32
          %elem_p881 = arith.cmpf ole, %elem_v880, %fbf800000 : f32
          %elem_v882 = arith.select %elem_p881, %fbf800000, %elem_v880 : f32
          %elem_p883 = arith.cmpf ole, %f3f800000, %elem_v882 : f32
          %elem_v884 = arith.select %elem_p883, %f3f800000, %elem_v882 : f32
          %elem_mx885 = math.exp %elem_v884 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms886 = math.log1p %elem_mx885 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg887 = arith.cmpf ogt, %f00000000, %elem_ms886 : f32
          %elem_td888 = arith.mulf %elem_ms886, %f40000000 : f32
          %elem_tm889 = arith.mulf %elem_ms886, %fc0000000 : f32
          %elem_tt890 = arith.select %elem_tneg887, %elem_td888, %elem_tm889 : f32
          %elem_tx891 = math.exp %elem_tt890 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn892 = arith.subf %f3f800000, %elem_tx891 : f32
          %elem_tden893 = arith.addf %f3f800000, %elem_tx891 : f32
          %elem_tq894 = arith.divf %elem_tn892, %elem_tden893 : f32
          %elem_tf895 = arith.mulf %elem_tq894, %fbf800000 : f32
          %elem_th896 = arith.select %elem_tneg887, %elem_tf895, %elem_tq894 : f32
          %elem_mish897 = arith.mulf %elem_v884, %elem_th896 : f32
          %qdelta6 = arith.subf %elem_mish897, %mean : f32
          %qsquare6 = arith.mulf %qdelta6, %qdelta6 : f32
          %qnext6 = arith.addf %qcarry6, %qsquare6 : f32
          %qindex7 = arith.addi %qstep_base, %col7 : index
          %elem_w898 = memref.load %gemm[%qindex7] : memref<8388608xf32>
          %elem_col899 = arith.remui %qindex7, %k_channels : index
          %elem_w900 = memref.load %bias[%elem_col899] : memref<8192xf32>
          %elem_v901 = arith.addf %elem_w898, %elem_w900 : f32
          %elem_w902 = memref.load %extra[%elem_col899] : memref<8192xf32>
          %elem_v903 = arith.addf %elem_v901, %elem_w902 : f32
          %elem_p904 = arith.cmpf ole, %elem_v903, %fbf800000 : f32
          %elem_v905 = arith.select %elem_p904, %fbf800000, %elem_v903 : f32
          %elem_p906 = arith.cmpf ole, %f3f800000, %elem_v905 : f32
          %elem_v907 = arith.select %elem_p906, %f3f800000, %elem_v905 : f32
          %elem_mx908 = math.exp %elem_v907 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms909 = math.log1p %elem_mx908 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg910 = arith.cmpf ogt, %f00000000, %elem_ms909 : f32
          %elem_td911 = arith.mulf %elem_ms909, %f40000000 : f32
          %elem_tm912 = arith.mulf %elem_ms909, %fc0000000 : f32
          %elem_tt913 = arith.select %elem_tneg910, %elem_td911, %elem_tm912 : f32
          %elem_tx914 = math.exp %elem_tt913 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn915 = arith.subf %f3f800000, %elem_tx914 : f32
          %elem_tden916 = arith.addf %f3f800000, %elem_tx914 : f32
          %elem_tq917 = arith.divf %elem_tn915, %elem_tden916 : f32
          %elem_tf918 = arith.mulf %elem_tq917, %fbf800000 : f32
          %elem_th919 = arith.select %elem_tneg910, %elem_tf918, %elem_tq917 : f32
          %elem_mish920 = arith.mulf %elem_v907, %elem_th919 : f32
          %qdelta7 = arith.subf %elem_mish920, %mean : f32
          %qsquare7 = arith.mulf %qdelta7, %qdelta7 : f32
          %qnext7 = arith.addf %qcarry7, %qsquare7 : f32
          %qindex8 = arith.addi %qstep_base, %col8 : index
          %elem_w921 = memref.load %gemm[%qindex8] : memref<8388608xf32>
          %elem_col922 = arith.remui %qindex8, %k_channels : index
          %elem_w923 = memref.load %bias[%elem_col922] : memref<8192xf32>
          %elem_v924 = arith.addf %elem_w921, %elem_w923 : f32
          %elem_w925 = memref.load %extra[%elem_col922] : memref<8192xf32>
          %elem_v926 = arith.addf %elem_v924, %elem_w925 : f32
          %elem_p927 = arith.cmpf ole, %elem_v926, %fbf800000 : f32
          %elem_v928 = arith.select %elem_p927, %fbf800000, %elem_v926 : f32
          %elem_p929 = arith.cmpf ole, %f3f800000, %elem_v928 : f32
          %elem_v930 = arith.select %elem_p929, %f3f800000, %elem_v928 : f32
          %elem_mx931 = math.exp %elem_v930 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms932 = math.log1p %elem_mx931 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg933 = arith.cmpf ogt, %f00000000, %elem_ms932 : f32
          %elem_td934 = arith.mulf %elem_ms932, %f40000000 : f32
          %elem_tm935 = arith.mulf %elem_ms932, %fc0000000 : f32
          %elem_tt936 = arith.select %elem_tneg933, %elem_td934, %elem_tm935 : f32
          %elem_tx937 = math.exp %elem_tt936 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn938 = arith.subf %f3f800000, %elem_tx937 : f32
          %elem_tden939 = arith.addf %f3f800000, %elem_tx937 : f32
          %elem_tq940 = arith.divf %elem_tn938, %elem_tden939 : f32
          %elem_tf941 = arith.mulf %elem_tq940, %fbf800000 : f32
          %elem_th942 = arith.select %elem_tneg933, %elem_tf941, %elem_tq940 : f32
          %elem_mish943 = arith.mulf %elem_v930, %elem_th942 : f32
          %qdelta8 = arith.subf %elem_mish943, %mean : f32
          %qsquare8 = arith.mulf %qdelta8, %qdelta8 : f32
          %qnext8 = arith.addf %qcarry8, %qsquare8 : f32
          %qindex9 = arith.addi %qstep_base, %col9 : index
          %elem_w944 = memref.load %gemm[%qindex9] : memref<8388608xf32>
          %elem_col945 = arith.remui %qindex9, %k_channels : index
          %elem_w946 = memref.load %bias[%elem_col945] : memref<8192xf32>
          %elem_v947 = arith.addf %elem_w944, %elem_w946 : f32
          %elem_w948 = memref.load %extra[%elem_col945] : memref<8192xf32>
          %elem_v949 = arith.addf %elem_v947, %elem_w948 : f32
          %elem_p950 = arith.cmpf ole, %elem_v949, %fbf800000 : f32
          %elem_v951 = arith.select %elem_p950, %fbf800000, %elem_v949 : f32
          %elem_p952 = arith.cmpf ole, %f3f800000, %elem_v951 : f32
          %elem_v953 = arith.select %elem_p952, %f3f800000, %elem_v951 : f32
          %elem_mx954 = math.exp %elem_v953 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms955 = math.log1p %elem_mx954 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg956 = arith.cmpf ogt, %f00000000, %elem_ms955 : f32
          %elem_td957 = arith.mulf %elem_ms955, %f40000000 : f32
          %elem_tm958 = arith.mulf %elem_ms955, %fc0000000 : f32
          %elem_tt959 = arith.select %elem_tneg956, %elem_td957, %elem_tm958 : f32
          %elem_tx960 = math.exp %elem_tt959 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn961 = arith.subf %f3f800000, %elem_tx960 : f32
          %elem_tden962 = arith.addf %f3f800000, %elem_tx960 : f32
          %elem_tq963 = arith.divf %elem_tn961, %elem_tden962 : f32
          %elem_tf964 = arith.mulf %elem_tq963, %fbf800000 : f32
          %elem_th965 = arith.select %elem_tneg956, %elem_tf964, %elem_tq963 : f32
          %elem_mish966 = arith.mulf %elem_v953, %elem_th965 : f32
          %qdelta9 = arith.subf %elem_mish966, %mean : f32
          %qsquare9 = arith.mulf %qdelta9, %qdelta9 : f32
          %qnext9 = arith.addf %qcarry9, %qsquare9 : f32
          %qindex10 = arith.addi %qstep_base, %col10 : index
          %elem_w967 = memref.load %gemm[%qindex10] : memref<8388608xf32>
          %elem_col968 = arith.remui %qindex10, %k_channels : index
          %elem_w969 = memref.load %bias[%elem_col968] : memref<8192xf32>
          %elem_v970 = arith.addf %elem_w967, %elem_w969 : f32
          %elem_w971 = memref.load %extra[%elem_col968] : memref<8192xf32>
          %elem_v972 = arith.addf %elem_v970, %elem_w971 : f32
          %elem_p973 = arith.cmpf ole, %elem_v972, %fbf800000 : f32
          %elem_v974 = arith.select %elem_p973, %fbf800000, %elem_v972 : f32
          %elem_p975 = arith.cmpf ole, %f3f800000, %elem_v974 : f32
          %elem_v976 = arith.select %elem_p975, %f3f800000, %elem_v974 : f32
          %elem_mx977 = math.exp %elem_v976 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms978 = math.log1p %elem_mx977 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg979 = arith.cmpf ogt, %f00000000, %elem_ms978 : f32
          %elem_td980 = arith.mulf %elem_ms978, %f40000000 : f32
          %elem_tm981 = arith.mulf %elem_ms978, %fc0000000 : f32
          %elem_tt982 = arith.select %elem_tneg979, %elem_td980, %elem_tm981 : f32
          %elem_tx983 = math.exp %elem_tt982 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn984 = arith.subf %f3f800000, %elem_tx983 : f32
          %elem_tden985 = arith.addf %f3f800000, %elem_tx983 : f32
          %elem_tq986 = arith.divf %elem_tn984, %elem_tden985 : f32
          %elem_tf987 = arith.mulf %elem_tq986, %fbf800000 : f32
          %elem_th988 = arith.select %elem_tneg979, %elem_tf987, %elem_tq986 : f32
          %elem_mish989 = arith.mulf %elem_v976, %elem_th988 : f32
          %qdelta10 = arith.subf %elem_mish989, %mean : f32
          %qsquare10 = arith.mulf %qdelta10, %qdelta10 : f32
          %qnext10 = arith.addf %qcarry10, %qsquare10 : f32
          %qindex11 = arith.addi %qstep_base, %col11 : index
          %elem_w990 = memref.load %gemm[%qindex11] : memref<8388608xf32>
          %elem_col991 = arith.remui %qindex11, %k_channels : index
          %elem_w992 = memref.load %bias[%elem_col991] : memref<8192xf32>
          %elem_v993 = arith.addf %elem_w990, %elem_w992 : f32
          %elem_w994 = memref.load %extra[%elem_col991] : memref<8192xf32>
          %elem_v995 = arith.addf %elem_v993, %elem_w994 : f32
          %elem_p996 = arith.cmpf ole, %elem_v995, %fbf800000 : f32
          %elem_v997 = arith.select %elem_p996, %fbf800000, %elem_v995 : f32
          %elem_p998 = arith.cmpf ole, %f3f800000, %elem_v997 : f32
          %elem_v999 = arith.select %elem_p998, %f3f800000, %elem_v997 : f32
          %elem_mx1000 = math.exp %elem_v999 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1001 = math.log1p %elem_mx1000 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1002 = arith.cmpf ogt, %f00000000, %elem_ms1001 : f32
          %elem_td1003 = arith.mulf %elem_ms1001, %f40000000 : f32
          %elem_tm1004 = arith.mulf %elem_ms1001, %fc0000000 : f32
          %elem_tt1005 = arith.select %elem_tneg1002, %elem_td1003, %elem_tm1004 : f32
          %elem_tx1006 = math.exp %elem_tt1005 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1007 = arith.subf %f3f800000, %elem_tx1006 : f32
          %elem_tden1008 = arith.addf %f3f800000, %elem_tx1006 : f32
          %elem_tq1009 = arith.divf %elem_tn1007, %elem_tden1008 : f32
          %elem_tf1010 = arith.mulf %elem_tq1009, %fbf800000 : f32
          %elem_th1011 = arith.select %elem_tneg1002, %elem_tf1010, %elem_tq1009 : f32
          %elem_mish1012 = arith.mulf %elem_v999, %elem_th1011 : f32
          %qdelta11 = arith.subf %elem_mish1012, %mean : f32
          %qsquare11 = arith.mulf %qdelta11, %qdelta11 : f32
          %qnext11 = arith.addf %qcarry11, %qsquare11 : f32
          %qindex12 = arith.addi %qstep_base, %col12 : index
          %elem_w1013 = memref.load %gemm[%qindex12] : memref<8388608xf32>
          %elem_col1014 = arith.remui %qindex12, %k_channels : index
          %elem_w1015 = memref.load %bias[%elem_col1014] : memref<8192xf32>
          %elem_v1016 = arith.addf %elem_w1013, %elem_w1015 : f32
          %elem_w1017 = memref.load %extra[%elem_col1014] : memref<8192xf32>
          %elem_v1018 = arith.addf %elem_v1016, %elem_w1017 : f32
          %elem_p1019 = arith.cmpf ole, %elem_v1018, %fbf800000 : f32
          %elem_v1020 = arith.select %elem_p1019, %fbf800000, %elem_v1018 : f32
          %elem_p1021 = arith.cmpf ole, %f3f800000, %elem_v1020 : f32
          %elem_v1022 = arith.select %elem_p1021, %f3f800000, %elem_v1020 : f32
          %elem_mx1023 = math.exp %elem_v1022 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1024 = math.log1p %elem_mx1023 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1025 = arith.cmpf ogt, %f00000000, %elem_ms1024 : f32
          %elem_td1026 = arith.mulf %elem_ms1024, %f40000000 : f32
          %elem_tm1027 = arith.mulf %elem_ms1024, %fc0000000 : f32
          %elem_tt1028 = arith.select %elem_tneg1025, %elem_td1026, %elem_tm1027 : f32
          %elem_tx1029 = math.exp %elem_tt1028 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1030 = arith.subf %f3f800000, %elem_tx1029 : f32
          %elem_tden1031 = arith.addf %f3f800000, %elem_tx1029 : f32
          %elem_tq1032 = arith.divf %elem_tn1030, %elem_tden1031 : f32
          %elem_tf1033 = arith.mulf %elem_tq1032, %fbf800000 : f32
          %elem_th1034 = arith.select %elem_tneg1025, %elem_tf1033, %elem_tq1032 : f32
          %elem_mish1035 = arith.mulf %elem_v1022, %elem_th1034 : f32
          %qdelta12 = arith.subf %elem_mish1035, %mean : f32
          %qsquare12 = arith.mulf %qdelta12, %qdelta12 : f32
          %qnext12 = arith.addf %qcarry12, %qsquare12 : f32
          %qindex13 = arith.addi %qstep_base, %col13 : index
          %elem_w1036 = memref.load %gemm[%qindex13] : memref<8388608xf32>
          %elem_col1037 = arith.remui %qindex13, %k_channels : index
          %elem_w1038 = memref.load %bias[%elem_col1037] : memref<8192xf32>
          %elem_v1039 = arith.addf %elem_w1036, %elem_w1038 : f32
          %elem_w1040 = memref.load %extra[%elem_col1037] : memref<8192xf32>
          %elem_v1041 = arith.addf %elem_v1039, %elem_w1040 : f32
          %elem_p1042 = arith.cmpf ole, %elem_v1041, %fbf800000 : f32
          %elem_v1043 = arith.select %elem_p1042, %fbf800000, %elem_v1041 : f32
          %elem_p1044 = arith.cmpf ole, %f3f800000, %elem_v1043 : f32
          %elem_v1045 = arith.select %elem_p1044, %f3f800000, %elem_v1043 : f32
          %elem_mx1046 = math.exp %elem_v1045 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1047 = math.log1p %elem_mx1046 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1048 = arith.cmpf ogt, %f00000000, %elem_ms1047 : f32
          %elem_td1049 = arith.mulf %elem_ms1047, %f40000000 : f32
          %elem_tm1050 = arith.mulf %elem_ms1047, %fc0000000 : f32
          %elem_tt1051 = arith.select %elem_tneg1048, %elem_td1049, %elem_tm1050 : f32
          %elem_tx1052 = math.exp %elem_tt1051 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1053 = arith.subf %f3f800000, %elem_tx1052 : f32
          %elem_tden1054 = arith.addf %f3f800000, %elem_tx1052 : f32
          %elem_tq1055 = arith.divf %elem_tn1053, %elem_tden1054 : f32
          %elem_tf1056 = arith.mulf %elem_tq1055, %fbf800000 : f32
          %elem_th1057 = arith.select %elem_tneg1048, %elem_tf1056, %elem_tq1055 : f32
          %elem_mish1058 = arith.mulf %elem_v1045, %elem_th1057 : f32
          %qdelta13 = arith.subf %elem_mish1058, %mean : f32
          %qsquare13 = arith.mulf %qdelta13, %qdelta13 : f32
          %qnext13 = arith.addf %qcarry13, %qsquare13 : f32
          %qindex14 = arith.addi %qstep_base, %col14 : index
          %elem_w1059 = memref.load %gemm[%qindex14] : memref<8388608xf32>
          %elem_col1060 = arith.remui %qindex14, %k_channels : index
          %elem_w1061 = memref.load %bias[%elem_col1060] : memref<8192xf32>
          %elem_v1062 = arith.addf %elem_w1059, %elem_w1061 : f32
          %elem_w1063 = memref.load %extra[%elem_col1060] : memref<8192xf32>
          %elem_v1064 = arith.addf %elem_v1062, %elem_w1063 : f32
          %elem_p1065 = arith.cmpf ole, %elem_v1064, %fbf800000 : f32
          %elem_v1066 = arith.select %elem_p1065, %fbf800000, %elem_v1064 : f32
          %elem_p1067 = arith.cmpf ole, %f3f800000, %elem_v1066 : f32
          %elem_v1068 = arith.select %elem_p1067, %f3f800000, %elem_v1066 : f32
          %elem_mx1069 = math.exp %elem_v1068 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1070 = math.log1p %elem_mx1069 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1071 = arith.cmpf ogt, %f00000000, %elem_ms1070 : f32
          %elem_td1072 = arith.mulf %elem_ms1070, %f40000000 : f32
          %elem_tm1073 = arith.mulf %elem_ms1070, %fc0000000 : f32
          %elem_tt1074 = arith.select %elem_tneg1071, %elem_td1072, %elem_tm1073 : f32
          %elem_tx1075 = math.exp %elem_tt1074 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1076 = arith.subf %f3f800000, %elem_tx1075 : f32
          %elem_tden1077 = arith.addf %f3f800000, %elem_tx1075 : f32
          %elem_tq1078 = arith.divf %elem_tn1076, %elem_tden1077 : f32
          %elem_tf1079 = arith.mulf %elem_tq1078, %fbf800000 : f32
          %elem_th1080 = arith.select %elem_tneg1071, %elem_tf1079, %elem_tq1078 : f32
          %elem_mish1081 = arith.mulf %elem_v1068, %elem_th1080 : f32
          %qdelta14 = arith.subf %elem_mish1081, %mean : f32
          %qsquare14 = arith.mulf %qdelta14, %qdelta14 : f32
          %qnext14 = arith.addf %qcarry14, %qsquare14 : f32
          %qindex15 = arith.addi %qstep_base, %col15 : index
          %elem_w1082 = memref.load %gemm[%qindex15] : memref<8388608xf32>
          %elem_col1083 = arith.remui %qindex15, %k_channels : index
          %elem_w1084 = memref.load %bias[%elem_col1083] : memref<8192xf32>
          %elem_v1085 = arith.addf %elem_w1082, %elem_w1084 : f32
          %elem_w1086 = memref.load %extra[%elem_col1083] : memref<8192xf32>
          %elem_v1087 = arith.addf %elem_v1085, %elem_w1086 : f32
          %elem_p1088 = arith.cmpf ole, %elem_v1087, %fbf800000 : f32
          %elem_v1089 = arith.select %elem_p1088, %fbf800000, %elem_v1087 : f32
          %elem_p1090 = arith.cmpf ole, %f3f800000, %elem_v1089 : f32
          %elem_v1091 = arith.select %elem_p1090, %f3f800000, %elem_v1089 : f32
          %elem_mx1092 = math.exp %elem_v1091 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1093 = math.log1p %elem_mx1092 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1094 = arith.cmpf ogt, %f00000000, %elem_ms1093 : f32
          %elem_td1095 = arith.mulf %elem_ms1093, %f40000000 : f32
          %elem_tm1096 = arith.mulf %elem_ms1093, %fc0000000 : f32
          %elem_tt1097 = arith.select %elem_tneg1094, %elem_td1095, %elem_tm1096 : f32
          %elem_tx1098 = math.exp %elem_tt1097 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1099 = arith.subf %f3f800000, %elem_tx1098 : f32
          %elem_tden1100 = arith.addf %f3f800000, %elem_tx1098 : f32
          %elem_tq1101 = arith.divf %elem_tn1099, %elem_tden1100 : f32
          %elem_tf1102 = arith.mulf %elem_tq1101, %fbf800000 : f32
          %elem_th1103 = arith.select %elem_tneg1094, %elem_tf1102, %elem_tq1101 : f32
          %elem_mish1104 = arith.mulf %elem_v1091, %elem_th1103 : f32
          %qdelta15 = arith.subf %elem_mish1104, %mean : f32
          %qsquare15 = arith.mulf %qdelta15, %qdelta15 : f32
          %qnext15 = arith.addf %qcarry15, %qsquare15 : f32
          %qindex16 = arith.addi %qstep_base, %col16 : index
          %elem_w1105 = memref.load %gemm[%qindex16] : memref<8388608xf32>
          %elem_col1106 = arith.remui %qindex16, %k_channels : index
          %elem_w1107 = memref.load %bias[%elem_col1106] : memref<8192xf32>
          %elem_v1108 = arith.addf %elem_w1105, %elem_w1107 : f32
          %elem_w1109 = memref.load %extra[%elem_col1106] : memref<8192xf32>
          %elem_v1110 = arith.addf %elem_v1108, %elem_w1109 : f32
          %elem_p1111 = arith.cmpf ole, %elem_v1110, %fbf800000 : f32
          %elem_v1112 = arith.select %elem_p1111, %fbf800000, %elem_v1110 : f32
          %elem_p1113 = arith.cmpf ole, %f3f800000, %elem_v1112 : f32
          %elem_v1114 = arith.select %elem_p1113, %f3f800000, %elem_v1112 : f32
          %elem_mx1115 = math.exp %elem_v1114 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1116 = math.log1p %elem_mx1115 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1117 = arith.cmpf ogt, %f00000000, %elem_ms1116 : f32
          %elem_td1118 = arith.mulf %elem_ms1116, %f40000000 : f32
          %elem_tm1119 = arith.mulf %elem_ms1116, %fc0000000 : f32
          %elem_tt1120 = arith.select %elem_tneg1117, %elem_td1118, %elem_tm1119 : f32
          %elem_tx1121 = math.exp %elem_tt1120 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1122 = arith.subf %f3f800000, %elem_tx1121 : f32
          %elem_tden1123 = arith.addf %f3f800000, %elem_tx1121 : f32
          %elem_tq1124 = arith.divf %elem_tn1122, %elem_tden1123 : f32
          %elem_tf1125 = arith.mulf %elem_tq1124, %fbf800000 : f32
          %elem_th1126 = arith.select %elem_tneg1117, %elem_tf1125, %elem_tq1124 : f32
          %elem_mish1127 = arith.mulf %elem_v1114, %elem_th1126 : f32
          %qdelta16 = arith.subf %elem_mish1127, %mean : f32
          %qsquare16 = arith.mulf %qdelta16, %qdelta16 : f32
          %qnext16 = arith.addf %qcarry16, %qsquare16 : f32
          %qindex17 = arith.addi %qstep_base, %col17 : index
          %elem_w1128 = memref.load %gemm[%qindex17] : memref<8388608xf32>
          %elem_col1129 = arith.remui %qindex17, %k_channels : index
          %elem_w1130 = memref.load %bias[%elem_col1129] : memref<8192xf32>
          %elem_v1131 = arith.addf %elem_w1128, %elem_w1130 : f32
          %elem_w1132 = memref.load %extra[%elem_col1129] : memref<8192xf32>
          %elem_v1133 = arith.addf %elem_v1131, %elem_w1132 : f32
          %elem_p1134 = arith.cmpf ole, %elem_v1133, %fbf800000 : f32
          %elem_v1135 = arith.select %elem_p1134, %fbf800000, %elem_v1133 : f32
          %elem_p1136 = arith.cmpf ole, %f3f800000, %elem_v1135 : f32
          %elem_v1137 = arith.select %elem_p1136, %f3f800000, %elem_v1135 : f32
          %elem_mx1138 = math.exp %elem_v1137 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1139 = math.log1p %elem_mx1138 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1140 = arith.cmpf ogt, %f00000000, %elem_ms1139 : f32
          %elem_td1141 = arith.mulf %elem_ms1139, %f40000000 : f32
          %elem_tm1142 = arith.mulf %elem_ms1139, %fc0000000 : f32
          %elem_tt1143 = arith.select %elem_tneg1140, %elem_td1141, %elem_tm1142 : f32
          %elem_tx1144 = math.exp %elem_tt1143 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1145 = arith.subf %f3f800000, %elem_tx1144 : f32
          %elem_tden1146 = arith.addf %f3f800000, %elem_tx1144 : f32
          %elem_tq1147 = arith.divf %elem_tn1145, %elem_tden1146 : f32
          %elem_tf1148 = arith.mulf %elem_tq1147, %fbf800000 : f32
          %elem_th1149 = arith.select %elem_tneg1140, %elem_tf1148, %elem_tq1147 : f32
          %elem_mish1150 = arith.mulf %elem_v1137, %elem_th1149 : f32
          %qdelta17 = arith.subf %elem_mish1150, %mean : f32
          %qsquare17 = arith.mulf %qdelta17, %qdelta17 : f32
          %qnext17 = arith.addf %qcarry17, %qsquare17 : f32
          %qindex18 = arith.addi %qstep_base, %col18 : index
          %elem_w1151 = memref.load %gemm[%qindex18] : memref<8388608xf32>
          %elem_col1152 = arith.remui %qindex18, %k_channels : index
          %elem_w1153 = memref.load %bias[%elem_col1152] : memref<8192xf32>
          %elem_v1154 = arith.addf %elem_w1151, %elem_w1153 : f32
          %elem_w1155 = memref.load %extra[%elem_col1152] : memref<8192xf32>
          %elem_v1156 = arith.addf %elem_v1154, %elem_w1155 : f32
          %elem_p1157 = arith.cmpf ole, %elem_v1156, %fbf800000 : f32
          %elem_v1158 = arith.select %elem_p1157, %fbf800000, %elem_v1156 : f32
          %elem_p1159 = arith.cmpf ole, %f3f800000, %elem_v1158 : f32
          %elem_v1160 = arith.select %elem_p1159, %f3f800000, %elem_v1158 : f32
          %elem_mx1161 = math.exp %elem_v1160 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1162 = math.log1p %elem_mx1161 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1163 = arith.cmpf ogt, %f00000000, %elem_ms1162 : f32
          %elem_td1164 = arith.mulf %elem_ms1162, %f40000000 : f32
          %elem_tm1165 = arith.mulf %elem_ms1162, %fc0000000 : f32
          %elem_tt1166 = arith.select %elem_tneg1163, %elem_td1164, %elem_tm1165 : f32
          %elem_tx1167 = math.exp %elem_tt1166 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1168 = arith.subf %f3f800000, %elem_tx1167 : f32
          %elem_tden1169 = arith.addf %f3f800000, %elem_tx1167 : f32
          %elem_tq1170 = arith.divf %elem_tn1168, %elem_tden1169 : f32
          %elem_tf1171 = arith.mulf %elem_tq1170, %fbf800000 : f32
          %elem_th1172 = arith.select %elem_tneg1163, %elem_tf1171, %elem_tq1170 : f32
          %elem_mish1173 = arith.mulf %elem_v1160, %elem_th1172 : f32
          %qdelta18 = arith.subf %elem_mish1173, %mean : f32
          %qsquare18 = arith.mulf %qdelta18, %qdelta18 : f32
          %qnext18 = arith.addf %qcarry18, %qsquare18 : f32
          %qindex19 = arith.addi %qstep_base, %col19 : index
          %elem_w1174 = memref.load %gemm[%qindex19] : memref<8388608xf32>
          %elem_col1175 = arith.remui %qindex19, %k_channels : index
          %elem_w1176 = memref.load %bias[%elem_col1175] : memref<8192xf32>
          %elem_v1177 = arith.addf %elem_w1174, %elem_w1176 : f32
          %elem_w1178 = memref.load %extra[%elem_col1175] : memref<8192xf32>
          %elem_v1179 = arith.addf %elem_v1177, %elem_w1178 : f32
          %elem_p1180 = arith.cmpf ole, %elem_v1179, %fbf800000 : f32
          %elem_v1181 = arith.select %elem_p1180, %fbf800000, %elem_v1179 : f32
          %elem_p1182 = arith.cmpf ole, %f3f800000, %elem_v1181 : f32
          %elem_v1183 = arith.select %elem_p1182, %f3f800000, %elem_v1181 : f32
          %elem_mx1184 = math.exp %elem_v1183 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1185 = math.log1p %elem_mx1184 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1186 = arith.cmpf ogt, %f00000000, %elem_ms1185 : f32
          %elem_td1187 = arith.mulf %elem_ms1185, %f40000000 : f32
          %elem_tm1188 = arith.mulf %elem_ms1185, %fc0000000 : f32
          %elem_tt1189 = arith.select %elem_tneg1186, %elem_td1187, %elem_tm1188 : f32
          %elem_tx1190 = math.exp %elem_tt1189 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1191 = arith.subf %f3f800000, %elem_tx1190 : f32
          %elem_tden1192 = arith.addf %f3f800000, %elem_tx1190 : f32
          %elem_tq1193 = arith.divf %elem_tn1191, %elem_tden1192 : f32
          %elem_tf1194 = arith.mulf %elem_tq1193, %fbf800000 : f32
          %elem_th1195 = arith.select %elem_tneg1186, %elem_tf1194, %elem_tq1193 : f32
          %elem_mish1196 = arith.mulf %elem_v1183, %elem_th1195 : f32
          %qdelta19 = arith.subf %elem_mish1196, %mean : f32
          %qsquare19 = arith.mulf %qdelta19, %qdelta19 : f32
          %qnext19 = arith.addf %qcarry19, %qsquare19 : f32
          %qindex20 = arith.addi %qstep_base, %col20 : index
          %elem_w1197 = memref.load %gemm[%qindex20] : memref<8388608xf32>
          %elem_col1198 = arith.remui %qindex20, %k_channels : index
          %elem_w1199 = memref.load %bias[%elem_col1198] : memref<8192xf32>
          %elem_v1200 = arith.addf %elem_w1197, %elem_w1199 : f32
          %elem_w1201 = memref.load %extra[%elem_col1198] : memref<8192xf32>
          %elem_v1202 = arith.addf %elem_v1200, %elem_w1201 : f32
          %elem_p1203 = arith.cmpf ole, %elem_v1202, %fbf800000 : f32
          %elem_v1204 = arith.select %elem_p1203, %fbf800000, %elem_v1202 : f32
          %elem_p1205 = arith.cmpf ole, %f3f800000, %elem_v1204 : f32
          %elem_v1206 = arith.select %elem_p1205, %f3f800000, %elem_v1204 : f32
          %elem_mx1207 = math.exp %elem_v1206 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1208 = math.log1p %elem_mx1207 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1209 = arith.cmpf ogt, %f00000000, %elem_ms1208 : f32
          %elem_td1210 = arith.mulf %elem_ms1208, %f40000000 : f32
          %elem_tm1211 = arith.mulf %elem_ms1208, %fc0000000 : f32
          %elem_tt1212 = arith.select %elem_tneg1209, %elem_td1210, %elem_tm1211 : f32
          %elem_tx1213 = math.exp %elem_tt1212 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1214 = arith.subf %f3f800000, %elem_tx1213 : f32
          %elem_tden1215 = arith.addf %f3f800000, %elem_tx1213 : f32
          %elem_tq1216 = arith.divf %elem_tn1214, %elem_tden1215 : f32
          %elem_tf1217 = arith.mulf %elem_tq1216, %fbf800000 : f32
          %elem_th1218 = arith.select %elem_tneg1209, %elem_tf1217, %elem_tq1216 : f32
          %elem_mish1219 = arith.mulf %elem_v1206, %elem_th1218 : f32
          %qdelta20 = arith.subf %elem_mish1219, %mean : f32
          %qsquare20 = arith.mulf %qdelta20, %qdelta20 : f32
          %qnext20 = arith.addf %qcarry20, %qsquare20 : f32
          %qindex21 = arith.addi %qstep_base, %col21 : index
          %elem_w1220 = memref.load %gemm[%qindex21] : memref<8388608xf32>
          %elem_col1221 = arith.remui %qindex21, %k_channels : index
          %elem_w1222 = memref.load %bias[%elem_col1221] : memref<8192xf32>
          %elem_v1223 = arith.addf %elem_w1220, %elem_w1222 : f32
          %elem_w1224 = memref.load %extra[%elem_col1221] : memref<8192xf32>
          %elem_v1225 = arith.addf %elem_v1223, %elem_w1224 : f32
          %elem_p1226 = arith.cmpf ole, %elem_v1225, %fbf800000 : f32
          %elem_v1227 = arith.select %elem_p1226, %fbf800000, %elem_v1225 : f32
          %elem_p1228 = arith.cmpf ole, %f3f800000, %elem_v1227 : f32
          %elem_v1229 = arith.select %elem_p1228, %f3f800000, %elem_v1227 : f32
          %elem_mx1230 = math.exp %elem_v1229 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1231 = math.log1p %elem_mx1230 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1232 = arith.cmpf ogt, %f00000000, %elem_ms1231 : f32
          %elem_td1233 = arith.mulf %elem_ms1231, %f40000000 : f32
          %elem_tm1234 = arith.mulf %elem_ms1231, %fc0000000 : f32
          %elem_tt1235 = arith.select %elem_tneg1232, %elem_td1233, %elem_tm1234 : f32
          %elem_tx1236 = math.exp %elem_tt1235 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1237 = arith.subf %f3f800000, %elem_tx1236 : f32
          %elem_tden1238 = arith.addf %f3f800000, %elem_tx1236 : f32
          %elem_tq1239 = arith.divf %elem_tn1237, %elem_tden1238 : f32
          %elem_tf1240 = arith.mulf %elem_tq1239, %fbf800000 : f32
          %elem_th1241 = arith.select %elem_tneg1232, %elem_tf1240, %elem_tq1239 : f32
          %elem_mish1242 = arith.mulf %elem_v1229, %elem_th1241 : f32
          %qdelta21 = arith.subf %elem_mish1242, %mean : f32
          %qsquare21 = arith.mulf %qdelta21, %qdelta21 : f32
          %qnext21 = arith.addf %qcarry21, %qsquare21 : f32
          %qindex22 = arith.addi %qstep_base, %col22 : index
          %elem_w1243 = memref.load %gemm[%qindex22] : memref<8388608xf32>
          %elem_col1244 = arith.remui %qindex22, %k_channels : index
          %elem_w1245 = memref.load %bias[%elem_col1244] : memref<8192xf32>
          %elem_v1246 = arith.addf %elem_w1243, %elem_w1245 : f32
          %elem_w1247 = memref.load %extra[%elem_col1244] : memref<8192xf32>
          %elem_v1248 = arith.addf %elem_v1246, %elem_w1247 : f32
          %elem_p1249 = arith.cmpf ole, %elem_v1248, %fbf800000 : f32
          %elem_v1250 = arith.select %elem_p1249, %fbf800000, %elem_v1248 : f32
          %elem_p1251 = arith.cmpf ole, %f3f800000, %elem_v1250 : f32
          %elem_v1252 = arith.select %elem_p1251, %f3f800000, %elem_v1250 : f32
          %elem_mx1253 = math.exp %elem_v1252 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1254 = math.log1p %elem_mx1253 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1255 = arith.cmpf ogt, %f00000000, %elem_ms1254 : f32
          %elem_td1256 = arith.mulf %elem_ms1254, %f40000000 : f32
          %elem_tm1257 = arith.mulf %elem_ms1254, %fc0000000 : f32
          %elem_tt1258 = arith.select %elem_tneg1255, %elem_td1256, %elem_tm1257 : f32
          %elem_tx1259 = math.exp %elem_tt1258 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1260 = arith.subf %f3f800000, %elem_tx1259 : f32
          %elem_tden1261 = arith.addf %f3f800000, %elem_tx1259 : f32
          %elem_tq1262 = arith.divf %elem_tn1260, %elem_tden1261 : f32
          %elem_tf1263 = arith.mulf %elem_tq1262, %fbf800000 : f32
          %elem_th1264 = arith.select %elem_tneg1255, %elem_tf1263, %elem_tq1262 : f32
          %elem_mish1265 = arith.mulf %elem_v1252, %elem_th1264 : f32
          %qdelta22 = arith.subf %elem_mish1265, %mean : f32
          %qsquare22 = arith.mulf %qdelta22, %qdelta22 : f32
          %qnext22 = arith.addf %qcarry22, %qsquare22 : f32
          %qindex23 = arith.addi %qstep_base, %col23 : index
          %elem_w1266 = memref.load %gemm[%qindex23] : memref<8388608xf32>
          %elem_col1267 = arith.remui %qindex23, %k_channels : index
          %elem_w1268 = memref.load %bias[%elem_col1267] : memref<8192xf32>
          %elem_v1269 = arith.addf %elem_w1266, %elem_w1268 : f32
          %elem_w1270 = memref.load %extra[%elem_col1267] : memref<8192xf32>
          %elem_v1271 = arith.addf %elem_v1269, %elem_w1270 : f32
          %elem_p1272 = arith.cmpf ole, %elem_v1271, %fbf800000 : f32
          %elem_v1273 = arith.select %elem_p1272, %fbf800000, %elem_v1271 : f32
          %elem_p1274 = arith.cmpf ole, %f3f800000, %elem_v1273 : f32
          %elem_v1275 = arith.select %elem_p1274, %f3f800000, %elem_v1273 : f32
          %elem_mx1276 = math.exp %elem_v1275 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1277 = math.log1p %elem_mx1276 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1278 = arith.cmpf ogt, %f00000000, %elem_ms1277 : f32
          %elem_td1279 = arith.mulf %elem_ms1277, %f40000000 : f32
          %elem_tm1280 = arith.mulf %elem_ms1277, %fc0000000 : f32
          %elem_tt1281 = arith.select %elem_tneg1278, %elem_td1279, %elem_tm1280 : f32
          %elem_tx1282 = math.exp %elem_tt1281 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1283 = arith.subf %f3f800000, %elem_tx1282 : f32
          %elem_tden1284 = arith.addf %f3f800000, %elem_tx1282 : f32
          %elem_tq1285 = arith.divf %elem_tn1283, %elem_tden1284 : f32
          %elem_tf1286 = arith.mulf %elem_tq1285, %fbf800000 : f32
          %elem_th1287 = arith.select %elem_tneg1278, %elem_tf1286, %elem_tq1285 : f32
          %elem_mish1288 = arith.mulf %elem_v1275, %elem_th1287 : f32
          %qdelta23 = arith.subf %elem_mish1288, %mean : f32
          %qsquare23 = arith.mulf %qdelta23, %qdelta23 : f32
          %qnext23 = arith.addf %qcarry23, %qsquare23 : f32
          %qindex24 = arith.addi %qstep_base, %col24 : index
          %elem_w1289 = memref.load %gemm[%qindex24] : memref<8388608xf32>
          %elem_col1290 = arith.remui %qindex24, %k_channels : index
          %elem_w1291 = memref.load %bias[%elem_col1290] : memref<8192xf32>
          %elem_v1292 = arith.addf %elem_w1289, %elem_w1291 : f32
          %elem_w1293 = memref.load %extra[%elem_col1290] : memref<8192xf32>
          %elem_v1294 = arith.addf %elem_v1292, %elem_w1293 : f32
          %elem_p1295 = arith.cmpf ole, %elem_v1294, %fbf800000 : f32
          %elem_v1296 = arith.select %elem_p1295, %fbf800000, %elem_v1294 : f32
          %elem_p1297 = arith.cmpf ole, %f3f800000, %elem_v1296 : f32
          %elem_v1298 = arith.select %elem_p1297, %f3f800000, %elem_v1296 : f32
          %elem_mx1299 = math.exp %elem_v1298 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1300 = math.log1p %elem_mx1299 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1301 = arith.cmpf ogt, %f00000000, %elem_ms1300 : f32
          %elem_td1302 = arith.mulf %elem_ms1300, %f40000000 : f32
          %elem_tm1303 = arith.mulf %elem_ms1300, %fc0000000 : f32
          %elem_tt1304 = arith.select %elem_tneg1301, %elem_td1302, %elem_tm1303 : f32
          %elem_tx1305 = math.exp %elem_tt1304 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1306 = arith.subf %f3f800000, %elem_tx1305 : f32
          %elem_tden1307 = arith.addf %f3f800000, %elem_tx1305 : f32
          %elem_tq1308 = arith.divf %elem_tn1306, %elem_tden1307 : f32
          %elem_tf1309 = arith.mulf %elem_tq1308, %fbf800000 : f32
          %elem_th1310 = arith.select %elem_tneg1301, %elem_tf1309, %elem_tq1308 : f32
          %elem_mish1311 = arith.mulf %elem_v1298, %elem_th1310 : f32
          %qdelta24 = arith.subf %elem_mish1311, %mean : f32
          %qsquare24 = arith.mulf %qdelta24, %qdelta24 : f32
          %qnext24 = arith.addf %qcarry24, %qsquare24 : f32
          %qindex25 = arith.addi %qstep_base, %col25 : index
          %elem_w1312 = memref.load %gemm[%qindex25] : memref<8388608xf32>
          %elem_col1313 = arith.remui %qindex25, %k_channels : index
          %elem_w1314 = memref.load %bias[%elem_col1313] : memref<8192xf32>
          %elem_v1315 = arith.addf %elem_w1312, %elem_w1314 : f32
          %elem_w1316 = memref.load %extra[%elem_col1313] : memref<8192xf32>
          %elem_v1317 = arith.addf %elem_v1315, %elem_w1316 : f32
          %elem_p1318 = arith.cmpf ole, %elem_v1317, %fbf800000 : f32
          %elem_v1319 = arith.select %elem_p1318, %fbf800000, %elem_v1317 : f32
          %elem_p1320 = arith.cmpf ole, %f3f800000, %elem_v1319 : f32
          %elem_v1321 = arith.select %elem_p1320, %f3f800000, %elem_v1319 : f32
          %elem_mx1322 = math.exp %elem_v1321 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1323 = math.log1p %elem_mx1322 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1324 = arith.cmpf ogt, %f00000000, %elem_ms1323 : f32
          %elem_td1325 = arith.mulf %elem_ms1323, %f40000000 : f32
          %elem_tm1326 = arith.mulf %elem_ms1323, %fc0000000 : f32
          %elem_tt1327 = arith.select %elem_tneg1324, %elem_td1325, %elem_tm1326 : f32
          %elem_tx1328 = math.exp %elem_tt1327 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1329 = arith.subf %f3f800000, %elem_tx1328 : f32
          %elem_tden1330 = arith.addf %f3f800000, %elem_tx1328 : f32
          %elem_tq1331 = arith.divf %elem_tn1329, %elem_tden1330 : f32
          %elem_tf1332 = arith.mulf %elem_tq1331, %fbf800000 : f32
          %elem_th1333 = arith.select %elem_tneg1324, %elem_tf1332, %elem_tq1331 : f32
          %elem_mish1334 = arith.mulf %elem_v1321, %elem_th1333 : f32
          %qdelta25 = arith.subf %elem_mish1334, %mean : f32
          %qsquare25 = arith.mulf %qdelta25, %qdelta25 : f32
          %qnext25 = arith.addf %qcarry25, %qsquare25 : f32
          %qindex26 = arith.addi %qstep_base, %col26 : index
          %elem_w1335 = memref.load %gemm[%qindex26] : memref<8388608xf32>
          %elem_col1336 = arith.remui %qindex26, %k_channels : index
          %elem_w1337 = memref.load %bias[%elem_col1336] : memref<8192xf32>
          %elem_v1338 = arith.addf %elem_w1335, %elem_w1337 : f32
          %elem_w1339 = memref.load %extra[%elem_col1336] : memref<8192xf32>
          %elem_v1340 = arith.addf %elem_v1338, %elem_w1339 : f32
          %elem_p1341 = arith.cmpf ole, %elem_v1340, %fbf800000 : f32
          %elem_v1342 = arith.select %elem_p1341, %fbf800000, %elem_v1340 : f32
          %elem_p1343 = arith.cmpf ole, %f3f800000, %elem_v1342 : f32
          %elem_v1344 = arith.select %elem_p1343, %f3f800000, %elem_v1342 : f32
          %elem_mx1345 = math.exp %elem_v1344 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1346 = math.log1p %elem_mx1345 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1347 = arith.cmpf ogt, %f00000000, %elem_ms1346 : f32
          %elem_td1348 = arith.mulf %elem_ms1346, %f40000000 : f32
          %elem_tm1349 = arith.mulf %elem_ms1346, %fc0000000 : f32
          %elem_tt1350 = arith.select %elem_tneg1347, %elem_td1348, %elem_tm1349 : f32
          %elem_tx1351 = math.exp %elem_tt1350 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1352 = arith.subf %f3f800000, %elem_tx1351 : f32
          %elem_tden1353 = arith.addf %f3f800000, %elem_tx1351 : f32
          %elem_tq1354 = arith.divf %elem_tn1352, %elem_tden1353 : f32
          %elem_tf1355 = arith.mulf %elem_tq1354, %fbf800000 : f32
          %elem_th1356 = arith.select %elem_tneg1347, %elem_tf1355, %elem_tq1354 : f32
          %elem_mish1357 = arith.mulf %elem_v1344, %elem_th1356 : f32
          %qdelta26 = arith.subf %elem_mish1357, %mean : f32
          %qsquare26 = arith.mulf %qdelta26, %qdelta26 : f32
          %qnext26 = arith.addf %qcarry26, %qsquare26 : f32
          %qindex27 = arith.addi %qstep_base, %col27 : index
          %elem_w1358 = memref.load %gemm[%qindex27] : memref<8388608xf32>
          %elem_col1359 = arith.remui %qindex27, %k_channels : index
          %elem_w1360 = memref.load %bias[%elem_col1359] : memref<8192xf32>
          %elem_v1361 = arith.addf %elem_w1358, %elem_w1360 : f32
          %elem_w1362 = memref.load %extra[%elem_col1359] : memref<8192xf32>
          %elem_v1363 = arith.addf %elem_v1361, %elem_w1362 : f32
          %elem_p1364 = arith.cmpf ole, %elem_v1363, %fbf800000 : f32
          %elem_v1365 = arith.select %elem_p1364, %fbf800000, %elem_v1363 : f32
          %elem_p1366 = arith.cmpf ole, %f3f800000, %elem_v1365 : f32
          %elem_v1367 = arith.select %elem_p1366, %f3f800000, %elem_v1365 : f32
          %elem_mx1368 = math.exp %elem_v1367 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1369 = math.log1p %elem_mx1368 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1370 = arith.cmpf ogt, %f00000000, %elem_ms1369 : f32
          %elem_td1371 = arith.mulf %elem_ms1369, %f40000000 : f32
          %elem_tm1372 = arith.mulf %elem_ms1369, %fc0000000 : f32
          %elem_tt1373 = arith.select %elem_tneg1370, %elem_td1371, %elem_tm1372 : f32
          %elem_tx1374 = math.exp %elem_tt1373 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1375 = arith.subf %f3f800000, %elem_tx1374 : f32
          %elem_tden1376 = arith.addf %f3f800000, %elem_tx1374 : f32
          %elem_tq1377 = arith.divf %elem_tn1375, %elem_tden1376 : f32
          %elem_tf1378 = arith.mulf %elem_tq1377, %fbf800000 : f32
          %elem_th1379 = arith.select %elem_tneg1370, %elem_tf1378, %elem_tq1377 : f32
          %elem_mish1380 = arith.mulf %elem_v1367, %elem_th1379 : f32
          %qdelta27 = arith.subf %elem_mish1380, %mean : f32
          %qsquare27 = arith.mulf %qdelta27, %qdelta27 : f32
          %qnext27 = arith.addf %qcarry27, %qsquare27 : f32
          %qindex28 = arith.addi %qstep_base, %col28 : index
          %elem_w1381 = memref.load %gemm[%qindex28] : memref<8388608xf32>
          %elem_col1382 = arith.remui %qindex28, %k_channels : index
          %elem_w1383 = memref.load %bias[%elem_col1382] : memref<8192xf32>
          %elem_v1384 = arith.addf %elem_w1381, %elem_w1383 : f32
          %elem_w1385 = memref.load %extra[%elem_col1382] : memref<8192xf32>
          %elem_v1386 = arith.addf %elem_v1384, %elem_w1385 : f32
          %elem_p1387 = arith.cmpf ole, %elem_v1386, %fbf800000 : f32
          %elem_v1388 = arith.select %elem_p1387, %fbf800000, %elem_v1386 : f32
          %elem_p1389 = arith.cmpf ole, %f3f800000, %elem_v1388 : f32
          %elem_v1390 = arith.select %elem_p1389, %f3f800000, %elem_v1388 : f32
          %elem_mx1391 = math.exp %elem_v1390 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1392 = math.log1p %elem_mx1391 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1393 = arith.cmpf ogt, %f00000000, %elem_ms1392 : f32
          %elem_td1394 = arith.mulf %elem_ms1392, %f40000000 : f32
          %elem_tm1395 = arith.mulf %elem_ms1392, %fc0000000 : f32
          %elem_tt1396 = arith.select %elem_tneg1393, %elem_td1394, %elem_tm1395 : f32
          %elem_tx1397 = math.exp %elem_tt1396 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1398 = arith.subf %f3f800000, %elem_tx1397 : f32
          %elem_tden1399 = arith.addf %f3f800000, %elem_tx1397 : f32
          %elem_tq1400 = arith.divf %elem_tn1398, %elem_tden1399 : f32
          %elem_tf1401 = arith.mulf %elem_tq1400, %fbf800000 : f32
          %elem_th1402 = arith.select %elem_tneg1393, %elem_tf1401, %elem_tq1400 : f32
          %elem_mish1403 = arith.mulf %elem_v1390, %elem_th1402 : f32
          %qdelta28 = arith.subf %elem_mish1403, %mean : f32
          %qsquare28 = arith.mulf %qdelta28, %qdelta28 : f32
          %qnext28 = arith.addf %qcarry28, %qsquare28 : f32
          %qindex29 = arith.addi %qstep_base, %col29 : index
          %elem_w1404 = memref.load %gemm[%qindex29] : memref<8388608xf32>
          %elem_col1405 = arith.remui %qindex29, %k_channels : index
          %elem_w1406 = memref.load %bias[%elem_col1405] : memref<8192xf32>
          %elem_v1407 = arith.addf %elem_w1404, %elem_w1406 : f32
          %elem_w1408 = memref.load %extra[%elem_col1405] : memref<8192xf32>
          %elem_v1409 = arith.addf %elem_v1407, %elem_w1408 : f32
          %elem_p1410 = arith.cmpf ole, %elem_v1409, %fbf800000 : f32
          %elem_v1411 = arith.select %elem_p1410, %fbf800000, %elem_v1409 : f32
          %elem_p1412 = arith.cmpf ole, %f3f800000, %elem_v1411 : f32
          %elem_v1413 = arith.select %elem_p1412, %f3f800000, %elem_v1411 : f32
          %elem_mx1414 = math.exp %elem_v1413 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1415 = math.log1p %elem_mx1414 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1416 = arith.cmpf ogt, %f00000000, %elem_ms1415 : f32
          %elem_td1417 = arith.mulf %elem_ms1415, %f40000000 : f32
          %elem_tm1418 = arith.mulf %elem_ms1415, %fc0000000 : f32
          %elem_tt1419 = arith.select %elem_tneg1416, %elem_td1417, %elem_tm1418 : f32
          %elem_tx1420 = math.exp %elem_tt1419 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1421 = arith.subf %f3f800000, %elem_tx1420 : f32
          %elem_tden1422 = arith.addf %f3f800000, %elem_tx1420 : f32
          %elem_tq1423 = arith.divf %elem_tn1421, %elem_tden1422 : f32
          %elem_tf1424 = arith.mulf %elem_tq1423, %fbf800000 : f32
          %elem_th1425 = arith.select %elem_tneg1416, %elem_tf1424, %elem_tq1423 : f32
          %elem_mish1426 = arith.mulf %elem_v1413, %elem_th1425 : f32
          %qdelta29 = arith.subf %elem_mish1426, %mean : f32
          %qsquare29 = arith.mulf %qdelta29, %qdelta29 : f32
          %qnext29 = arith.addf %qcarry29, %qsquare29 : f32
          %qindex30 = arith.addi %qstep_base, %col30 : index
          %elem_w1427 = memref.load %gemm[%qindex30] : memref<8388608xf32>
          %elem_col1428 = arith.remui %qindex30, %k_channels : index
          %elem_w1429 = memref.load %bias[%elem_col1428] : memref<8192xf32>
          %elem_v1430 = arith.addf %elem_w1427, %elem_w1429 : f32
          %elem_w1431 = memref.load %extra[%elem_col1428] : memref<8192xf32>
          %elem_v1432 = arith.addf %elem_v1430, %elem_w1431 : f32
          %elem_p1433 = arith.cmpf ole, %elem_v1432, %fbf800000 : f32
          %elem_v1434 = arith.select %elem_p1433, %fbf800000, %elem_v1432 : f32
          %elem_p1435 = arith.cmpf ole, %f3f800000, %elem_v1434 : f32
          %elem_v1436 = arith.select %elem_p1435, %f3f800000, %elem_v1434 : f32
          %elem_mx1437 = math.exp %elem_v1436 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1438 = math.log1p %elem_mx1437 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1439 = arith.cmpf ogt, %f00000000, %elem_ms1438 : f32
          %elem_td1440 = arith.mulf %elem_ms1438, %f40000000 : f32
          %elem_tm1441 = arith.mulf %elem_ms1438, %fc0000000 : f32
          %elem_tt1442 = arith.select %elem_tneg1439, %elem_td1440, %elem_tm1441 : f32
          %elem_tx1443 = math.exp %elem_tt1442 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1444 = arith.subf %f3f800000, %elem_tx1443 : f32
          %elem_tden1445 = arith.addf %f3f800000, %elem_tx1443 : f32
          %elem_tq1446 = arith.divf %elem_tn1444, %elem_tden1445 : f32
          %elem_tf1447 = arith.mulf %elem_tq1446, %fbf800000 : f32
          %elem_th1448 = arith.select %elem_tneg1439, %elem_tf1447, %elem_tq1446 : f32
          %elem_mish1449 = arith.mulf %elem_v1436, %elem_th1448 : f32
          %qdelta30 = arith.subf %elem_mish1449, %mean : f32
          %qsquare30 = arith.mulf %qdelta30, %qdelta30 : f32
          %qnext30 = arith.addf %qcarry30, %qsquare30 : f32
          %qindex31 = arith.addi %qstep_base, %col31 : index
          %elem_w1450 = memref.load %gemm[%qindex31] : memref<8388608xf32>
          %elem_col1451 = arith.remui %qindex31, %k_channels : index
          %elem_w1452 = memref.load %bias[%elem_col1451] : memref<8192xf32>
          %elem_v1453 = arith.addf %elem_w1450, %elem_w1452 : f32
          %elem_w1454 = memref.load %extra[%elem_col1451] : memref<8192xf32>
          %elem_v1455 = arith.addf %elem_v1453, %elem_w1454 : f32
          %elem_p1456 = arith.cmpf ole, %elem_v1455, %fbf800000 : f32
          %elem_v1457 = arith.select %elem_p1456, %fbf800000, %elem_v1455 : f32
          %elem_p1458 = arith.cmpf ole, %f3f800000, %elem_v1457 : f32
          %elem_v1459 = arith.select %elem_p1458, %f3f800000, %elem_v1457 : f32
          %elem_mx1460 = math.exp %elem_v1459 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_ms1461 = math.log1p %elem_mx1460 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
          %elem_tneg1462 = arith.cmpf ogt, %f00000000, %elem_ms1461 : f32
          %elem_td1463 = arith.mulf %elem_ms1461, %f40000000 : f32
          %elem_tm1464 = arith.mulf %elem_ms1461, %fc0000000 : f32
          %elem_tt1465 = arith.select %elem_tneg1462, %elem_td1463, %elem_tm1464 : f32
          %elem_tx1466 = math.exp %elem_tt1465 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %elem_tn1467 = arith.subf %f3f800000, %elem_tx1466 : f32
          %elem_tden1468 = arith.addf %f3f800000, %elem_tx1466 : f32
          %elem_tq1469 = arith.divf %elem_tn1467, %elem_tden1468 : f32
          %elem_tf1470 = arith.mulf %elem_tq1469, %fbf800000 : f32
          %elem_th1471 = arith.select %elem_tneg1462, %elem_tf1470, %elem_tq1469 : f32
          %elem_mish1472 = arith.mulf %elem_v1459, %elem_th1471 : f32
          %qdelta31 = arith.subf %elem_mish1472, %mean : f32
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
        %index = arith.addi %base, %column : index
        %elem_w1473 = memref.load %gemm[%index] : memref<8388608xf32>
        %elem_col1474 = arith.remui %index, %k_channels : index
        %elem_w1475 = memref.load %bias[%elem_col1474] : memref<8192xf32>
        %elem_v1476 = arith.addf %elem_w1473, %elem_w1475 : f32
        %elem_w1477 = memref.load %extra[%elem_col1474] : memref<8192xf32>
        %elem_v1478 = arith.addf %elem_v1476, %elem_w1477 : f32
        %elem_p1479 = arith.cmpf ole, %elem_v1478, %fbf800000 : f32
        %elem_v1480 = arith.select %elem_p1479, %fbf800000, %elem_v1478 : f32
        %elem_p1481 = arith.cmpf ole, %f3f800000, %elem_v1480 : f32
        %elem_v1482 = arith.select %elem_p1481, %f3f800000, %elem_v1480 : f32
        %elem_mx1483 = math.exp %elem_v1482 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %elem_ms1484 = math.log1p %elem_mx1483 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
        %elem_tneg1485 = arith.cmpf ogt, %f00000000, %elem_ms1484 : f32
        %elem_td1486 = arith.mulf %elem_ms1484, %f40000000 : f32
        %elem_tm1487 = arith.mulf %elem_ms1484, %fc0000000 : f32
        %elem_tt1488 = arith.select %elem_tneg1485, %elem_td1486, %elem_tm1487 : f32
        %elem_tx1489 = math.exp %elem_tt1488 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %elem_tn1490 = arith.subf %f3f800000, %elem_tx1489 : f32
        %elem_tden1491 = arith.addf %f3f800000, %elem_tx1489 : f32
        %elem_tq1492 = arith.divf %elem_tn1490, %elem_tden1491 : f32
        %elem_tf1493 = arith.mulf %elem_tq1492, %fbf800000 : f32
        %elem_th1494 = arith.select %elem_tneg1485, %elem_tf1493, %elem_tq1492 : f32
        %elem_mish1495 = arith.mulf %elem_v1482, %elem_th1494 : f32
        %delta = arith.subf %elem_mish1495, %mean : f32
        %normalized = arith.divf %delta, %root : f32
        %affine_flat = arith.addi %base, %column : index
        %affine_channel = arith.remui %affine_flat, %affine_size : index
        %weight = memref.load %gamma[%affine_channel] : memref<8192xf32>
        %scaled = arith.mulf %normalized, %weight : f32
        %shift = memref.load %beta[%affine_channel] : memref<8192xf32>
        %affine = arith.addf %scaled, %shift : f32
        memref.store %affine, %out[%index] : memref<8388608xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
