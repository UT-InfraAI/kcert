"""KCert pass schedule for l3_model_24 (h100@v0, model_24_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')

CANDIDATES: dict[str, str] = {
    '77178eecc848953aee698b38ba4d93d8bd508a740cffddff12bd0421f9955111': """\
module {
  func.func @s34_archived_conv_gemv_warp_in33(%v0: memref<1152xf32>, %v1: memref<1152xf32>, %v2: index, %v3: memref<1152xf32>, %v4: memref<82944xf32>, %v5: memref<288xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x00000000 : f32
    %v10 = arith.constant 0x3F800000 : f32
    %v11 = arith.constant 0xBF800000 : f32
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 144 : index
    %v15 = arith.constant 18 : index
    %v16 = arith.constant 32 : index
    %v17 = arith.constant 576 : index
    %v18 = arith.constant 576 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 2 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 4 : index
    %v24 = arith.constant 5 : index
    %v25 = arith.constant 6 : index
    %v26 = arith.constant 7 : index
    %v27 = arith.constant 8 : index
    %v28 = arith.constant 9 : index
    %v29 = arith.constant 10 : index
    %v30 = arith.constant 11 : index
    %v31 = arith.constant 12 : index
    %v32 = arith.constant 13 : index
    %v33 = arith.constant 14 : index
    %v34 = arith.constant 15 : index
    %v35 = arith.constant 16 : index
    %v36 = arith.constant 17 : index
    %v37 = arith.constant 18 : index
    %v38 = arith.constant 19 : index
    %v39 = arith.constant 20 : index
    %v40 = arith.constant 21 : index
    %v41 = arith.constant 22 : index
    %v42 = arith.constant 23 : index
    %v43 = arith.constant 24 : index
    %v44 = arith.constant 25 : index
    %v45 = arith.constant 26 : index
    %v46 = arith.constant 27 : index
    %v47 = arith.constant 28 : index
    %v48 = arith.constant 29 : index
    %v49 = arith.constant 30 : index
    %v50 = arith.constant 31 : index
    %v51 = arith.constant 0x00000000 : f32
    scf.for %v52 = %v12 to %v6 step %v13 {
      %v53 = arith.muli %v52, %v17 : index
      %v54 = arith.muli %v52, %v14 : index
      scf.for %v55 = %v12 to %v14 step %v13 {
        %v56 = arith.muli %v55, %v18 : index
        %v477, %v478, %v479, %v480, %v481, %v482, %v483, %v484, %v485, %v486, %v487, %v488, %v489, %v490, %v491, %v492, %v493, %v494, %v495, %v496, %v497, %v498, %v499, %v500, %v501, %v502, %v503, %v504, %v505, %v506, %v507, %v508 = scf.for %v57 = %v12 to %v15 step %v13 iter_args(%v58 = %v51, %v59 = %v51, %v60 = %v51, %v61 = %v51, %v62 = %v51, %v63 = %v51, %v64 = %v51, %v65 = %v51, %v66 = %v51, %v67 = %v51, %v68 = %v51, %v69 = %v51, %v70 = %v51, %v71 = %v51, %v72 = %v51, %v73 = %v51, %v74 = %v51, %v75 = %v51, %v76 = %v51, %v77 = %v51, %v78 = %v51, %v79 = %v51, %v80 = %v51, %v81 = %v51, %v82 = %v51, %v83 = %v51, %v84 = %v51, %v85 = %v51, %v86 = %v51, %v87 = %v51, %v88 = %v51, %v89 = %v51) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %v90 = arith.muli %v57, %v16 : index
          %v91 = arith.addi %v53, %v90 : index
          %v92 = arith.addi %v56, %v90 : index
          %v93 = arith.addi %v91, %v19 : index
          %v94 = arith.addi %v92, %v19 : index
          %v95 = memref.load %v0[%v93] : memref<1152xf32>
          %v96 = arith.cmpf ogt, %v9, %v95 : f32
          %v97 = arith.mulf %v95, %v11 : f32
          %v98 = arith.select %v96, %v95, %v97 : f32
          %v99 = math.exp %v98 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v100 = arith.addf %v10, %v99 : f32
          %v101 = arith.select %v96, %v99, %v10 : f32
          %v102 = arith.divf %v101, %v100 : f32
          %v103 = memref.load %v4[%v94] : memref<82944xf32>
          %v104 = math.fma %v102, %v103, %v58 : f32
          %v105 = arith.addi %v91, %v20 : index
          %v106 = arith.addi %v92, %v20 : index
          %v107 = memref.load %v0[%v105] : memref<1152xf32>
          %v108 = arith.cmpf ogt, %v9, %v107 : f32
          %v109 = arith.mulf %v107, %v11 : f32
          %v110 = arith.select %v108, %v107, %v109 : f32
          %v111 = math.exp %v110 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v112 = arith.addf %v10, %v111 : f32
          %v113 = arith.select %v108, %v111, %v10 : f32
          %v114 = arith.divf %v113, %v112 : f32
          %v115 = memref.load %v4[%v106] : memref<82944xf32>
          %v116 = math.fma %v114, %v115, %v59 : f32
          %v117 = arith.addi %v91, %v21 : index
          %v118 = arith.addi %v92, %v21 : index
          %v119 = memref.load %v0[%v117] : memref<1152xf32>
          %v120 = arith.cmpf ogt, %v9, %v119 : f32
          %v121 = arith.mulf %v119, %v11 : f32
          %v122 = arith.select %v120, %v119, %v121 : f32
          %v123 = math.exp %v122 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v124 = arith.addf %v10, %v123 : f32
          %v125 = arith.select %v120, %v123, %v10 : f32
          %v126 = arith.divf %v125, %v124 : f32
          %v127 = memref.load %v4[%v118] : memref<82944xf32>
          %v128 = math.fma %v126, %v127, %v60 : f32
          %v129 = arith.addi %v91, %v22 : index
          %v130 = arith.addi %v92, %v22 : index
          %v131 = memref.load %v0[%v129] : memref<1152xf32>
          %v132 = arith.cmpf ogt, %v9, %v131 : f32
          %v133 = arith.mulf %v131, %v11 : f32
          %v134 = arith.select %v132, %v131, %v133 : f32
          %v135 = math.exp %v134 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v136 = arith.addf %v10, %v135 : f32
          %v137 = arith.select %v132, %v135, %v10 : f32
          %v138 = arith.divf %v137, %v136 : f32
          %v139 = memref.load %v4[%v130] : memref<82944xf32>
          %v140 = math.fma %v138, %v139, %v61 : f32
          %v141 = arith.addi %v91, %v23 : index
          %v142 = arith.addi %v92, %v23 : index
          %v143 = memref.load %v0[%v141] : memref<1152xf32>
          %v144 = arith.cmpf ogt, %v9, %v143 : f32
          %v145 = arith.mulf %v143, %v11 : f32
          %v146 = arith.select %v144, %v143, %v145 : f32
          %v147 = math.exp %v146 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v148 = arith.addf %v10, %v147 : f32
          %v149 = arith.select %v144, %v147, %v10 : f32
          %v150 = arith.divf %v149, %v148 : f32
          %v151 = memref.load %v4[%v142] : memref<82944xf32>
          %v152 = math.fma %v150, %v151, %v62 : f32
          %v153 = arith.addi %v91, %v24 : index
          %v154 = arith.addi %v92, %v24 : index
          %v155 = memref.load %v0[%v153] : memref<1152xf32>
          %v156 = arith.cmpf ogt, %v9, %v155 : f32
          %v157 = arith.mulf %v155, %v11 : f32
          %v158 = arith.select %v156, %v155, %v157 : f32
          %v159 = math.exp %v158 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v160 = arith.addf %v10, %v159 : f32
          %v161 = arith.select %v156, %v159, %v10 : f32
          %v162 = arith.divf %v161, %v160 : f32
          %v163 = memref.load %v4[%v154] : memref<82944xf32>
          %v164 = math.fma %v162, %v163, %v63 : f32
          %v165 = arith.addi %v91, %v25 : index
          %v166 = arith.addi %v92, %v25 : index
          %v167 = memref.load %v0[%v165] : memref<1152xf32>
          %v168 = arith.cmpf ogt, %v9, %v167 : f32
          %v169 = arith.mulf %v167, %v11 : f32
          %v170 = arith.select %v168, %v167, %v169 : f32
          %v171 = math.exp %v170 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v172 = arith.addf %v10, %v171 : f32
          %v173 = arith.select %v168, %v171, %v10 : f32
          %v174 = arith.divf %v173, %v172 : f32
          %v175 = memref.load %v4[%v166] : memref<82944xf32>
          %v176 = math.fma %v174, %v175, %v64 : f32
          %v177 = arith.addi %v91, %v26 : index
          %v178 = arith.addi %v92, %v26 : index
          %v179 = memref.load %v0[%v177] : memref<1152xf32>
          %v180 = arith.cmpf ogt, %v9, %v179 : f32
          %v181 = arith.mulf %v179, %v11 : f32
          %v182 = arith.select %v180, %v179, %v181 : f32
          %v183 = math.exp %v182 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v184 = arith.addf %v10, %v183 : f32
          %v185 = arith.select %v180, %v183, %v10 : f32
          %v186 = arith.divf %v185, %v184 : f32
          %v187 = memref.load %v4[%v178] : memref<82944xf32>
          %v188 = math.fma %v186, %v187, %v65 : f32
          %v189 = arith.addi %v91, %v27 : index
          %v190 = arith.addi %v92, %v27 : index
          %v191 = memref.load %v0[%v189] : memref<1152xf32>
          %v192 = arith.cmpf ogt, %v9, %v191 : f32
          %v193 = arith.mulf %v191, %v11 : f32
          %v194 = arith.select %v192, %v191, %v193 : f32
          %v195 = math.exp %v194 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v196 = arith.addf %v10, %v195 : f32
          %v197 = arith.select %v192, %v195, %v10 : f32
          %v198 = arith.divf %v197, %v196 : f32
          %v199 = memref.load %v4[%v190] : memref<82944xf32>
          %v200 = math.fma %v198, %v199, %v66 : f32
          %v201 = arith.addi %v91, %v28 : index
          %v202 = arith.addi %v92, %v28 : index
          %v203 = memref.load %v0[%v201] : memref<1152xf32>
          %v204 = arith.cmpf ogt, %v9, %v203 : f32
          %v205 = arith.mulf %v203, %v11 : f32
          %v206 = arith.select %v204, %v203, %v205 : f32
          %v207 = math.exp %v206 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v208 = arith.addf %v10, %v207 : f32
          %v209 = arith.select %v204, %v207, %v10 : f32
          %v210 = arith.divf %v209, %v208 : f32
          %v211 = memref.load %v4[%v202] : memref<82944xf32>
          %v212 = math.fma %v210, %v211, %v67 : f32
          %v213 = arith.addi %v91, %v29 : index
          %v214 = arith.addi %v92, %v29 : index
          %v215 = memref.load %v0[%v213] : memref<1152xf32>
          %v216 = arith.cmpf ogt, %v9, %v215 : f32
          %v217 = arith.mulf %v215, %v11 : f32
          %v218 = arith.select %v216, %v215, %v217 : f32
          %v219 = math.exp %v218 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v220 = arith.addf %v10, %v219 : f32
          %v221 = arith.select %v216, %v219, %v10 : f32
          %v222 = arith.divf %v221, %v220 : f32
          %v223 = memref.load %v4[%v214] : memref<82944xf32>
          %v224 = math.fma %v222, %v223, %v68 : f32
          %v225 = arith.addi %v91, %v30 : index
          %v226 = arith.addi %v92, %v30 : index
          %v227 = memref.load %v0[%v225] : memref<1152xf32>
          %v228 = arith.cmpf ogt, %v9, %v227 : f32
          %v229 = arith.mulf %v227, %v11 : f32
          %v230 = arith.select %v228, %v227, %v229 : f32
          %v231 = math.exp %v230 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v232 = arith.addf %v10, %v231 : f32
          %v233 = arith.select %v228, %v231, %v10 : f32
          %v234 = arith.divf %v233, %v232 : f32
          %v235 = memref.load %v4[%v226] : memref<82944xf32>
          %v236 = math.fma %v234, %v235, %v69 : f32
          %v237 = arith.addi %v91, %v31 : index
          %v238 = arith.addi %v92, %v31 : index
          %v239 = memref.load %v0[%v237] : memref<1152xf32>
          %v240 = arith.cmpf ogt, %v9, %v239 : f32
          %v241 = arith.mulf %v239, %v11 : f32
          %v242 = arith.select %v240, %v239, %v241 : f32
          %v243 = math.exp %v242 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v244 = arith.addf %v10, %v243 : f32
          %v245 = arith.select %v240, %v243, %v10 : f32
          %v246 = arith.divf %v245, %v244 : f32
          %v247 = memref.load %v4[%v238] : memref<82944xf32>
          %v248 = math.fma %v246, %v247, %v70 : f32
          %v249 = arith.addi %v91, %v32 : index
          %v250 = arith.addi %v92, %v32 : index
          %v251 = memref.load %v0[%v249] : memref<1152xf32>
          %v252 = arith.cmpf ogt, %v9, %v251 : f32
          %v253 = arith.mulf %v251, %v11 : f32
          %v254 = arith.select %v252, %v251, %v253 : f32
          %v255 = math.exp %v254 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v256 = arith.addf %v10, %v255 : f32
          %v257 = arith.select %v252, %v255, %v10 : f32
          %v258 = arith.divf %v257, %v256 : f32
          %v259 = memref.load %v4[%v250] : memref<82944xf32>
          %v260 = math.fma %v258, %v259, %v71 : f32
          %v261 = arith.addi %v91, %v33 : index
          %v262 = arith.addi %v92, %v33 : index
          %v263 = memref.load %v0[%v261] : memref<1152xf32>
          %v264 = arith.cmpf ogt, %v9, %v263 : f32
          %v265 = arith.mulf %v263, %v11 : f32
          %v266 = arith.select %v264, %v263, %v265 : f32
          %v267 = math.exp %v266 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v268 = arith.addf %v10, %v267 : f32
          %v269 = arith.select %v264, %v267, %v10 : f32
          %v270 = arith.divf %v269, %v268 : f32
          %v271 = memref.load %v4[%v262] : memref<82944xf32>
          %v272 = math.fma %v270, %v271, %v72 : f32
          %v273 = arith.addi %v91, %v34 : index
          %v274 = arith.addi %v92, %v34 : index
          %v275 = memref.load %v0[%v273] : memref<1152xf32>
          %v276 = arith.cmpf ogt, %v9, %v275 : f32
          %v277 = arith.mulf %v275, %v11 : f32
          %v278 = arith.select %v276, %v275, %v277 : f32
          %v279 = math.exp %v278 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v280 = arith.addf %v10, %v279 : f32
          %v281 = arith.select %v276, %v279, %v10 : f32
          %v282 = arith.divf %v281, %v280 : f32
          %v283 = memref.load %v4[%v274] : memref<82944xf32>
          %v284 = math.fma %v282, %v283, %v73 : f32
          %v285 = arith.addi %v91, %v35 : index
          %v286 = arith.addi %v92, %v35 : index
          %v287 = memref.load %v0[%v285] : memref<1152xf32>
          %v288 = arith.cmpf ogt, %v9, %v287 : f32
          %v289 = arith.mulf %v287, %v11 : f32
          %v290 = arith.select %v288, %v287, %v289 : f32
          %v291 = math.exp %v290 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v292 = arith.addf %v10, %v291 : f32
          %v293 = arith.select %v288, %v291, %v10 : f32
          %v294 = arith.divf %v293, %v292 : f32
          %v295 = memref.load %v4[%v286] : memref<82944xf32>
          %v296 = math.fma %v294, %v295, %v74 : f32
          %v297 = arith.addi %v91, %v36 : index
          %v298 = arith.addi %v92, %v36 : index
          %v299 = memref.load %v0[%v297] : memref<1152xf32>
          %v300 = arith.cmpf ogt, %v9, %v299 : f32
          %v301 = arith.mulf %v299, %v11 : f32
          %v302 = arith.select %v300, %v299, %v301 : f32
          %v303 = math.exp %v302 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v304 = arith.addf %v10, %v303 : f32
          %v305 = arith.select %v300, %v303, %v10 : f32
          %v306 = arith.divf %v305, %v304 : f32
          %v307 = memref.load %v4[%v298] : memref<82944xf32>
          %v308 = math.fma %v306, %v307, %v75 : f32
          %v309 = arith.addi %v91, %v37 : index
          %v310 = arith.addi %v92, %v37 : index
          %v311 = memref.load %v0[%v309] : memref<1152xf32>
          %v312 = arith.cmpf ogt, %v9, %v311 : f32
          %v313 = arith.mulf %v311, %v11 : f32
          %v314 = arith.select %v312, %v311, %v313 : f32
          %v315 = math.exp %v314 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v316 = arith.addf %v10, %v315 : f32
          %v317 = arith.select %v312, %v315, %v10 : f32
          %v318 = arith.divf %v317, %v316 : f32
          %v319 = memref.load %v4[%v310] : memref<82944xf32>
          %v320 = math.fma %v318, %v319, %v76 : f32
          %v321 = arith.addi %v91, %v38 : index
          %v322 = arith.addi %v92, %v38 : index
          %v323 = memref.load %v0[%v321] : memref<1152xf32>
          %v324 = arith.cmpf ogt, %v9, %v323 : f32
          %v325 = arith.mulf %v323, %v11 : f32
          %v326 = arith.select %v324, %v323, %v325 : f32
          %v327 = math.exp %v326 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v328 = arith.addf %v10, %v327 : f32
          %v329 = arith.select %v324, %v327, %v10 : f32
          %v330 = arith.divf %v329, %v328 : f32
          %v331 = memref.load %v4[%v322] : memref<82944xf32>
          %v332 = math.fma %v330, %v331, %v77 : f32
          %v333 = arith.addi %v91, %v39 : index
          %v334 = arith.addi %v92, %v39 : index
          %v335 = memref.load %v0[%v333] : memref<1152xf32>
          %v336 = arith.cmpf ogt, %v9, %v335 : f32
          %v337 = arith.mulf %v335, %v11 : f32
          %v338 = arith.select %v336, %v335, %v337 : f32
          %v339 = math.exp %v338 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v340 = arith.addf %v10, %v339 : f32
          %v341 = arith.select %v336, %v339, %v10 : f32
          %v342 = arith.divf %v341, %v340 : f32
          %v343 = memref.load %v4[%v334] : memref<82944xf32>
          %v344 = math.fma %v342, %v343, %v78 : f32
          %v345 = arith.addi %v91, %v40 : index
          %v346 = arith.addi %v92, %v40 : index
          %v347 = memref.load %v0[%v345] : memref<1152xf32>
          %v348 = arith.cmpf ogt, %v9, %v347 : f32
          %v349 = arith.mulf %v347, %v11 : f32
          %v350 = arith.select %v348, %v347, %v349 : f32
          %v351 = math.exp %v350 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v352 = arith.addf %v10, %v351 : f32
          %v353 = arith.select %v348, %v351, %v10 : f32
          %v354 = arith.divf %v353, %v352 : f32
          %v355 = memref.load %v4[%v346] : memref<82944xf32>
          %v356 = math.fma %v354, %v355, %v79 : f32
          %v357 = arith.addi %v91, %v41 : index
          %v358 = arith.addi %v92, %v41 : index
          %v359 = memref.load %v0[%v357] : memref<1152xf32>
          %v360 = arith.cmpf ogt, %v9, %v359 : f32
          %v361 = arith.mulf %v359, %v11 : f32
          %v362 = arith.select %v360, %v359, %v361 : f32
          %v363 = math.exp %v362 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v364 = arith.addf %v10, %v363 : f32
          %v365 = arith.select %v360, %v363, %v10 : f32
          %v366 = arith.divf %v365, %v364 : f32
          %v367 = memref.load %v4[%v358] : memref<82944xf32>
          %v368 = math.fma %v366, %v367, %v80 : f32
          %v369 = arith.addi %v91, %v42 : index
          %v370 = arith.addi %v92, %v42 : index
          %v371 = memref.load %v0[%v369] : memref<1152xf32>
          %v372 = arith.cmpf ogt, %v9, %v371 : f32
          %v373 = arith.mulf %v371, %v11 : f32
          %v374 = arith.select %v372, %v371, %v373 : f32
          %v375 = math.exp %v374 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v376 = arith.addf %v10, %v375 : f32
          %v377 = arith.select %v372, %v375, %v10 : f32
          %v378 = arith.divf %v377, %v376 : f32
          %v379 = memref.load %v4[%v370] : memref<82944xf32>
          %v380 = math.fma %v378, %v379, %v81 : f32
          %v381 = arith.addi %v91, %v43 : index
          %v382 = arith.addi %v92, %v43 : index
          %v383 = memref.load %v0[%v381] : memref<1152xf32>
          %v384 = arith.cmpf ogt, %v9, %v383 : f32
          %v385 = arith.mulf %v383, %v11 : f32
          %v386 = arith.select %v384, %v383, %v385 : f32
          %v387 = math.exp %v386 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v388 = arith.addf %v10, %v387 : f32
          %v389 = arith.select %v384, %v387, %v10 : f32
          %v390 = arith.divf %v389, %v388 : f32
          %v391 = memref.load %v4[%v382] : memref<82944xf32>
          %v392 = math.fma %v390, %v391, %v82 : f32
          %v393 = arith.addi %v91, %v44 : index
          %v394 = arith.addi %v92, %v44 : index
          %v395 = memref.load %v0[%v393] : memref<1152xf32>
          %v396 = arith.cmpf ogt, %v9, %v395 : f32
          %v397 = arith.mulf %v395, %v11 : f32
          %v398 = arith.select %v396, %v395, %v397 : f32
          %v399 = math.exp %v398 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v400 = arith.addf %v10, %v399 : f32
          %v401 = arith.select %v396, %v399, %v10 : f32
          %v402 = arith.divf %v401, %v400 : f32
          %v403 = memref.load %v4[%v394] : memref<82944xf32>
          %v404 = math.fma %v402, %v403, %v83 : f32
          %v405 = arith.addi %v91, %v45 : index
          %v406 = arith.addi %v92, %v45 : index
          %v407 = memref.load %v0[%v405] : memref<1152xf32>
          %v408 = arith.cmpf ogt, %v9, %v407 : f32
          %v409 = arith.mulf %v407, %v11 : f32
          %v410 = arith.select %v408, %v407, %v409 : f32
          %v411 = math.exp %v410 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v412 = arith.addf %v10, %v411 : f32
          %v413 = arith.select %v408, %v411, %v10 : f32
          %v414 = arith.divf %v413, %v412 : f32
          %v415 = memref.load %v4[%v406] : memref<82944xf32>
          %v416 = math.fma %v414, %v415, %v84 : f32
          %v417 = arith.addi %v91, %v46 : index
          %v418 = arith.addi %v92, %v46 : index
          %v419 = memref.load %v0[%v417] : memref<1152xf32>
          %v420 = arith.cmpf ogt, %v9, %v419 : f32
          %v421 = arith.mulf %v419, %v11 : f32
          %v422 = arith.select %v420, %v419, %v421 : f32
          %v423 = math.exp %v422 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v424 = arith.addf %v10, %v423 : f32
          %v425 = arith.select %v420, %v423, %v10 : f32
          %v426 = arith.divf %v425, %v424 : f32
          %v427 = memref.load %v4[%v418] : memref<82944xf32>
          %v428 = math.fma %v426, %v427, %v85 : f32
          %v429 = arith.addi %v91, %v47 : index
          %v430 = arith.addi %v92, %v47 : index
          %v431 = memref.load %v0[%v429] : memref<1152xf32>
          %v432 = arith.cmpf ogt, %v9, %v431 : f32
          %v433 = arith.mulf %v431, %v11 : f32
          %v434 = arith.select %v432, %v431, %v433 : f32
          %v435 = math.exp %v434 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v436 = arith.addf %v10, %v435 : f32
          %v437 = arith.select %v432, %v435, %v10 : f32
          %v438 = arith.divf %v437, %v436 : f32
          %v439 = memref.load %v4[%v430] : memref<82944xf32>
          %v440 = math.fma %v438, %v439, %v86 : f32
          %v441 = arith.addi %v91, %v48 : index
          %v442 = arith.addi %v92, %v48 : index
          %v443 = memref.load %v0[%v441] : memref<1152xf32>
          %v444 = arith.cmpf ogt, %v9, %v443 : f32
          %v445 = arith.mulf %v443, %v11 : f32
          %v446 = arith.select %v444, %v443, %v445 : f32
          %v447 = math.exp %v446 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v448 = arith.addf %v10, %v447 : f32
          %v449 = arith.select %v444, %v447, %v10 : f32
          %v450 = arith.divf %v449, %v448 : f32
          %v451 = memref.load %v4[%v442] : memref<82944xf32>
          %v452 = math.fma %v450, %v451, %v87 : f32
          %v453 = arith.addi %v91, %v49 : index
          %v454 = arith.addi %v92, %v49 : index
          %v455 = memref.load %v0[%v453] : memref<1152xf32>
          %v456 = arith.cmpf ogt, %v9, %v455 : f32
          %v457 = arith.mulf %v455, %v11 : f32
          %v458 = arith.select %v456, %v455, %v457 : f32
          %v459 = math.exp %v458 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v460 = arith.addf %v10, %v459 : f32
          %v461 = arith.select %v456, %v459, %v10 : f32
          %v462 = arith.divf %v461, %v460 : f32
          %v463 = memref.load %v4[%v454] : memref<82944xf32>
          %v464 = math.fma %v462, %v463, %v88 : f32
          %v465 = arith.addi %v91, %v50 : index
          %v466 = arith.addi %v92, %v50 : index
          %v467 = memref.load %v0[%v465] : memref<1152xf32>
          %v468 = arith.cmpf ogt, %v9, %v467 : f32
          %v469 = arith.mulf %v467, %v11 : f32
          %v470 = arith.select %v468, %v467, %v469 : f32
          %v471 = math.exp %v470 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v472 = arith.addf %v10, %v471 : f32
          %v473 = arith.select %v468, %v471, %v10 : f32
          %v474 = arith.divf %v473, %v472 : f32
          %v475 = memref.load %v4[%v466] : memref<82944xf32>
          %v476 = math.fma %v474, %v475, %v89 : f32
          scf.yield %v104, %v116, %v128, %v140, %v152, %v164, %v176, %v188, %v200, %v212, %v224, %v236, %v248, %v260, %v272, %v284, %v296, %v308, %v320, %v332, %v344, %v356, %v368, %v380, %v392, %v404, %v416, %v428, %v440, %v452, %v464, %v476 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        }
        %v509 = arith.addf %v477, %v493 : f32
        %v510 = arith.addf %v478, %v494 : f32
        %v511 = arith.addf %v479, %v495 : f32
        %v512 = arith.addf %v480, %v496 : f32
        %v513 = arith.addf %v481, %v497 : f32
        %v514 = arith.addf %v482, %v498 : f32
        %v515 = arith.addf %v483, %v499 : f32
        %v516 = arith.addf %v484, %v500 : f32
        %v517 = arith.addf %v485, %v501 : f32
        %v518 = arith.addf %v486, %v502 : f32
        %v519 = arith.addf %v487, %v503 : f32
        %v520 = arith.addf %v488, %v504 : f32
        %v521 = arith.addf %v489, %v505 : f32
        %v522 = arith.addf %v490, %v506 : f32
        %v523 = arith.addf %v491, %v507 : f32
        %v524 = arith.addf %v492, %v508 : f32
        %v525 = arith.addf %v509, %v517 : f32
        %v526 = arith.addf %v510, %v518 : f32
        %v527 = arith.addf %v511, %v519 : f32
        %v528 = arith.addf %v512, %v520 : f32
        %v529 = arith.addf %v513, %v521 : f32
        %v530 = arith.addf %v514, %v522 : f32
        %v531 = arith.addf %v515, %v523 : f32
        %v532 = arith.addf %v516, %v524 : f32
        %v533 = arith.addf %v525, %v529 : f32
        %v534 = arith.addf %v526, %v530 : f32
        %v535 = arith.addf %v527, %v531 : f32
        %v536 = arith.addf %v528, %v532 : f32
        %v537 = arith.addf %v533, %v535 : f32
        %v538 = arith.addf %v534, %v536 : f32
        %v539 = arith.addf %v537, %v538 : f32
        %v540 = arith.addi %v54, %v55 : index
        memref.store %v539, %v5[%v540] : memref<288xf32>
      }
    }
    return
  }
}
""",
    'd654344f059afeb71b46757fa9338a19b2b0771b9a2d9b4b0fba61a79c1d56cf': """\
module {
  func.func @s50_archived_conv_gemv_warp_in49(%v0: memref<1728xf32>, %v1: memref<1728xf32>, %v2: index, %v3: memref<1728xf32>, %v4: memref<165888xf32>, %v5: memref<384xf32>, %v6: index) {
    %v7 = arith.constant 0 : index
    %v8 = arith.constant 1 : index
    %v9 = arith.constant 0x00000000 : f32
    %v10 = arith.constant 0x3F800000 : f32
    %v11 = arith.constant 0xBF800000 : f32
    %v12 = arith.constant 0 : index
    %v13 = arith.constant 1 : index
    %v14 = arith.constant 192 : index
    %v15 = arith.constant 27 : index
    %v16 = arith.constant 32 : index
    %v17 = arith.constant 864 : index
    %v18 = arith.constant 864 : index
    %v19 = arith.constant 0 : index
    %v20 = arith.constant 1 : index
    %v21 = arith.constant 2 : index
    %v22 = arith.constant 3 : index
    %v23 = arith.constant 4 : index
    %v24 = arith.constant 5 : index
    %v25 = arith.constant 6 : index
    %v26 = arith.constant 7 : index
    %v27 = arith.constant 8 : index
    %v28 = arith.constant 9 : index
    %v29 = arith.constant 10 : index
    %v30 = arith.constant 11 : index
    %v31 = arith.constant 12 : index
    %v32 = arith.constant 13 : index
    %v33 = arith.constant 14 : index
    %v34 = arith.constant 15 : index
    %v35 = arith.constant 16 : index
    %v36 = arith.constant 17 : index
    %v37 = arith.constant 18 : index
    %v38 = arith.constant 19 : index
    %v39 = arith.constant 20 : index
    %v40 = arith.constant 21 : index
    %v41 = arith.constant 22 : index
    %v42 = arith.constant 23 : index
    %v43 = arith.constant 24 : index
    %v44 = arith.constant 25 : index
    %v45 = arith.constant 26 : index
    %v46 = arith.constant 27 : index
    %v47 = arith.constant 28 : index
    %v48 = arith.constant 29 : index
    %v49 = arith.constant 30 : index
    %v50 = arith.constant 31 : index
    %v51 = arith.constant 0x00000000 : f32
    scf.for %v52 = %v12 to %v6 step %v13 {
      %v53 = arith.muli %v52, %v17 : index
      %v54 = arith.muli %v52, %v14 : index
      scf.for %v55 = %v12 to %v14 step %v13 {
        %v56 = arith.muli %v55, %v18 : index
        %v477, %v478, %v479, %v480, %v481, %v482, %v483, %v484, %v485, %v486, %v487, %v488, %v489, %v490, %v491, %v492, %v493, %v494, %v495, %v496, %v497, %v498, %v499, %v500, %v501, %v502, %v503, %v504, %v505, %v506, %v507, %v508 = scf.for %v57 = %v12 to %v15 step %v13 iter_args(%v58 = %v51, %v59 = %v51, %v60 = %v51, %v61 = %v51, %v62 = %v51, %v63 = %v51, %v64 = %v51, %v65 = %v51, %v66 = %v51, %v67 = %v51, %v68 = %v51, %v69 = %v51, %v70 = %v51, %v71 = %v51, %v72 = %v51, %v73 = %v51, %v74 = %v51, %v75 = %v51, %v76 = %v51, %v77 = %v51, %v78 = %v51, %v79 = %v51, %v80 = %v51, %v81 = %v51, %v82 = %v51, %v83 = %v51, %v84 = %v51, %v85 = %v51, %v86 = %v51, %v87 = %v51, %v88 = %v51, %v89 = %v51) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %v90 = arith.muli %v57, %v16 : index
          %v91 = arith.addi %v53, %v90 : index
          %v92 = arith.addi %v56, %v90 : index
          %v93 = arith.addi %v91, %v19 : index
          %v94 = arith.addi %v92, %v19 : index
          %v95 = memref.load %v0[%v93] : memref<1728xf32>
          %v96 = arith.cmpf ogt, %v9, %v95 : f32
          %v97 = arith.mulf %v95, %v11 : f32
          %v98 = arith.select %v96, %v95, %v97 : f32
          %v99 = math.exp %v98 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v100 = arith.addf %v10, %v99 : f32
          %v101 = arith.select %v96, %v99, %v10 : f32
          %v102 = arith.divf %v101, %v100 : f32
          %v103 = memref.load %v4[%v94] : memref<165888xf32>
          %v104 = math.fma %v102, %v103, %v58 : f32
          %v105 = arith.addi %v91, %v20 : index
          %v106 = arith.addi %v92, %v20 : index
          %v107 = memref.load %v0[%v105] : memref<1728xf32>
          %v108 = arith.cmpf ogt, %v9, %v107 : f32
          %v109 = arith.mulf %v107, %v11 : f32
          %v110 = arith.select %v108, %v107, %v109 : f32
          %v111 = math.exp %v110 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v112 = arith.addf %v10, %v111 : f32
          %v113 = arith.select %v108, %v111, %v10 : f32
          %v114 = arith.divf %v113, %v112 : f32
          %v115 = memref.load %v4[%v106] : memref<165888xf32>
          %v116 = math.fma %v114, %v115, %v59 : f32
          %v117 = arith.addi %v91, %v21 : index
          %v118 = arith.addi %v92, %v21 : index
          %v119 = memref.load %v0[%v117] : memref<1728xf32>
          %v120 = arith.cmpf ogt, %v9, %v119 : f32
          %v121 = arith.mulf %v119, %v11 : f32
          %v122 = arith.select %v120, %v119, %v121 : f32
          %v123 = math.exp %v122 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v124 = arith.addf %v10, %v123 : f32
          %v125 = arith.select %v120, %v123, %v10 : f32
          %v126 = arith.divf %v125, %v124 : f32
          %v127 = memref.load %v4[%v118] : memref<165888xf32>
          %v128 = math.fma %v126, %v127, %v60 : f32
          %v129 = arith.addi %v91, %v22 : index
          %v130 = arith.addi %v92, %v22 : index
          %v131 = memref.load %v0[%v129] : memref<1728xf32>
          %v132 = arith.cmpf ogt, %v9, %v131 : f32
          %v133 = arith.mulf %v131, %v11 : f32
          %v134 = arith.select %v132, %v131, %v133 : f32
          %v135 = math.exp %v134 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v136 = arith.addf %v10, %v135 : f32
          %v137 = arith.select %v132, %v135, %v10 : f32
          %v138 = arith.divf %v137, %v136 : f32
          %v139 = memref.load %v4[%v130] : memref<165888xf32>
          %v140 = math.fma %v138, %v139, %v61 : f32
          %v141 = arith.addi %v91, %v23 : index
          %v142 = arith.addi %v92, %v23 : index
          %v143 = memref.load %v0[%v141] : memref<1728xf32>
          %v144 = arith.cmpf ogt, %v9, %v143 : f32
          %v145 = arith.mulf %v143, %v11 : f32
          %v146 = arith.select %v144, %v143, %v145 : f32
          %v147 = math.exp %v146 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v148 = arith.addf %v10, %v147 : f32
          %v149 = arith.select %v144, %v147, %v10 : f32
          %v150 = arith.divf %v149, %v148 : f32
          %v151 = memref.load %v4[%v142] : memref<165888xf32>
          %v152 = math.fma %v150, %v151, %v62 : f32
          %v153 = arith.addi %v91, %v24 : index
          %v154 = arith.addi %v92, %v24 : index
          %v155 = memref.load %v0[%v153] : memref<1728xf32>
          %v156 = arith.cmpf ogt, %v9, %v155 : f32
          %v157 = arith.mulf %v155, %v11 : f32
          %v158 = arith.select %v156, %v155, %v157 : f32
          %v159 = math.exp %v158 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v160 = arith.addf %v10, %v159 : f32
          %v161 = arith.select %v156, %v159, %v10 : f32
          %v162 = arith.divf %v161, %v160 : f32
          %v163 = memref.load %v4[%v154] : memref<165888xf32>
          %v164 = math.fma %v162, %v163, %v63 : f32
          %v165 = arith.addi %v91, %v25 : index
          %v166 = arith.addi %v92, %v25 : index
          %v167 = memref.load %v0[%v165] : memref<1728xf32>
          %v168 = arith.cmpf ogt, %v9, %v167 : f32
          %v169 = arith.mulf %v167, %v11 : f32
          %v170 = arith.select %v168, %v167, %v169 : f32
          %v171 = math.exp %v170 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v172 = arith.addf %v10, %v171 : f32
          %v173 = arith.select %v168, %v171, %v10 : f32
          %v174 = arith.divf %v173, %v172 : f32
          %v175 = memref.load %v4[%v166] : memref<165888xf32>
          %v176 = math.fma %v174, %v175, %v64 : f32
          %v177 = arith.addi %v91, %v26 : index
          %v178 = arith.addi %v92, %v26 : index
          %v179 = memref.load %v0[%v177] : memref<1728xf32>
          %v180 = arith.cmpf ogt, %v9, %v179 : f32
          %v181 = arith.mulf %v179, %v11 : f32
          %v182 = arith.select %v180, %v179, %v181 : f32
          %v183 = math.exp %v182 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v184 = arith.addf %v10, %v183 : f32
          %v185 = arith.select %v180, %v183, %v10 : f32
          %v186 = arith.divf %v185, %v184 : f32
          %v187 = memref.load %v4[%v178] : memref<165888xf32>
          %v188 = math.fma %v186, %v187, %v65 : f32
          %v189 = arith.addi %v91, %v27 : index
          %v190 = arith.addi %v92, %v27 : index
          %v191 = memref.load %v0[%v189] : memref<1728xf32>
          %v192 = arith.cmpf ogt, %v9, %v191 : f32
          %v193 = arith.mulf %v191, %v11 : f32
          %v194 = arith.select %v192, %v191, %v193 : f32
          %v195 = math.exp %v194 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v196 = arith.addf %v10, %v195 : f32
          %v197 = arith.select %v192, %v195, %v10 : f32
          %v198 = arith.divf %v197, %v196 : f32
          %v199 = memref.load %v4[%v190] : memref<165888xf32>
          %v200 = math.fma %v198, %v199, %v66 : f32
          %v201 = arith.addi %v91, %v28 : index
          %v202 = arith.addi %v92, %v28 : index
          %v203 = memref.load %v0[%v201] : memref<1728xf32>
          %v204 = arith.cmpf ogt, %v9, %v203 : f32
          %v205 = arith.mulf %v203, %v11 : f32
          %v206 = arith.select %v204, %v203, %v205 : f32
          %v207 = math.exp %v206 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v208 = arith.addf %v10, %v207 : f32
          %v209 = arith.select %v204, %v207, %v10 : f32
          %v210 = arith.divf %v209, %v208 : f32
          %v211 = memref.load %v4[%v202] : memref<165888xf32>
          %v212 = math.fma %v210, %v211, %v67 : f32
          %v213 = arith.addi %v91, %v29 : index
          %v214 = arith.addi %v92, %v29 : index
          %v215 = memref.load %v0[%v213] : memref<1728xf32>
          %v216 = arith.cmpf ogt, %v9, %v215 : f32
          %v217 = arith.mulf %v215, %v11 : f32
          %v218 = arith.select %v216, %v215, %v217 : f32
          %v219 = math.exp %v218 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v220 = arith.addf %v10, %v219 : f32
          %v221 = arith.select %v216, %v219, %v10 : f32
          %v222 = arith.divf %v221, %v220 : f32
          %v223 = memref.load %v4[%v214] : memref<165888xf32>
          %v224 = math.fma %v222, %v223, %v68 : f32
          %v225 = arith.addi %v91, %v30 : index
          %v226 = arith.addi %v92, %v30 : index
          %v227 = memref.load %v0[%v225] : memref<1728xf32>
          %v228 = arith.cmpf ogt, %v9, %v227 : f32
          %v229 = arith.mulf %v227, %v11 : f32
          %v230 = arith.select %v228, %v227, %v229 : f32
          %v231 = math.exp %v230 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v232 = arith.addf %v10, %v231 : f32
          %v233 = arith.select %v228, %v231, %v10 : f32
          %v234 = arith.divf %v233, %v232 : f32
          %v235 = memref.load %v4[%v226] : memref<165888xf32>
          %v236 = math.fma %v234, %v235, %v69 : f32
          %v237 = arith.addi %v91, %v31 : index
          %v238 = arith.addi %v92, %v31 : index
          %v239 = memref.load %v0[%v237] : memref<1728xf32>
          %v240 = arith.cmpf ogt, %v9, %v239 : f32
          %v241 = arith.mulf %v239, %v11 : f32
          %v242 = arith.select %v240, %v239, %v241 : f32
          %v243 = math.exp %v242 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v244 = arith.addf %v10, %v243 : f32
          %v245 = arith.select %v240, %v243, %v10 : f32
          %v246 = arith.divf %v245, %v244 : f32
          %v247 = memref.load %v4[%v238] : memref<165888xf32>
          %v248 = math.fma %v246, %v247, %v70 : f32
          %v249 = arith.addi %v91, %v32 : index
          %v250 = arith.addi %v92, %v32 : index
          %v251 = memref.load %v0[%v249] : memref<1728xf32>
          %v252 = arith.cmpf ogt, %v9, %v251 : f32
          %v253 = arith.mulf %v251, %v11 : f32
          %v254 = arith.select %v252, %v251, %v253 : f32
          %v255 = math.exp %v254 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v256 = arith.addf %v10, %v255 : f32
          %v257 = arith.select %v252, %v255, %v10 : f32
          %v258 = arith.divf %v257, %v256 : f32
          %v259 = memref.load %v4[%v250] : memref<165888xf32>
          %v260 = math.fma %v258, %v259, %v71 : f32
          %v261 = arith.addi %v91, %v33 : index
          %v262 = arith.addi %v92, %v33 : index
          %v263 = memref.load %v0[%v261] : memref<1728xf32>
          %v264 = arith.cmpf ogt, %v9, %v263 : f32
          %v265 = arith.mulf %v263, %v11 : f32
          %v266 = arith.select %v264, %v263, %v265 : f32
          %v267 = math.exp %v266 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v268 = arith.addf %v10, %v267 : f32
          %v269 = arith.select %v264, %v267, %v10 : f32
          %v270 = arith.divf %v269, %v268 : f32
          %v271 = memref.load %v4[%v262] : memref<165888xf32>
          %v272 = math.fma %v270, %v271, %v72 : f32
          %v273 = arith.addi %v91, %v34 : index
          %v274 = arith.addi %v92, %v34 : index
          %v275 = memref.load %v0[%v273] : memref<1728xf32>
          %v276 = arith.cmpf ogt, %v9, %v275 : f32
          %v277 = arith.mulf %v275, %v11 : f32
          %v278 = arith.select %v276, %v275, %v277 : f32
          %v279 = math.exp %v278 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v280 = arith.addf %v10, %v279 : f32
          %v281 = arith.select %v276, %v279, %v10 : f32
          %v282 = arith.divf %v281, %v280 : f32
          %v283 = memref.load %v4[%v274] : memref<165888xf32>
          %v284 = math.fma %v282, %v283, %v73 : f32
          %v285 = arith.addi %v91, %v35 : index
          %v286 = arith.addi %v92, %v35 : index
          %v287 = memref.load %v0[%v285] : memref<1728xf32>
          %v288 = arith.cmpf ogt, %v9, %v287 : f32
          %v289 = arith.mulf %v287, %v11 : f32
          %v290 = arith.select %v288, %v287, %v289 : f32
          %v291 = math.exp %v290 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v292 = arith.addf %v10, %v291 : f32
          %v293 = arith.select %v288, %v291, %v10 : f32
          %v294 = arith.divf %v293, %v292 : f32
          %v295 = memref.load %v4[%v286] : memref<165888xf32>
          %v296 = math.fma %v294, %v295, %v74 : f32
          %v297 = arith.addi %v91, %v36 : index
          %v298 = arith.addi %v92, %v36 : index
          %v299 = memref.load %v0[%v297] : memref<1728xf32>
          %v300 = arith.cmpf ogt, %v9, %v299 : f32
          %v301 = arith.mulf %v299, %v11 : f32
          %v302 = arith.select %v300, %v299, %v301 : f32
          %v303 = math.exp %v302 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v304 = arith.addf %v10, %v303 : f32
          %v305 = arith.select %v300, %v303, %v10 : f32
          %v306 = arith.divf %v305, %v304 : f32
          %v307 = memref.load %v4[%v298] : memref<165888xf32>
          %v308 = math.fma %v306, %v307, %v75 : f32
          %v309 = arith.addi %v91, %v37 : index
          %v310 = arith.addi %v92, %v37 : index
          %v311 = memref.load %v0[%v309] : memref<1728xf32>
          %v312 = arith.cmpf ogt, %v9, %v311 : f32
          %v313 = arith.mulf %v311, %v11 : f32
          %v314 = arith.select %v312, %v311, %v313 : f32
          %v315 = math.exp %v314 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v316 = arith.addf %v10, %v315 : f32
          %v317 = arith.select %v312, %v315, %v10 : f32
          %v318 = arith.divf %v317, %v316 : f32
          %v319 = memref.load %v4[%v310] : memref<165888xf32>
          %v320 = math.fma %v318, %v319, %v76 : f32
          %v321 = arith.addi %v91, %v38 : index
          %v322 = arith.addi %v92, %v38 : index
          %v323 = memref.load %v0[%v321] : memref<1728xf32>
          %v324 = arith.cmpf ogt, %v9, %v323 : f32
          %v325 = arith.mulf %v323, %v11 : f32
          %v326 = arith.select %v324, %v323, %v325 : f32
          %v327 = math.exp %v326 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v328 = arith.addf %v10, %v327 : f32
          %v329 = arith.select %v324, %v327, %v10 : f32
          %v330 = arith.divf %v329, %v328 : f32
          %v331 = memref.load %v4[%v322] : memref<165888xf32>
          %v332 = math.fma %v330, %v331, %v77 : f32
          %v333 = arith.addi %v91, %v39 : index
          %v334 = arith.addi %v92, %v39 : index
          %v335 = memref.load %v0[%v333] : memref<1728xf32>
          %v336 = arith.cmpf ogt, %v9, %v335 : f32
          %v337 = arith.mulf %v335, %v11 : f32
          %v338 = arith.select %v336, %v335, %v337 : f32
          %v339 = math.exp %v338 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v340 = arith.addf %v10, %v339 : f32
          %v341 = arith.select %v336, %v339, %v10 : f32
          %v342 = arith.divf %v341, %v340 : f32
          %v343 = memref.load %v4[%v334] : memref<165888xf32>
          %v344 = math.fma %v342, %v343, %v78 : f32
          %v345 = arith.addi %v91, %v40 : index
          %v346 = arith.addi %v92, %v40 : index
          %v347 = memref.load %v0[%v345] : memref<1728xf32>
          %v348 = arith.cmpf ogt, %v9, %v347 : f32
          %v349 = arith.mulf %v347, %v11 : f32
          %v350 = arith.select %v348, %v347, %v349 : f32
          %v351 = math.exp %v350 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v352 = arith.addf %v10, %v351 : f32
          %v353 = arith.select %v348, %v351, %v10 : f32
          %v354 = arith.divf %v353, %v352 : f32
          %v355 = memref.load %v4[%v346] : memref<165888xf32>
          %v356 = math.fma %v354, %v355, %v79 : f32
          %v357 = arith.addi %v91, %v41 : index
          %v358 = arith.addi %v92, %v41 : index
          %v359 = memref.load %v0[%v357] : memref<1728xf32>
          %v360 = arith.cmpf ogt, %v9, %v359 : f32
          %v361 = arith.mulf %v359, %v11 : f32
          %v362 = arith.select %v360, %v359, %v361 : f32
          %v363 = math.exp %v362 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v364 = arith.addf %v10, %v363 : f32
          %v365 = arith.select %v360, %v363, %v10 : f32
          %v366 = arith.divf %v365, %v364 : f32
          %v367 = memref.load %v4[%v358] : memref<165888xf32>
          %v368 = math.fma %v366, %v367, %v80 : f32
          %v369 = arith.addi %v91, %v42 : index
          %v370 = arith.addi %v92, %v42 : index
          %v371 = memref.load %v0[%v369] : memref<1728xf32>
          %v372 = arith.cmpf ogt, %v9, %v371 : f32
          %v373 = arith.mulf %v371, %v11 : f32
          %v374 = arith.select %v372, %v371, %v373 : f32
          %v375 = math.exp %v374 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v376 = arith.addf %v10, %v375 : f32
          %v377 = arith.select %v372, %v375, %v10 : f32
          %v378 = arith.divf %v377, %v376 : f32
          %v379 = memref.load %v4[%v370] : memref<165888xf32>
          %v380 = math.fma %v378, %v379, %v81 : f32
          %v381 = arith.addi %v91, %v43 : index
          %v382 = arith.addi %v92, %v43 : index
          %v383 = memref.load %v0[%v381] : memref<1728xf32>
          %v384 = arith.cmpf ogt, %v9, %v383 : f32
          %v385 = arith.mulf %v383, %v11 : f32
          %v386 = arith.select %v384, %v383, %v385 : f32
          %v387 = math.exp %v386 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v388 = arith.addf %v10, %v387 : f32
          %v389 = arith.select %v384, %v387, %v10 : f32
          %v390 = arith.divf %v389, %v388 : f32
          %v391 = memref.load %v4[%v382] : memref<165888xf32>
          %v392 = math.fma %v390, %v391, %v82 : f32
          %v393 = arith.addi %v91, %v44 : index
          %v394 = arith.addi %v92, %v44 : index
          %v395 = memref.load %v0[%v393] : memref<1728xf32>
          %v396 = arith.cmpf ogt, %v9, %v395 : f32
          %v397 = arith.mulf %v395, %v11 : f32
          %v398 = arith.select %v396, %v395, %v397 : f32
          %v399 = math.exp %v398 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v400 = arith.addf %v10, %v399 : f32
          %v401 = arith.select %v396, %v399, %v10 : f32
          %v402 = arith.divf %v401, %v400 : f32
          %v403 = memref.load %v4[%v394] : memref<165888xf32>
          %v404 = math.fma %v402, %v403, %v83 : f32
          %v405 = arith.addi %v91, %v45 : index
          %v406 = arith.addi %v92, %v45 : index
          %v407 = memref.load %v0[%v405] : memref<1728xf32>
          %v408 = arith.cmpf ogt, %v9, %v407 : f32
          %v409 = arith.mulf %v407, %v11 : f32
          %v410 = arith.select %v408, %v407, %v409 : f32
          %v411 = math.exp %v410 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v412 = arith.addf %v10, %v411 : f32
          %v413 = arith.select %v408, %v411, %v10 : f32
          %v414 = arith.divf %v413, %v412 : f32
          %v415 = memref.load %v4[%v406] : memref<165888xf32>
          %v416 = math.fma %v414, %v415, %v84 : f32
          %v417 = arith.addi %v91, %v46 : index
          %v418 = arith.addi %v92, %v46 : index
          %v419 = memref.load %v0[%v417] : memref<1728xf32>
          %v420 = arith.cmpf ogt, %v9, %v419 : f32
          %v421 = arith.mulf %v419, %v11 : f32
          %v422 = arith.select %v420, %v419, %v421 : f32
          %v423 = math.exp %v422 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v424 = arith.addf %v10, %v423 : f32
          %v425 = arith.select %v420, %v423, %v10 : f32
          %v426 = arith.divf %v425, %v424 : f32
          %v427 = memref.load %v4[%v418] : memref<165888xf32>
          %v428 = math.fma %v426, %v427, %v85 : f32
          %v429 = arith.addi %v91, %v47 : index
          %v430 = arith.addi %v92, %v47 : index
          %v431 = memref.load %v0[%v429] : memref<1728xf32>
          %v432 = arith.cmpf ogt, %v9, %v431 : f32
          %v433 = arith.mulf %v431, %v11 : f32
          %v434 = arith.select %v432, %v431, %v433 : f32
          %v435 = math.exp %v434 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v436 = arith.addf %v10, %v435 : f32
          %v437 = arith.select %v432, %v435, %v10 : f32
          %v438 = arith.divf %v437, %v436 : f32
          %v439 = memref.load %v4[%v430] : memref<165888xf32>
          %v440 = math.fma %v438, %v439, %v86 : f32
          %v441 = arith.addi %v91, %v48 : index
          %v442 = arith.addi %v92, %v48 : index
          %v443 = memref.load %v0[%v441] : memref<1728xf32>
          %v444 = arith.cmpf ogt, %v9, %v443 : f32
          %v445 = arith.mulf %v443, %v11 : f32
          %v446 = arith.select %v444, %v443, %v445 : f32
          %v447 = math.exp %v446 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v448 = arith.addf %v10, %v447 : f32
          %v449 = arith.select %v444, %v447, %v10 : f32
          %v450 = arith.divf %v449, %v448 : f32
          %v451 = memref.load %v4[%v442] : memref<165888xf32>
          %v452 = math.fma %v450, %v451, %v87 : f32
          %v453 = arith.addi %v91, %v49 : index
          %v454 = arith.addi %v92, %v49 : index
          %v455 = memref.load %v0[%v453] : memref<1728xf32>
          %v456 = arith.cmpf ogt, %v9, %v455 : f32
          %v457 = arith.mulf %v455, %v11 : f32
          %v458 = arith.select %v456, %v455, %v457 : f32
          %v459 = math.exp %v458 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v460 = arith.addf %v10, %v459 : f32
          %v461 = arith.select %v456, %v459, %v10 : f32
          %v462 = arith.divf %v461, %v460 : f32
          %v463 = memref.load %v4[%v454] : memref<165888xf32>
          %v464 = math.fma %v462, %v463, %v88 : f32
          %v465 = arith.addi %v91, %v50 : index
          %v466 = arith.addi %v92, %v50 : index
          %v467 = memref.load %v0[%v465] : memref<1728xf32>
          %v468 = arith.cmpf ogt, %v9, %v467 : f32
          %v469 = arith.mulf %v467, %v11 : f32
          %v470 = arith.select %v468, %v467, %v469 : f32
          %v471 = math.exp %v470 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %v472 = arith.addf %v10, %v471 : f32
          %v473 = arith.select %v468, %v471, %v10 : f32
          %v474 = arith.divf %v473, %v472 : f32
          %v475 = memref.load %v4[%v466] : memref<165888xf32>
          %v476 = math.fma %v474, %v475, %v89 : f32
          scf.yield %v104, %v116, %v128, %v140, %v152, %v164, %v176, %v188, %v200, %v212, %v224, %v236, %v248, %v260, %v272, %v284, %v296, %v308, %v320, %v332, %v344, %v356, %v368, %v380, %v392, %v404, %v416, %v428, %v440, %v452, %v464, %v476 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        }
        %v509 = arith.addf %v477, %v493 : f32
        %v510 = arith.addf %v478, %v494 : f32
        %v511 = arith.addf %v479, %v495 : f32
        %v512 = arith.addf %v480, %v496 : f32
        %v513 = arith.addf %v481, %v497 : f32
        %v514 = arith.addf %v482, %v498 : f32
        %v515 = arith.addf %v483, %v499 : f32
        %v516 = arith.addf %v484, %v500 : f32
        %v517 = arith.addf %v485, %v501 : f32
        %v518 = arith.addf %v486, %v502 : f32
        %v519 = arith.addf %v487, %v503 : f32
        %v520 = arith.addf %v488, %v504 : f32
        %v521 = arith.addf %v489, %v505 : f32
        %v522 = arith.addf %v490, %v506 : f32
        %v523 = arith.addf %v491, %v507 : f32
        %v524 = arith.addf %v492, %v508 : f32
        %v525 = arith.addf %v509, %v517 : f32
        %v526 = arith.addf %v510, %v518 : f32
        %v527 = arith.addf %v511, %v519 : f32
        %v528 = arith.addf %v512, %v520 : f32
        %v529 = arith.addf %v513, %v521 : f32
        %v530 = arith.addf %v514, %v522 : f32
        %v531 = arith.addf %v515, %v523 : f32
        %v532 = arith.addf %v516, %v524 : f32
        %v533 = arith.addf %v525, %v529 : f32
        %v534 = arith.addf %v526, %v530 : f32
        %v535 = arith.addf %v527, %v531 : f32
        %v536 = arith.addf %v528, %v532 : f32
        %v537 = arith.addf %v533, %v535 : f32
        %v538 = arith.addf %v534, %v536 : f32
        %v539 = arith.addf %v537, %v538 : f32
        %v540 = arith.addi %v54, %v55 : index
        memref.store %v539, %v5[%v540] : memref<384xf32>
      }
    }
    return
  }
}
""",
}


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s33_archived_elementwise', 's34_archived_conv_gemv_warp'], via='same_index', name='s34_archived_conv_gemv_warp_in33', mode='drop', candidate=CANDIDATES['77178eecc848953aee698b38ba4d93d8bd508a740cffddff12bd0421f9955111'])
    session = session.lower('s34_archived_conv_gemv_warp_in33', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.fuse(['s49_archived_elementwise', 's50_archived_conv_gemv_warp'], via='same_index', name='s50_archived_conv_gemv_warp_in49', mode='drop', candidate=CANDIDATES['d654344f059afeb71b46757fa9338a19b2b0771b9a2d9b4b0fba61a79c1d56cf'])
    session = session.lower('s50_archived_conv_gemv_warp_in49', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s0_archived_conv_gemm_0', 'loop.parallelize', at=[15], integers=[5292, 128])
    session = session.lower('s0_archived_conv_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_gemm_2', 'loop.parallelize', at=[4], integers=[6272, 128])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[19], integers=[216, 256])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 8], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[32, 32, 8], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[32, 32])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[392, 512])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_tf32', 'contraction.tf32_mma', at=[], integers=[1728], policy='a100-tf32-mma/v1')
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[96, 256, 1], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[96, 32])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[5], integers=[864, 128])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s9_archived_conv_folds', 'index.narrow_readonly', at=[12, 8, 2], integers=[32])
    session = session.lower('s9_archived_conv_folds', 'loop.unroll_hint', at=[12, 8, 2], integers=[9])
    session = session.lower('s9_archived_conv_folds', 'loop.map_output_folds_tiled', at=[12], integers=[192, 256, 49], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[96, 256, 1], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s10_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[96, 32])
    session = session.lower('s11_archived_bn_apply', 'loop.parallelize', at=[5], integers=[864, 128])
    session = session.lower('s11_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s13_archived_pool_0', 'loop.map_output_folds_tiled', at=[8], integers=[192, 256, 1], strings=['static_launch'])
    session = session.lower('s13_archived_pool_1', 'loop.map_output_folds_tiled', at=[9], integers=[1, 256, 1], strings=['static_launch'])
    session = session.lower('s14_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s16_archived_conv_folds', 'loop.map_output_folds', at=[6], integers=[432, 64])
    session = session.lower('s17_archived_elementwise', 'loop.parallelize', at=[5], integers=[432, 512])
    session = session.lower('s18_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s19_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[4])
    session = session.lower('s19_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s19_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[4])
    session = session.lower('s19_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[96, 64])
    session = session.lower('s20_archived_bn_apply', 'loop.parallelize', at=[4], integers=[1, 512])
    session = session.lower('s20_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s21_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s22_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[4])
    session = session.lower('s22_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s22_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[4])
    session = session.lower('s22_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[576, 256])
    session = session.lower('s23_archived_bn_apply', 'loop.parallelize', at=[5], integers=[2, 256])
    session = session.lower('s23_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s25_archived_conv_folds', 'loop.unroll_hint', at=[9, 8, 2], integers=[9])
    session = session.lower('s25_archived_conv_folds', 'loop.map_output_folds_tiled', at=[9], integers=[1152, 256, 1], strings=['static_launch'])
    session = session.lower('s26_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[4])
    session = session.lower('s26_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s26_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[4])
    session = session.lower('s26_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[576, 256])
    session = session.lower('s27_archived_bn_apply', 'loop.parallelize', at=[5], integers=[2, 256])
    session = session.lower('s27_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s29_archived_pool', 'index.narrow_readonly', at=[11, 2, 0], integers=[32])
    session = session.lower('s29_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[1, 768, 1], strings=['static_launch'])
    session = session.lower('s30_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s32_archived_conv_folds', 'loop.map_output_folds', at=[6], integers=[3456, 128])
    session = session.lower('s35_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[16])
    session = session.lower('s35_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s35_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[16])
    session = session.lower('s35_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[144, 128])
    session = session.lower('s36_archived_bn_apply', 'loop.parallelize', at=[4], integers=[1, 1024])
    session = session.lower('s36_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s37_archived_conv_folds', 'loop.map_output_folds', at=[6], integers=[1728, 128])
    session = session.lower('s38_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s38_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[432, 32])
    session = session.lower('s39_archived_bn_apply', 'loop.parallelize', at=[5], integers=[4, 512])
    session = session.lower('s41_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[1728, 128])
    session = session.lower('s42_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s42_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[432, 32])
    session = session.lower('s43_archived_bn_apply', 'loop.parallelize', at=[5], integers=[4, 512])
    session = session.lower('s45_archived_pool', 'index.narrow_readonly', at=[11, 2, 0], integers=[32])
    session = session.lower('s45_archived_pool', 'loop.unroll_hint', at=[11, 2], integers=[2])
    session = session.lower('s45_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[2, 256, 4], strings=['static_launch'])
    session = session.lower('s46_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s48_archived_conv_folds', 'loop.map_output_folds', at=[6], integers=[1728, 64])
    session = session.lower('s51_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s51_archived_bn_stats_0', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s51_archived_bn_stats_0', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s51_archived_bn_stats_0', 'loop.map_output_folds', at=[12], integers=[192, 256])
    session = session.lower('s51_archived_bn_stats_1', 'loop.parallelize', at=[9], integers=[1, 192])
    session = session.lower('s52_archived_bn_apply', 'loop.parallelize', at=[4], integers=[1, 512])
    session = session.lower('s53_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s54_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s54_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s54_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s54_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[1152, 32])
    session = session.lower('s55_archived_bn_apply', 'loop.parallelize', at=[5], integers=[9, 256])
    session = session.lower('s57_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[1728, 256])
    session = session.lower('s58_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s58_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s58_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s58_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[1152, 32])
    session = session.lower('s59_archived_bn_apply', 'loop.parallelize', at=[5], integers=[9, 256])
    session = session.lower('s61_archived_pool', 'index.narrow_readonly', at=[11, 2, 0], integers=[32])
    session = session.lower('s61_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[2, 256, 5], strings=['static_launch'])
    session = session.lower('s62_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s64_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s65_archived_elementwise', 'loop.parallelize', at=[5], integers=[9, 256])
    session = session.lower('s66_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s67_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s67_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[288, 64])
    session = session.lower('s68_archived_bn_apply', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s68_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s69_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s70_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s70_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s70_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s70_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[1728, 32])
    session = session.lower('s71_archived_bn_apply', 'loop.parallelize', at=[5], integers=[4, 1024])
    session = session.lower('s73_archived_conv_folds', 'loop.map_output_folds', at=[9], integers=[864, 64])
    session = session.lower('s74_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s74_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s74_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s74_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[1728, 32])
    session = session.lower('s75_archived_bn_apply', 'loop.parallelize', at=[5], integers=[4, 1024])
    session = session.lower('s77_archived_pool', 'index.narrow_readonly', at=[11, 2, 0], integers=[32])
    session = session.lower('s77_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[2, 256, 2], strings=['static_launch'])
    session = session.lower('s78_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s80_archived_conv_folds', 'loop.map_output_folds', at=[6], integers=[1728, 64])
    session = session.lower('s81_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 512])
    session = session.lower('s82_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s83_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[16])
    session = session.lower('s83_archived_bn_stats', 'index.narrow_readonly', at=[12, 1, 0], integers=[32])
    session = session.lower('s83_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[16])
    session = session.lower('s83_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[384, 256])
    session = session.lower('s84_archived_bn_apply', 'loop.parallelize', at=[4], integers=[2, 512])
    session = session.lower('s85_archived_conv_gemv_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    session = session.lower('s86_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 2], integers=[8])
    session = session.lower('s86_archived_bn_stats', 'loop.unroll_hint', at=[12, 1, 0], integers=[8])
    session = session.lower('s86_archived_bn_stats', 'loop.map_output_folds', at=[12], integers=[1408, 32])
    session = session.lower('s87_archived_bn_apply', 'loop.parallelize', at=[5], integers=[6, 512])
    session = session.lower('s89_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[1, 32, 16], strings=['static_launch'])
    session = session.lower('s90_archived_gemm_warp', 'loop.warp_fold_tree', at=[], integers=[32, 4])
    return session


def run(*, executable: Path | str | None = None, device: str = "kcert-materialize") -> Session:
    """Admit `source.mlir` + `contract.json` and apply the pass schedule."""
    contract = json.loads((HERE / "contract.json").read_text(encoding="utf-8"))
    kwargs = {"target": TARGET, "allowed_policies": ALLOWED_POLICIES, "device": device}
    if executable is not None:
        kwargs["executable"] = executable
    session = Session(HERE / "source.mlir", contract, **kwargs)
    return apply(session)


if __name__ == "__main__":
    print(run().mlir())
