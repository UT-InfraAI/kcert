(** Direct TF32 ring. The RNA path rounds A and B in a checked kernel.
    The RNE maps round the original words on arrival. Both paths hold
    descriptor-ready words in their stages. The producer waits for
    one local and one remote consumer population before reusing a stage.
    The text-to-device boundary is the same as for the other native TMA
    and WGMMA printers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import NormalizedTypes.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaRnaDirect WgmmaRegisterA.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition wd_index tag op x y := ww_idx op (ww_name tag) (ww_name x) (ww_name y).
Definition wd_literal tag n kind := wg_line (ww_name tag++" = arith.constant "++wg_n n++" : "++kind).
Definition wd_arith tag op x y ty := ww_op op (ww_name tag) (ww_name x) (ww_name y) ty.
Definition wd_compare tag predicate x y := ww_cmp predicate (ww_name tag) (ww_name x) (ww_name y) "index".
Definition wd_if tag := wg_line ("scf.if "++ww_name tag++" {").
Definition wd_last := wg_line "}".

Definition wd_width plan := if ww_n64 plan then 64 else ww_bn false (wwp_narrow plan).
Definition wd_shared_type plan store :=
  "memref<"++wg_n ((wgrn_dynamic_bytes (wwp_narrow plan) store-1024)/4)++"xi32, 3>".
Definition wd_shared_type_for plan := wd_shared_type plan (wwp_narrow plan).
Definition wd_cluster_columns plan := negb (Nat.eqb (gt_rows_cap (wwp_shape plan) mod 256) 0).
Definition wd_half_rows plan :=
  (negb (wwp_narrow plan) && Nat.eqb (gt_rows_cap (wwp_shape plan)) 128 &&
   (wg_kact_limit <? gt_pitch (wwp_shape plan))%nat) ||
  Z.eqb (wwp_mode plan) 1 || Z.eqb (wwp_mode plan) 10.
Definition wd_rne_threads plan := if wd_half_rows plan then 256 else 384.
(** Small direct TN tiles use register publication and eight operand
    stages. Mode 7 retains the measured 64x128 ring from #1540. Modes 8
    and 9 select 64x64 and 128x64. Each row of either input contributes
    32 FP32 words to one stage. *)
Definition wd_ring64 plan := Z.eqb (wwp_mode plan) 7 || Z.eqb (wwp_mode plan) 8.
Definition wd_small_tile plan := wd_ring64 plan || ww_n64 plan.
Definition wd_tile_rows plan := if wd_ring64 plan then 64 else 128.
Definition wd_tile_stage_bytes plan := (wd_tile_rows plan+wd_width plan)*32*4.
Definition wd_small_column_cluster plan :=
  Nat.eqb (gt_columns (wwp_shape plan) mod (2*wd_width plan)) 0.
Definition wd_ring64_stages := 8.
Definition wd_ring64_b_offset := 8192.
Definition wd_ring64_threads plan := if wd_ring64 plan then 256 else wd_rne_threads plan.
(** The opt-in six-stage register ring: the measured narrow M128 shapes N=K=32768 (#55, #56, #59) and
    N=K=16384 (#66). *)
Definition wd_rne_six_stageb plan :=
  let shape:=wwp_shape plan in
  wwp_narrow plan && (gt_rows_cap shape =? 128) &&
  ((gt_pitch shape =? 32768) && (gt_columns shape =? 32768) ||
   (gt_pitch shape =? 16384) && (gt_columns shape =? 16384)).
Definition wd_low_m_unclusteredb plan :=
  let shape:=wwp_shape plan in
  wwp_narrow plan && Nat.eqb (gt_rows_cap shape) 128 && (gt_pitch shape<=?wg_kact_limit)%nat.
Definition wd_midshape_unclusteredb plan :=
  let shape:=wwp_shape plan in
  wd_low_m_unclusteredb plan && Nat.eqb (gt_columns shape) 16384 && Nat.eqb (gt_pitch shape) 16384.
Definition wd_rne_unrollb plan store :=
  let pitch:=gt_pitch (wwp_shape plan) in
  (128 <=? pitch) && (pitch mod 128 =? 0) &&
  (wgrn_operand_stages (wwp_narrow plan) store =? 4).

Lemma wd_midshape_local_k4_schedule : forall plan,
  wd_midshape_unclusteredb plan=true ->
  wd_rne_unrollb plan (wwp_narrow plan)=true /\
  gt_pitch (wwp_shape plan)/32=4*128 /\
  forall tile,(tile*(gt_pitch (wwp_shape plan)/32)) mod 4=0.
Proof.
  intros plan Shape. unfold wd_midshape_unclusteredb,wd_low_m_unclusteredb in Shape.
  repeat rewrite andb_true_iff in Shape.
  destruct Shape as [[[[Narrow _] _] _] Pitch].
  apply Nat.eqb_eq in Pitch. unfold wd_rne_unrollb.
  rewrite Narrow,Pitch. split;[reflexivity|]. split;[reflexivity|].
  intros tile.
  replace (16384/32) with (128*4) by reflexivity.
  rewrite Nat.mul_assoc. apply Nat.mod_mul;lia.
Qed.


Definition wd_rne_stores plan wide_store :=
  negb (wd_half_rows plan) && (wwp_narrow plan || wide_store).

(** #1427: the 64-row ring tile body (mode 7 plans), register publication. *)

(** The C map is clipped to the checked active-row argument. Its third coordinate
    is always zero, so its stride may use the full allocation span. *)
Definition wd_tma_maps_with (plan:ww_print_plan) (full_b store tfloat32:bool) : list wg_tma_map :=
  let shape:=wwp_shape plan in
  let rows:=gt_rows_cap shape in
  let columns:=gt_columns shape in
  let pitch:=gt_pitch shape in
  let ring64:=tfloat32 && wd_ring64 plan in
  ([{|wgm_operand:="A";wgm_view:=wwp_a_position plan;wgm_inner:=WgTmaConstant 32;
     wgm_outer:=WgTmaConstant (pitch/32);wgm_stride:=32;wgm_box_inner:=32;wgm_box_outer:=1;
     wgm_stage_word:=0;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;
     wgm_batches:=rows;wgm_batch_stride:=pitch;wgm_box_depth:=if ring64 then 64 else 128|};
   {|wgm_operand:="B";wgm_view:=wwp_b_position plan;wgm_inner:=WgTmaConstant 32;
     wgm_outer:=WgTmaConstant (pitch/32);wgm_stride:=32;wgm_box_inner:=32;wgm_box_outer:=1;
     wgm_stage_word:=(if ring64 then wd_ring64_b_offset else 16384)/4;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;
     wgm_batches:=if tfloat32 && wd_small_tile plan then
       match gt_batch_rows (gt_operands shape) with 0=>columns | rb=>rows/rb*columns end else columns;
     wgm_batch_stride:=pitch;
     wgm_box_depth:=if full_b || (tfloat32 && wwp_narrow plan) then wd_width plan else wd_width plan/2|}] ++
  if store then
   [{|wgm_operand:="O";wgm_view:=wwp_c_position plan;wgm_inner:=WgTmaConstant columns;
     wgm_outer:=WgTmaArgument (wwp_rows_position plan);wgm_stride:=columns;
     wgm_box_inner:=wgrn_store_width;wgm_box_outer:=wgrn_store_rows;
     wgm_stage_word:=wgrn_store_start (wwp_narrow plan) store/4;wgm_swizzle:=WgSwizzleNone;wgm_plane_stride:=0;
     wgm_batches:=1;wgm_batch_stride:=columns*rows;wgm_box_depth:=1|}] else [])%list.

Definition wd_rne_maps plan wide_store :=
  wd_tma_maps_with plan false (wd_rne_stores plan wide_store) true.

(** The register-A body ([swap] for NN) and its two maps: the FP32 X map
    [32, P/32, K] with 32 x 32 boxes, then the existing packed RNE B map. *)
Definition wd_rs_x_map (plan:ww_print_plan) : wg_tma_map :=
  let shape:=wwp_shape plan in
  {|wgm_operand:="X";wgm_view:=wwp_a_position plan;wgm_inner:=WgTmaConstant 32;
    wgm_outer:=WgTmaConstant (gt_rows_cap shape/32);wgm_stride:=32;wgm_box_inner:=32;wgm_box_outer:=1;
    wgm_stage_word:=0;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;
    wgm_batches:=(match gt_batch_rows (gt_operands shape) with
      | 0=>gt_pitch shape | RB=>(gt_columns shape/RB)*gt_pitch shape end);
    wgm_batch_stride:=gt_rows_cap shape;wgm_box_depth:=32|}.
Definition wd_rs_maps (plan:ww_print_plan) : list wg_tma_map :=
  match wd_rne_maps plan false with
  | [_;b]=>[wd_rs_x_map plan;b]
  | _=>[] end.

(** ** NT (#16): the exact tiled transpose of A [K, M] into the workspace
    W [M, K] before the register-A NN GEMM reads W. One block per 64 x 64
    tile ([wra_tr_phases_cover], [wra_tr_transposed]); 256 threads; a
    64 x 65-word shared tile. *)
Definition wd_tr_grid (M K:nat) := (K/64)*(M/64).

(** ** Irregular NN (#1384, L1 #8): the padded register-A GEMM.
    One workspace holds B' [K', P'] (the X words, from word 0) and then A'
    [Q', K'] (the Y words, P' rows of K' words further in the Y view). The
    zero padding puts [z = K' - K] zero words first in K (the residue-first
    k order of TF32 eager's kernel) and zero rows and columns past M and N.
    [wd_rs_pad_maps] widens the Y map to the P' + Q' rows of that view. *)
Definition wd_rs_pad_maps (plan:ww_print_plan) (yrows:nat) : list wg_tma_map :=
  match wd_rs_maps plan with
  | [x;b]=>[x;{|wgm_operand:=wgm_operand b;wgm_view:=wgm_view b;wgm_inner:=wgm_inner b;wgm_outer:=wgm_outer b;
      wgm_stride:=wgm_stride b;wgm_box_inner:=wgm_box_inner b;wgm_box_outer:=wgm_box_outer b;
      wgm_stage_word:=wgm_stage_word b;wgm_swizzle:=wgm_swizzle b;wgm_plane_stride:=wgm_plane_stride b;
      wgm_batches:=yrows;wgm_batch_stride:=wgm_batch_stride b;wgm_box_depth:=wgm_box_depth b|}]
  | l=>l end.

(** The pad launch: block [b < Q'] writes row [b] of A' and block [Q' + r]
    row [r] of B'; thread [t] writes columns [c = t + 256 u + 1024 s]
    ([wra_pad_column_cover]), loading its four words before storing them.
    A'[q][c] = A[q][c - z] for [q < M], [z <= c], else +0;
    B'[r][c] = B[r - z][c] for [z <= r], [c < N], else +0
    ([wra_pad_a_source], [wra_pad_x_source]). Words move exactly. *)
Definition wd_pad_grid (Qp Kp:nat) := Qp+Kp.
Definition wd_pad_body (M N K Pp Qp Kp:nat) :=
  let z:=Kp-K in
  let n tag:=ww_name ("pd_"++tag) in
  let lit tag v:=wg_line (n tag++" = arith.constant "++wg_n v++" : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let cmp pred r a b:=ww_cmp pred (n r) (n a) (n b) "index" in
  let both r a b:=wg_line (n r++" = arith.andi "++n a++", "++n b++" : i1") in
  let a_ty:="memref<"++wg_n (M*K)++"xf32>" in let b_ty:="memref<"++wg_n (K*N)++"xf32>" in
  let w_ty:="memref<"++wg_n (Kp*Pp+Qp*Kp)++"xf32>" in
  (* one padded row: [width] words at [dst], live words read from [src] at [base + c - shift] *)
  let row tag (live:string->string) src src_ty (base:string) (shift:string) (dst:string) width :=
    wg_line ("scf.for "++n (tag++"c0")++" = "++n "tid"++" to "++n width++" step "++n "c1024"++" {") ++
    ww_each (fun u=>let p:=tag++"u"++wg_n u++"_" in
      idx "addi" (p++"c") (tag++"c0") ("c"++wg_n (256*u)) ++
      cmp "ult" (p++"in") (p++"c") width ++
      live p ++ both (p++"go") (p++"in") (p++"live") ++
      wg_line (n (p++"v")++" = scf.if "++n (p++"go")++" -> (f32) {") ++
      idx "addi" (p++"s0") base (p++"c") ++ idx "subi" (p++"s") (p++"s0") shift ++
      wg_line (n (p++"x")++" = memref.load "++src++"["++n (p++"s")++"] : "++src_ty) ++
      wg_line ("scf.yield "++n (p++"x")++" : f32") ++ wg_line "} else {" ++
      wg_line ("scf.yield "++n "f0"++" : f32") ++ wd_last) 4 ++
    ww_each (fun u=>let p:=tag++"u"++wg_n u++"_" in
      wg_line ("scf.if "++n (p++"in")++" {") ++
      idx "addi" (p++"d") dst (p++"c") ++
      wg_line ("memref.store "++n (p++"v")++", "++normalized_ssa 2++"["++n (p++"d")++"] : "++w_ty) ++ wd_last) 4 ++
    wd_last in
  tc_join (map (fun pair=>lit (fst pair) (snd pair))
    [("c0",0);("c1",1);("c256",256);("c512",512);("c768",768);("c1024",1024);
     ("cM",M);("cN",N);("cK",K);("cP",Pp);("cQ",Qp);("cKp",Kp);("cz",z);("cxw",Kp*Pp)]) ++
  wg_line (n "f0"++" = arith.constant 0.0 : f32") ++
  wg_line (n "tid"++" = gpu.thread_id x") ++ wg_line (n "bid"++" = gpu.block_id x") ++
  cmp "ult" "isa" "bid" "cQ" ++
  wg_line ("scf.if "++n "isa"++" {") ++
    cmp "ult" "arow_live" "bid" "cM" ++
    idx "muli" "abase" "bid" "cK" ++ idx "muli" "awrow" "bid" "cKp" ++ idx "addi" "adst" "awrow" "cxw" ++
    row "a" (fun p=>cmp "uge" (p++"kz") (p++"c") "cz" ++ both (p++"live") (p++"kz") "arow_live")
      (normalized_ssa 0) a_ty "abase" "cz" "adst" "cKp" ++
  wg_line "} else {" ++
    idx "subi" "r" "bid" "cQ" ++
    cmp "uge" "xrow_live" "r" "cz" ++
    idx "subi" "rz" "r" "cz" ++ idx "muli" "xbase" "rz" "cN" ++ idx "muli" "xdst" "r" "cP" ++
    row "x" (fun p=>cmp "ult" (p++"cn") (p++"c") "cN" ++ both (p++"live") (p++"cn") "xrow_live")
      (normalized_ssa 1) b_ty "xbase" "c0" "xdst" "cP" ++
  wd_last ++
  wg_line "gpu.return".

(** ** Streaming 1x1 (#1517, KernelBench L3 #21): the W' pad and the rank-4 X map.
    The only copy of the stage: W [OC, K] into the declared workspace W'
    [Q'b, K'] (Q'b = up OC 256, K' = up K 128). Thread [t] of block [g] writes
    word [i = 256 g + t] ([wra_stream_pad_cover]): row [q = i / K'], column
    [k = i mod K'], W[q K + k] for [q < OC], [k < K], else +0
    ([wra_stream_w_source]; residue-last, as the X map's out-of-bounds rows).
    Words move exactly. *)
Definition wd_stream_pad_grid (Qb Kp:nat) := Qb*Kp/256.
Definition wd_stream_pad_body (OC K Qb Kp:nat) :=
  let n tag:=ww_name ("sp_"++tag) in
  let lit tag v:=wg_line (n tag++" = arith.constant "++wg_n v++" : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let cmp pred r a b:=ww_cmp pred (n r) (n a) (n b) "index" in
  let w_ty:="memref<"++wg_n (OC*K)++"xf32>" in let p_ty:="memref<"++wg_n (Qb*Kp)++"xf32>" in
  tc_join (map (fun pair=>lit (fst pair) (snd pair)) [("c256",256);("cOC",OC);("cK",K);("cKp",Kp)]) ++
  wg_line (n "f0"++" = arith.constant 0.0 : f32") ++
  wg_line (n "tid"++" = gpu.thread_id x") ++ wg_line (n "bid"++" = gpu.block_id x") ++
  idx "muli" "b256" "bid" "c256" ++ idx "addi" "i" "b256" "tid" ++
  idx "divui" "q" "i" "cKp" ++ idx "remui" "k" "i" "cKp" ++
  cmp "ult" "qok" "q" "cOC" ++ cmp "ult" "kok" "k" "cK" ++
  wg_line (n "live"++" = arith.andi "++n "qok"++", "++n "kok"++" : i1") ++
  wg_line (n "v"++" = scf.if "++n "live"++" -> (f32) {") ++
  idx "muli" "row" "q" "cK" ++ idx "addi" "s" "row" "k" ++
  wg_line (n "x"++" = memref.load "++normalized_ssa 0++"["++n "s"++"] : "++w_ty) ++
  wg_line ("scf.yield "++n "x"++" : f32") ++ wg_line "} else {" ++
  wg_line ("scf.yield "++n "f0"++" : f32") ++ wd_last ++
  wg_line ("memref.store "++n "v"++", "++normalized_ssa 1++"["++n "i"++"] : "++p_ty) ++
  wg_line "gpu.return".

(** The X map of the stream: the caller's X [B, K, N] as a rank-4 FP32 map
    [32, N / 32, K, B] (strides 32, N and K N words) with the register-A X
    map's 32 x 32 SW128 boxes at the A slot (box [32, 1, 32, 1]). Its K extent
    is the caller's K: the kernel's K' - K residue rows are out of bounds and
    read +0 (the TMA out-of-bounds fill every register-A map relies on). The
    record [wd_rs_x_map] carries the first three dimensions; the image count
    and stride complete it. *)
Definition wd_rs_stream_x_map (plan:ww_print_plan) (K:nat) : wg_tma_map :=
  let x:=wd_rs_x_map plan in
  {|wgm_operand:=wgm_operand x;wgm_view:=wgm_view x;wgm_inner:=wgm_inner x;wgm_outer:=wgm_outer x;
    wgm_stride:=wgm_stride x;wgm_box_inner:=wgm_box_inner x;wgm_box_outer:=wgm_box_outer x;
    wgm_stage_word:=wgm_stage_word x;wgm_swizzle:=wgm_swizzle x;wgm_plane_stride:=wgm_plane_stride x;
    wgm_batches:=K;wgm_batch_stride:=wgm_batch_stride x;wgm_box_depth:=wgm_box_depth x|}.
(** The stream's maps: that X map and the packed RNE map over the Q'b rows of W'. *)
Definition wd_rs_stream_maps (plan:ww_print_plan) (K Qb:nat) : list wg_tma_map :=
  match wd_rs_pad_maps plan Qb with
  | [_;y]=>[wd_rs_stream_x_map plan K;y]
  | l=>l end.

(** ** Split K (#1384, L1 #6): the fixed-order reduce.
    The GEMM launch leaves split [s]'s partial D_s in workspace slab [s]
    (words [s MN + i], C's layout). Thread [t] of the reduce owns words
    [4 t, 4 t + 4) ([wra_split_reduce_cover]) and computes, in FP32 round to
    nearest, C[i] = (((D_0[i] + D_1[i]) + D_2[i]) + ... ) + D_{S-1}[i]: one
    left fold over s = 0 .. S - 1, the same order for every word and every
    call ([wra_split_order]). No atomics: the result is deterministic.
    The reduce runs only for an active caller (rows argument [%2] <> 0): an
    empty caller's GEMM launch runs no work item and leaves the workspace
    unwritten, so the reduce then stores nothing and C stays untouched. *)
Definition wd_split_reduce_grid (MN:nat) := MN/1024.
Definition wd_split_reduce_with_store (MN S:nat) (publish:string->string->string->string) :=
  let n tag:=ww_name ("sr_"++tag) in
  let lit tag v:=wg_line (n tag++" = arith.constant "++wg_n v++" : index") in
  let idx op r a b:=ww_idx op (n r) (n a) (n b) in
  let w_ty:="memref<"++wg_n (S*MN)++"xf32>" in let c_ty:="memref<"++wg_n MN++"xf32>" in
  tc_join (map (fun pair=>lit (fst pair) (snd pair)) [("c1",1);("c4",4);("c256",256);("cMN",MN);("cS",S)]) ++
  lit "c0" 0 ++
  wg_line (n "active"++" = arith.cmpi ne, "++normalized_ssa 2++", "++n "c0"++" : index") ++
  wg_line ("scf.if "++n "active"++" {") ++
  wg_line (n "tid"++" = gpu.thread_id x") ++ wg_line (n "bid"++" = gpu.block_id x") ++
  idx "muli" "b256" "bid" "c256" ++ idx "addi" "t" "b256" "tid" ++ idx "muli" "i" "t" "c4" ++
  wg_line (n "v0"++" = vector.load "++normalized_ssa 0++"["++n "i"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "sum"++" = scf.for "++n "s"++" = "++n "c1"++" to "++n "cS"++" step "++n "c1"++" iter_args("++n "acc"++" = "++
    n "v0"++") -> (vector<4xf32>) {") ++
  idx "muli" "o" "s" "cMN" ++ idx "addi" "j" "o" "i" ++
  wg_line (n "w"++" = vector.load "++normalized_ssa 0++"["++n "j"++"] {alignment = 16} : "++w_ty++", vector<4xf32>") ++
  wg_line (n "next"++" = arith.addf "++n "acc"++", "++n "w"++" : vector<4xf32>") ++
  wg_line ("scf.yield "++n "next"++" : vector<4xf32>") ++ wd_last ++
  publish (n "sum") (n "i") c_ty ++
  wd_last ++ wg_line "gpu.return".

Definition wd_split_reduce_body (MN S:nat) :=
  wd_split_reduce_with_store MN S (fun sum index ty=>
    wg_line ("vector.store "++sum++", "++normalized_ssa 1++"["++index++"] {alignment = 16} : "++ty++", vector<4xf32>")).
