(** Compact NDHWC stores for a cropped, volumetric WGMMA phase.
    The unedited phase shape describes the exact reference and the tap
    order. Only the producer origin and the accumulator publication
    address change. This printer does not select a source session. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
From Kcert.Analyses.tf32conv Require Export CompactVolumeSource.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter
  WgmmaPresplitGemmPrinter WgmmaConvPrinter.
Import ListNotations.
Local Open Scope string_scope.

Definition wcvc_origin_plane := 16384%nat.

Definition wcvc_maps (plan:wc_print_plan) : list wc_tma_map :=
  map (fun descriptor =>
    if wcm_im2col descriptor then
      {|wcm_operand:=wcm_operand descriptor;wcm_view:=wcm_view descriptor;
        wcm_dims:=wcm_dims descriptor;wcm_strides:=wcm_strides descriptor;
        wcm_box:=wcm_box descriptor;wcm_stage_word:=wcm_stage_word descriptor;
        wcm_swizzle:=wcm_swizzle descriptor;wcm_im2col:=true;
        wcm_lower:=[0%Z;0%Z;0%Z];wcm_upper:=[0%Z;0%Z;0%Z]|}
    else descriptor) (wc_tma_maps plan).

Definition wcvc_index key value :=
  wp_line (wp_name key ++ " = arith.constant " ++ wg_n value ++ " : index").

Definition wcvc_cast key operand ty :=
  wp_line (wp_name key ++ " = arith.index_cast " ++ wp_name operand ++ " : index to " ++ ty).

Definition wcvc_coordinates (plan:wc_print_plan) :=
  let s:=wcp_shape plan in let n:=wp_name in
  wp_idx "divui" (n "vh0") (n "pq") (wp_c 32) ++
  wp_idx "remui" (n "vh") (n "vh0") (wp_c 32) ++
  wp_idx "divui" (n "vd") (n "pq") (wp_c 1024) ++
  wp_idx "divui" (n "vhk") (n "pc") (wp_c (wc_kw s)) ++
  wp_idx "remui" (n "vwk") (n "pc") (wp_c (wc_kw s)) ++
  wp_idx "remui" (n "vhkt") (n "vhk") (wp_c (wc_kh s)) ++
  wp_idx "divui" (n "vdkt") (n "vhk") (wp_c (wc_kh s)) ++
  wp_line (n "pchi" ++ " = arith.constant 0 : i32") ++
  wp_line (n "pcw" ++ " = arith.constant 0 : i32") ++
  wcvc_cast "ptapi" "pc" "i32" ++ wcvc_cast "pbi" "pb" "i32" ++
  wcvc_cast "pcy" "vh" "i32" ++ wcvc_cast "pcz" "vd" "i32" ++
  wcvc_cast "pkw16" "vwk" "i16" ++ wcvc_cast "pkh16" "vhkt" "i16" ++
  wcvc_cast "pkd16" "vdkt" "i16".

Definition wcvc_pair (plan:wc_print_plan) (half pair:nat) (whole:bool) :=
  let tag:=(if whole then "vv" else "vs") ++ wg_n half ++ "_" ++ wg_n pair in
  let n:=fun key=>wp_name (tag++key) in
  let register0:=(2*pair)%nat in
  let position_offset:=(64*half+8*(pair mod 2))%nat in
  let channel_offset:=(8*(pair/2))%nat in
  let word:=fun i=>wp_line (n ("word"++wg_n i) ++ " = llvm.extractvalue " ++
    wp_name ("i2res#"++wg_n half) ++ "[" ++ wg_n (register0+i) ++ "] : " ++ wc_struct 64) in
  wcvc_index (tag++"po") position_offset ++ wcvc_index (tag++"co") channel_offset ++
  wp_idx "addi" (n "pos") (wp_name "vstart") (n "po") ++
  wp_idx "muli" (n "base") (n "pos") (wp_c 64) ++
  wp_idx "addi" (n "col") (wp_name "vcol") (n "co") ++
  wp_idx "addi" (n "dst") (n "base") (n "col") ++
  (if whole then
    word 0 ++ word 1 ++
    wp_line (n "pair" ++ " = vector.from_elements " ++ n "word0" ++ ", " ++ n "word1" ++ " : vector<2xf32>") ++
    wp_line ("vector.store " ++ n "pair" ++ ", " ++ wc_O plan ++ "[" ++ n "dst" ++
      "] {alignment = 8} : " ++ wc_o_type plan ++ ", vector<2xf32>")
   else
    wp_idx "addi" (n "row0") (wp_name "vrow") (n "col") ++
    wp_idx "addi" (n "row1") (n "row0") (wp_c 1) ++
    wp_idx "addi" (n "dst1") (n "dst") (wp_c 1) ++
    wp_each (fun i=>
      let suffix:=wg_n i in
      wp_cmp "ult" (n ("active"++suffix)) (n ("row"++suffix)) (wc_rows plan) "index" ++
      wp_line ("scf.if " ++ n ("active"++suffix) ++ " {") ++
      word i ++ wp_line ("memref.store " ++ n ("word"++suffix) ++ ", " ++ wc_O plan ++
        "[" ++ n (if Nat.eqb i 0 then "dst" else "dst1") ++ "] : " ++ wc_o_type plan) ++ wp_line "}") 2).

Definition wcvc_stores (plan:wc_print_plan) :=
  let n:=wp_name in
  (* i2pb0 is the first position of this consumer's 128-position group. *)
  wp_idx "addi" (n "vstart") (n "i2pb0") (n "wr16g") ++
  wp_idx "muli" (n "vcol") (n "q") (wp_c 2) ++
  wp_idx "divui" (n "vbatch") (n "i2pb0") (wp_c wcvc_origin_plane) ++
  wp_idx "muli" (n "vrow") (n "vbatch") (wp_c 64) ++
  wp_idx "addi" (n "vend") (n "vrow") (wp_c 64) ++
  wp_cmp "ule" (n "vwhole") (n "vend") (wc_rows plan) "index" ++
  wp_line ("scf.if " ++ n "vwhole" ++ " {") ++
  wp_each (fun h=>wp_each (fun p=>wcvc_pair plan h p true) 16) 2 ++
  wp_line "} else {" ++
  wp_each (fun h=>wp_each (fun p=>wcvc_pair plan h p false) 16) 2 ++ wp_line "}".
