(** Match the serial convolution template with a crop into a compact
    NDHWC phase slice. The dense projection is used only to validate the
    contraction. The reconstructed source keeps the guarded compact store. *)
From Stdlib Require Import Bool.Bool Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StaticTypes ScalarOps StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvInterleaveTemplate
  Tf32ConvEpilogueTemplate Tf32ConvInterleaveCrop WgmmaPhaseStoreRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan.
Import ListNotations.
Local Open Scope nat_scope.

Definition wcvc_axisb tap pad :=
  Nat.leb 1 tap && Nat.leb tap 2 && Nat.eqb pad (tap-1).

Definition wcvc_layoutb (s:tg_shape) :=
  Nat.eqb (tg_depth s) 16 && Nat.eqb (tg_height s) 32 && Nat.eqb (tg_width s) 1024 &&
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_out_channels s) 64 &&
  Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_stride_w s) 32 &&
  Nat.eqb (tg_dilation_d s) 1 && Nat.eqb (tg_dilation_h s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  wcvc_axisb (tg_kernel_d s) (tg_pad_d s) && wcvc_axisb (tg_kernel_h s) (tg_pad_h s) &&
  (Nat.eqb (tg_kernel_w s) 32 && Nat.eqb (tg_pad_w s) 0 ||
   Nat.eqb (tg_kernel_w s) 64 && Nat.eqb (tg_pad_w s) 32) &&
  Nat.eqb (wc_cpt s) 1 && negb (tg_bias s) && negb (tg_weight_flipped s).

Definition wcv_source_capacity := 16777216%Z.

Definition wcv_parse_tail region :=
  let '(operations,rest):=wf_take_straight region in
  match operations,rest with
  | dense::crop, RegionDo (IfInstruction _ [] []
      (RegionDo (StoreInstruction view value [_]) (RegionEnd YieldExit []))
      (RegionEnd YieldExit [])) (RegionEnd YieldExit []) =>
    Some ([dense],view,value,tc_result dense,crop)
  | _,_=>None end.

Definition wcv_guard result left right :=
  ScalarInstruction result (tc_op (Binary And) [Integer W1;Integer W1] (Integer W1)) [left;right].

Local Open Scope Z_scope.

Definition wcvs_plane s := Z.of_nat (tg_out_plane s).
Definition wcvs_center q pitch live := PgRem (PgAdd q (PgConst live)) pitch.

Definition wcvs_row s := PgDiv PgIndex (wcvs_plane s).
Definition wcvs_position s := PgRem PgIndex (wcvs_plane s).
Definition wcvs_depth s :=
  wcvs_center (PgDiv (PgDiv (wcvs_position s) (Z.of_nat (tg_out_w s))) (Z.of_nat (tg_out_h s)))
    (Z.of_nat (tg_out_d s)) 16.
Definition wcvs_height s :=
  wcvs_center (PgRem (PgDiv (wcvs_position s) (Z.of_nat (tg_out_w s))) (Z.of_nat (tg_out_h s)))
    (Z.of_nat (tg_out_h s)) 32.
Definition wcvs_width s :=
  wcvs_center (PgRem (wcvs_position s) (Z.of_nat (tg_out_w s))) (Z.of_nat (tg_out_w s)) 32.
Definition wcvs_word s :=
  let coord base extent digit := PgAdd (PgMul base (PgConst extent)) digit in
  let d:=coord (PgDiv (wcvs_row s) 64) 16 (wcvs_depth s) in
  let h:=coord d 32 (wcvs_height s) in
  let w:=coord h 32 (wcvs_width s) in
  PgRem (coord w 64 (PgRem (wcvs_row s) 64)) wcv_source_capacity.

Definition wcvs_ready s index :=
  (pg_eval index (wcvs_depth s) <? 16) &&
  (pg_eval index (wcvs_height s) <? 32) &&
  (pg_eval index (wcvs_width s) <? 32).

Definition wcvs_limit s := 1024*wcvs_plane s-1.
Record wcvs_sink := {
  wcvs_indices : list structured_instruction;
  wcvs_guards : list structured_instruction;
  wcvs_destination : nat
}.

Definition wcvs_finish syntax sink :=
  let stop:=RegionEnd YieldExit [] in
  let yes:=RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wcvs_destination sink]) stop in
  let guard:=RegionDo (IfInstruction (crop_id (wcvs_guards sink) 4) [] [] yes stop) stop in
  fold_right RegionDo (fold_right RegionDo guard (wcvs_guards sink)) (wcvs_indices sink).

Definition wcvs_guard_pattern guard :=
  let v:=crop_id guard in let a:=crop_arg guard in
  [crop_cmp (v 0) (a 0 0) (a 0 1); crop_cmp (v 1) (a 1 0) (a 1 1);
   crop_cmp (v 2) (a 2 0) (a 2 1); wcv_guard (v 3) (v 0) (v 1);
   wcv_guard (v 4) (v 3) (v 2)]%nat.

Definition wcvs_check syntax shape sink :=
  let g:=wcvs_guards sink in
  match pg_indices (wcvs_limit shape) (pg_initial (wf_root syntax) (wf_index syntax)) (wcvs_indices sink) with
  | Some table=>
    wci_exprb table (crop_arg g 0 0) (wcvs_depth shape) && wci_exprb table (crop_arg g 0 1) (PgConst 16) &&
    wci_exprb table (crop_arg g 1 0) (wcvs_height shape) && wci_exprb table (crop_arg g 1 1) (PgConst 32) &&
    wci_exprb table (crop_arg g 2 0) (wcvs_width shape) && wci_exprb table (crop_arg g 2 1) (PgConst 32) &&
    wci_exprb table (wcvs_destination sink) (wcvs_word shape) &&
    tc_instructions_equalb (map tc_erase g) (wcvs_guard_pattern g)
  | None=>false end.

Definition wcv_sink_of ops :=
  let count:=(List.length ops-5)%nat in
  let indices:=firstn count ops in
  {|wcvs_indices:=indices;wcvs_guards:=skipn count ops;
    wcvs_destination:=tc_result (last indices (UnsupportedInstruction EmptyString))|}.

Definition wcv_column syntax sink :=
  wf_column_with syntax (wf_after_fold_with syntax (wcvs_finish syntax sink)).

Record wcv_source_recipe := { wcv_dense : tg_recipe; wcv_crop : wcvs_sink }.

Definition wcv_check_recipe (function:normalized_function) : option wcv_source_recipe :=
  match decode_normalized_function Index64 function with
  | Some decoded=>
    let body:=decoded_body (decoded_function_region decoded) in
    let params:=decoded_function_parameters decoded in
    match wf_parse_with wcv_parse_tail body with
    | Some (syntax,ops)=>
      let sink:=wcv_sink_of ops in
      let ids:=tg_propose syntax in let base:=tgi_base ids in
      match tg_source_shape syntax ids, wf_parameter_position params (tid_input base),
          wf_parameter_position params (tid_weight base), wf_parameter_position params (wf_view syntax),
          wf_parameter_position params (wf_rows syntax) with
      | Some shape,Some input,Some weight,Some output,Some rows=>
        if wcvc_layoutb shape && tg_source_checkb syntax ids shape &&
          tg_source_checkb (tge_projection syntax ids) ids shape && tg_views_checkb params syntax ids output &&
          wcvs_check syntax shape sink && structured_region_equalb body (wf_kernel_with syntax (wcv_column syntax sink))
        then Some {| wcv_dense:={|tgr_mapped:=tgi_no_mapping;tgr_reference:=function;tgr_decoded:=decoded;
          tgr_syntax:=syntax;tgr_ids:=ids;tgr_shape:=shape;tgr_input_position:=input;tgr_weight_position:=weight;
          tgr_output_position:=output;tgr_rows_position:=rows;tgr_bias_position:=0|};wcv_crop:=sink |}
        else None
      | _,_,_,_,_=>None end
    | None=>None end
  | None=>None end.

Theorem wcv_check_recipe_sound : forall function result,
  wcv_check_recipe function=Some result ->
  let recipe:=wcv_dense result in let syntax:=tgr_syntax recipe in let shape:=tgr_shape recipe in
  decode_normalized_function Index64 function=Some (tgr_decoded recipe) /\
  wcvc_layoutb shape=true /\ tg_source_checkb syntax (tgr_ids recipe) shape=true /\
  tg_source_checkb (tge_projection syntax (tgr_ids recipe)) (tgr_ids recipe) shape=true /\
  wcvs_check syntax shape (wcv_crop result)=true /\
  decoded_body (decoded_function_region (tgr_decoded recipe))=wf_kernel_with syntax (wcv_column syntax (wcv_crop result)) /\
  let parameters:=decoded_function_parameters (tgr_decoded recipe) in
  let base:=tgi_base (tgr_ids recipe) in
  wf_parameter_position parameters (tid_input base)=Some (tgr_input_position recipe) /\
  wf_parameter_position parameters (tid_weight base)=Some (tgr_weight_position recipe) /\
  wf_parameter_position parameters (wf_view syntax)=Some (tgr_output_position recipe) /\
  wf_parameter_position parameters (wf_rows syntax)=Some (tgr_rows_position recipe) /\
  tg_views_checkb parameters syntax (tgr_ids recipe) (tgr_output_position recipe)=true.
Proof.
  intros function result Checked. unfold wcv_check_recipe in Checked.
  destruct (decode_normalized_function Index64 function) as [decoded|] eqn:Decoded; [|discriminate].
  destruct (wf_parse_with wcv_parse_tail _) as [[syntax crop]|] eqn:Parse; [|discriminate].
  destruct (tg_source_shape syntax (tg_propose syntax)) as [shape|]; [|discriminate].
  repeat match type of Checked with context [wf_parameter_position ?ps ?id]=>
    destruct (wf_parameter_position ps id) eqn:?; [|discriminate] end.
  destruct (_ && structured_region_equalb _ _) eqn:Checks; [|discriminate].
  injection Checked as <-. cbv zeta; cbn.
  repeat rewrite andb_true_iff in Checks. destruct Checks as [[[[[Layout Source] Projection] Views] Crop] Body].
  apply structured_region_equalb_spec in Body. repeat split; assumption || reflexivity.
Qed.
