(** The generalized TF32 convolution source with a general scalar epilogue.

    The source is the bias-free convolution template of Tf32ConvTemplate.v with a straight-line
    epilogue (analyses/epilogue/ScalarEpilogue.v) between the fold and the single store:

      sum = for t < TERMS iter_args(acc = +0.0) { ... };
      E;                                   (the epilogue)
      outidx = obase + p; output[outidx] = value

    The epilogue loads caller views at the column [p], the row [r], the channel [r % OC] of the
    row prefix, or an output index [obase + p]. The check includes the convolution template check
    of the projection: the same source with the epilogue removed, storing the fold result. The
    projection is bias-free (a bias is an epilogue load and addition). This follows the phase
    epilogue (analyses/tf32phase/Tf32PhaseEpilogueTemplate.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

Definition tge_dot syntax := nth 0 (wf_results syntax) 0.
Definition tge_base ids := tid_obase (tgi_base ids).
Definition tge_out_index ids := tid_outidx (tgi_base ids).
(** The fixed indices an epilogue load may use: the column, the row and the channel. *)
Definition tge_fixed syntax ids := [wf_column syntax;wf_row syntax;tid_channel (tgi_base ids)].
Definition tge_initial_scope syntax := {|eps_floats:=[tge_dot syntax];eps_conditions:=[];eps_indices:=[]|}.

(** The projection: the same source with the epilogue removed, storing the fold result. *)
Definition tge_projection syntax ids : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[ep_output_index (tge_base ids) (wf_column syntax) (tge_out_index ids)];
    wf_view:=wf_view syntax;wf_value:=tge_dot syntax;wf_index:=wf_index syntax|}.

(** The convolution ids of the source: [tg_propose] reads the output index from a one-instruction
    tail (no bias); here the output index is the tail's last instruction. *)
Definition tge_index_syntax syntax : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[last (wf_tail syntax) (UnsupportedInstruction EmptyString)];
    wf_view:=wf_view syntax;wf_value:=wf_value syntax;wf_index:=wf_index syntax|}.
Definition tge_propose syntax : tg_ids := tg_propose (tge_index_syntax syntax).

Definition tge_epilogue syntax ids :=
  ep_split_tail (tge_base ids) (wf_column syntax) (tge_out_index ids) (wf_tail syntax).

Definition tge_source_checkb syntax ids s (epilogue:list structured_instruction) :=
  let root:=wf_root syntax in
  tg_source_checkb (tge_projection syntax ids) ids s && negb (tg_bias s) &&
  (match epilogue with []=>false | _=>true end) &&
  (match ep_tail_scope root (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_initial_scope syntax) epilogue with
   | Some _=>true | None=>false end) &&
  (match ep_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ep_literalb root id)) (tge_dot syntax::tge_fixed syntax ids) &&
  tc_distinctb (tge_dot syntax::tge_fixed syntax ids++[tge_base ids;tge_out_index ids;wf_view syntax;
    tid_input (tgi_base ids);tid_weight (tgi_base ids)]++ep_tail_results epilogue).

(** The checked recipe: the convolution recipe of the stage (its bias position is [0]), its
    epilogue and the parameter positions of the views the epilogue loads. *)
Record tge_recipe := {tger_conv:tg_recipe;tger_epilogue:list structured_instruction;tger_views:list (nat*nat)}.

Fixpoint tge_view_positions (parameters:list (nat*runtime_type)) (views:list nat) : option (list (nat*nat)) :=
  match views with
  | []=>Some []
  | view::rest=>match wf_parameter_position parameters view,tge_view_positions parameters rest with
    | Some position,Some others=>Some ((view,position)::others)
    | _,_=>None end end.
Definition tge_views_checkb (parameters:list (nat*runtime_type)) output views :=
  forallb (subgroup_caller_fp32_viewb parameters) views &&
  subgroup_parameter_read_views_checkb parameters output views.

Definition tge_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (warp_fold_syntax*tg_ids*tg_shape*(nat*nat*nat*nat)*list structured_instruction*list (nat*nat)) :=
  match wf_describe body with
  | Some syntax=>let ids:=tge_propose syntax in
    match tg_source_shape syntax ids,tge_epilogue syntax ids with
    | Some s,Some epilogue=>if tge_source_checkb syntax ids s epilogue then
      let views:=ep_tail_views epilogue in
      match wf_parameter_position parameters (tid_input (tgi_base ids)),wf_parameter_position parameters (tid_weight (tgi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        tge_view_positions parameters views with
      | Some input,Some weight,Some output,Some rows,Some positions=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax ids output && tge_views_checkb parameters output views then
            Some (syntax,ids,s,(input,weight,output,rows),epilogue,positions) else None
        | _,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

Definition tge_check_recipe (function:normalized_function) : option tge_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tge_source_recipe (decoded_function_parameters decoded)
          (decoded_body (decoded_function_region decoded)) with
        | Some (syntax,ids,s,(input,weight,output,rows),epilogue,views)=>
          Some {|tger_conv:={|tgr_mapped:=mapped;tgr_reference:=reference;tgr_decoded:=decoded;tgr_syntax:=syntax;
              tgr_ids:=ids;tgr_shape:=s;tgr_input_position:=input;tgr_weight_position:=weight;
              tgr_output_position:=output;tgr_rows_position:=rows;tgr_bias_position:=0|};
            tger_epilogue:=epilogue;tger_views:=views|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

(** The pass checks the serial source itself. *)
Definition tge_check_source {S:Type} (parameters:list (nat*runtime_type)) (_schema:S) (body:structured_region) :=
  tge_source_recipe parameters body.

Theorem tge_source_recipe_sound : forall parameters body syntax ids s input weight output rows epilogue views,
  tge_source_recipe parameters body=Some (syntax,ids,s,(input,weight,output,rows),epilogue,views) ->
  wf_describe body=Some syntax /\ ids=tge_propose syntax /\ tg_source_shape syntax ids=Some s /\
  tge_epilogue syntax ids=Some epilogue /\ tge_source_checkb syntax ids s epilogue=true /\
  wf_parameter_position parameters (tid_input (tgi_base ids))=Some input /\
  wf_parameter_position parameters (tid_weight (tgi_base ids))=Some weight /\
  wf_parameter_position parameters (wf_view syntax)=Some output /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows /\
  tge_view_positions parameters (ep_tail_views epilogue)=Some views /\
  tg_views_checkb parameters syntax ids output=true /\
  tge_views_checkb parameters output (ep_tail_views epilogue)=true /\
  nth_error parameters rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros parameters body syntax ids s input weight output rows epilogue views Checked;unfold tge_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tg_source_shape found (tge_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tge_epilogue found (tge_propose found)) as [tail|] eqn:Tail;[|discriminate].
  destruct (tge_source_checkb found (tge_propose found) shape tail) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input (tgi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tgi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (tge_view_positions _ _) as [found_views|] eqn:V;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _ && tge_views_checkb _ _ _) eqn:Views;[|discriminate].
  apply Bool.andb_true_iff in Views as [Tg Tge].
  injection Checked as <- <- <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.

Theorem tge_check_recipe_sound : forall function recipe,tge_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tgr_reference (tger_conv recipe))=Some (tgr_decoded (tger_conv recipe)) /\
  tge_source_recipe (decoded_function_parameters (tgr_decoded (tger_conv recipe)))
    (decoded_body (decoded_function_region (tgr_decoded (tger_conv recipe))))=
    Some (tgr_syntax (tger_conv recipe),tgr_ids (tger_conv recipe),tgr_shape (tger_conv recipe),
      (tgr_input_position (tger_conv recipe),tgr_weight_position (tger_conv recipe),
       tgr_output_position (tger_conv recipe),tgr_rows_position (tger_conv recipe)),
      tger_epilogue recipe,tger_views recipe).
Proof.
  intros function recipe Checked;unfold tge_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tge_source_recipe _ _) as [[[[[[syntax ids] s] [[[input weight] output] rows]] epilogue] views]|] eqn:Source;
    [|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.

(** A checked recipe is bias-free. *)
Theorem tge_check_recipe_no_bias : forall function recipe,tge_check_recipe function=Some recipe ->
  tg_bias (tgr_shape (tger_conv recipe))=false.
Proof.
  intros function recipe Checked.
  destruct (tge_check_recipe_sound _ _ Checked) as [_ Source].
  destruct (tge_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ Source) as [_ [_ [_ [_ [SourceChecked _]]]]].
  unfold tge_source_checkb in SourceChecked;repeat rewrite Bool.andb_true_iff in SourceChecked.
  destruct SourceChecked as [[[[[[_ NoBias] _] _] _] _] _].
  apply Bool.negb_true_iff;exact NoBias.
Qed.
