(** The TF32 phase-convolution source with a general scalar epilogue.

    The source is the phase template of Tf32PhaseTemplate.v with a
    straight-line epilogue (analyses/epilogue/ScalarEpilogue.v) between the
    fold and the single store:

      sum = for t < TERMS iter_args(acc = +0.0) { ... };
      E;                                   (the epilogue)
      outidx = obase + p; output[outidx] = value

    The epilogue loads caller views at the column [p], the row [r], the
    channel [r % OC] of the row prefix, or an output index [obase + p]. The
    check includes the phase template check of the projection: the same
    source with the epilogue removed, storing the fold result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

Definition tqe_dot syntax := nth 0 (wf_results syntax) 0.
Definition tqe_base ids := tid_obase (tqi_base ids).
Definition tqe_out_index ids := tid_outidx (tqi_base ids).
(** The fixed indices an epilogue load may use: the column, the row and the channel. *)
Definition tqe_fixed syntax ids := [wf_column syntax;wf_row syntax;tid_channel (tqi_base ids)].
Definition tqe_initial_scope syntax := {|eps_floats:=[tqe_dot syntax];eps_conditions:=[];eps_indices:=[]|}.

(** The projection: the same source with the epilogue removed, storing the fold result. *)
Definition tqe_projection syntax ids : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[ep_output_index (tqe_base ids) (wf_column syntax) (tqe_out_index ids)];
    wf_view:=wf_view syntax;wf_value:=tqe_dot syntax;wf_index:=wf_index syntax|}.

(** The phase ids of the source. The phase template names the output index after the first tail
    instruction; here the output index is the tail's last instruction. *)
Definition tqe_index_syntax syntax : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[last (wf_tail syntax) (UnsupportedInstruction EmptyString)];
    wf_view:=wf_view syntax;wf_value:=wf_value syntax;wf_index:=wf_index syntax|}.
Definition tqe_propose syntax : tq_ids := tq_propose (tqe_index_syntax syntax).

Definition tqe_epilogue syntax ids :=
  ep_split_tail (tqe_base ids) (wf_column syntax) (tqe_out_index ids) (wf_tail syntax).

Definition tqe_source_checkb syntax ids s (epilogue:list structured_instruction) :=
  let root:=wf_root syntax in
  tq_source_checkb (tqe_projection syntax ids) ids s &&
  (match epilogue with []=>false | _=>true end) &&
  (match ep_tail_scope root (tqe_base ids) (wf_column syntax) (tqe_fixed syntax ids) (tqe_initial_scope syntax) epilogue with
   | Some _=>true | None=>false end) &&
  (match ep_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ep_literalb root id)) (tqe_dot syntax::tqe_fixed syntax ids) &&
  tc_distinctb (tqe_dot syntax::tqe_fixed syntax ids++[tqe_base ids;tqe_out_index ids;wf_view syntax;
    tid_input (tqi_base ids);tid_weight (tqi_base ids)]++ep_tail_results epilogue).

(** The checked recipe: the phase recipe of the stage, its epilogue and the
    parameter positions of the views the epilogue loads. *)
Record tqe_recipe := {tqer_phase:tq_recipe;tqer_epilogue:list structured_instruction;tqer_views:list (nat*nat)}.

Fixpoint tqe_view_positions (parameters:list (nat*runtime_type)) (views:list nat) : option (list (nat*nat)) :=
  match views with
  | []=>Some []
  | view::rest=>match wf_parameter_position parameters view,tqe_view_positions parameters rest with
    | Some position,Some others=>Some ((view,position)::others)
    | _,_=>None end end.
Definition tqe_views_checkb (parameters:list (nat*runtime_type)) output views :=
  forallb (subgroup_caller_fp32_viewb parameters) views &&
  subgroup_parameter_read_views_checkb parameters output views.

Definition tqe_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (warp_fold_syntax*tq_ids*tq_shape*(nat*nat*nat*nat)*list structured_instruction*list (nat*nat)) :=
  match wf_describe body with
  | Some syntax=>let ids:=tqe_propose syntax in
    match tq_source_shape syntax ids,tqe_epilogue syntax ids with
    | Some s,Some epilogue=>if tqe_source_checkb syntax ids s epilogue then
      let views:=ep_tail_views epilogue in
      match wf_parameter_position parameters (tid_input (tqi_base ids)),wf_parameter_position parameters (tid_weight (tqi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        tqe_view_positions parameters views with
      | Some input,Some weight,Some output,Some rows,Some positions=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax (tq_load_ids ids) output && tqe_views_checkb parameters output views then
            Some (syntax,ids,s,(input,weight,output,rows),epilogue,positions) else None
        | _,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

Definition tqe_check_recipe (function:normalized_function) : option tqe_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tqe_source_recipe (decoded_function_parameters decoded)
          (decoded_body (decoded_function_region decoded)) with
        | Some (syntax,ids,s,(input,weight,output,rows),epilogue,views)=>
          Some {|tqer_phase:={|tqr_mapped:=mapped;tqr_reference:=reference;tqr_decoded:=decoded;tqr_syntax:=syntax;
              tqr_ids:=ids;tqr_shape:=s;tqr_input_position:=input;tqr_weight_position:=weight;
              tqr_output_position:=output;tqr_rows_position:=rows|};
            tqer_epilogue:=epilogue;tqer_views:=views|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

(** The pass checks the serial source itself. *)
Definition tqe_check_source {S:Type} (parameters:list (nat*runtime_type)) (_schema:S) (body:structured_region) :=
  tqe_source_recipe parameters body.

Theorem tqe_source_recipe_sound : forall parameters body syntax ids s input weight output rows epilogue views,
  tqe_source_recipe parameters body=Some (syntax,ids,s,(input,weight,output,rows),epilogue,views) ->
  wf_describe body=Some syntax /\ ids=tqe_propose syntax /\ tq_source_shape syntax ids=Some s /\
  tqe_epilogue syntax ids=Some epilogue /\ tqe_source_checkb syntax ids s epilogue=true /\
  wf_parameter_position parameters (tid_input (tqi_base ids))=Some input /\
  wf_parameter_position parameters (tid_weight (tqi_base ids))=Some weight /\
  wf_parameter_position parameters (wf_view syntax)=Some output /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows /\
  tqe_view_positions parameters (ep_tail_views epilogue)=Some views /\
  tg_views_checkb parameters syntax (tq_load_ids ids) output=true /\
  tqe_views_checkb parameters output (ep_tail_views epilogue)=true /\
  nth_error parameters rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros parameters body syntax ids s input weight output rows epilogue views Checked;unfold tqe_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tq_source_shape found (tqe_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tqe_epilogue found (tqe_propose found)) as [tail|] eqn:Tail;[|discriminate].
  destruct (tqe_source_checkb found (tqe_propose found) shape tail) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input (tqi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tqi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (tqe_view_positions _ _) as [found_views|] eqn:V;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _ && tqe_views_checkb _ _ _) eqn:Views;[|discriminate].
  apply Bool.andb_true_iff in Views as [Tg Tqe].
  injection Checked as <- <- <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.

Theorem tqe_check_recipe_sound : forall function recipe,tqe_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tqr_reference (tqer_phase recipe))=Some (tqr_decoded (tqer_phase recipe)) /\
  tqe_source_recipe (decoded_function_parameters (tqr_decoded (tqer_phase recipe)))
    (decoded_body (decoded_function_region (tqr_decoded (tqer_phase recipe))))=
    Some (tqr_syntax (tqer_phase recipe),tqr_ids (tqer_phase recipe),tqr_shape (tqer_phase recipe),
      (tqr_input_position (tqer_phase recipe),tqr_weight_position (tqer_phase recipe),
       tqr_output_position (tqer_phase recipe),tqr_rows_position (tqer_phase recipe)),
      tqer_epilogue recipe,tqer_views recipe).
Proof.
  intros function recipe Checked;unfold tqe_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tqe_source_recipe _ _) as [[[[[[syntax ids] s] [[[input weight] output] rows]] epilogue] views]|] eqn:Source;
    [|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
