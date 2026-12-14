(** The checked native recipe of a mapped block-tap TF32 phase-convolution stage
    (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md). The stage is the
    [loop.map_output_folds] mapping of a [packed_conv] source (Tf32PhaseBlockTapTemplate.v); its
    scalar reference is reconstructed, decoded and checked against the packed template. As for
    [tq_check_recipe], the loop attributes of the mapped stage (the printer's marker
    [kcert.phase_blocktap = band] on the outer loop) are not read here. Native selection must
    additionally match the immutable original ([tb_origin_matchesb]).

    Also: [tb_premises_dischargeb] (the value premises cover the input and the packed weights) and
    [tb_source_plan] (the analogue of [tq_source_plan] for the pass). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseBlockTapTemplate Tf32PhaseBlockTapFacts.
Import ListNotations.
Open Scope nat_scope.

Record tb_recipe := {
  tbr_mapped:wf_mapped;
  tbr_reference:normalized_function;
  tbr_decoded:decoded_function;
  tbr_syntax:warp_fold_syntax;
  tbr_ids:tb_ids;
  tbr_shape:tq_shape;
  tbr_input_position:nat;tbr_weight_position:nat;tbr_output_position:nat;tbr_rows_position:nat}.

(** Source-level check, shared by the pass and the native recipe. The caller views are those of
    the phase recipe: input, (packed) weight and output. *)
Definition tb_source_recipe (decoded:decoded_function) : option (warp_fold_syntax*tb_ids*tq_shape*(nat*nat*nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=tb_propose syntax in
    match tb_source_shape syntax ids with
    | Some s=>if tb_source_checkb syntax ids s then
      let parameters:=decoded_function_parameters decoded in
      match wf_parameter_position parameters (tid_input (tbi_base ids)),wf_parameter_position parameters (tid_weight (tbi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax) with
      | Some input,Some weight,Some output,Some rows=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax (tq_load_ids (tbi_tq ids)) output then Some (syntax,ids,s,(input,weight,output,rows)) else None
        | _,_,_,_=>None end
      | _,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Definition tb_check_recipe (function:normalized_function) : option tb_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match tb_source_recipe decoded with
        | Some (syntax,ids,s,(input,weight,output,rows))=>
          Some {|tbr_mapped:=mapped;tbr_reference:=reference;tbr_decoded:=decoded;tbr_syntax:=syntax;tbr_ids:=ids;
            tbr_shape:=s;tbr_input_position:=input;tbr_weight_position:=weight;tbr_output_position:=output;
            tbr_rows_position:=rows|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Definition tb_origin_matchesb (origin:subgroup_native_origin) recipe := match subgroup_origin_index origin with
  | Index64=>list_equalb subgroup_origin_parameter_eqb (subgroup_origin_parameters origin)
    (decoded_function_parameters (tbr_decoded recipe)) &&
    structured_region_equalb (subgroup_origin_body origin) (decoded_body (decoded_function_region (tbr_decoded recipe)))
  | Index32=>false end.

(** The value premises cover the recipe's input and packed-weight arguments ([B <= 56]). *)
Definition tb_premises_dischargeb premises function :=
  match tb_check_recipe function with
  | Some recipe=>tg_premise_coversb premises (tbr_input_position recipe) && tg_premise_coversb premises (tbr_weight_position recipe)
  | None=>false end.

(** The source plan of the pass: the checked packed template and a caller bound on the row count. *)
Definition tb_source_plan (parameters:list (nat*runtime_type)) schema body : option tq_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=tb_propose syntax in
    match tb_source_shape syntax ids with
    | Some s=>if tb_source_checkb syntax ids s then
      match wf_parameter_position parameters (wf_rows syntax) with
      | Some rows_position=>match native_index_upper Index64 (map snd parameters) schema rows_position with
        | Some upper=>if (0<?upper)%Z then Some s else None
        | None=>None end
      | None=>None end
      else None
    | None=>None end
  | None=>None end.

(** ** Soundness *)
Theorem tb_source_recipe_sound : forall decoded syntax ids s input weight output rows,
  tb_source_recipe decoded=Some (syntax,ids,s,(input,weight,output,rows)) ->
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=tb_propose syntax /\
  tb_source_shape syntax ids=Some s /\ tb_source_checkb syntax ids s=true /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_input (tbi_base ids))=Some input /\
  wf_parameter_position (decoded_function_parameters decoded) (tid_weight (tbi_base ids))=Some weight /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_view syntax)=Some output /\
  wf_parameter_position (decoded_function_parameters decoded) (wf_rows syntax)=Some rows /\
  tg_views_checkb (decoded_function_parameters decoded) syntax (tq_load_ids (tbi_tq ids)) output=true /\
  nth_error (decoded_function_parameters decoded) rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros decoded syntax ids s input weight output rows Checked;unfold tb_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (tb_source_shape found (tb_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tb_source_checkb found (tb_propose found) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (tid_input (tbi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tbi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _) eqn:Views;[|discriminate].
  injection Checked as <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption.
  rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.
Theorem tb_check_recipe_sound : forall function recipe,tb_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (tbr_reference recipe)=Some (tbr_decoded recipe) /\
  tb_source_recipe (tbr_decoded recipe)=Some (tbr_syntax recipe,tbr_ids recipe,tbr_shape recipe,
    (tbr_input_position recipe,tbr_weight_position recipe,tbr_output_position recipe,tbr_rows_position recipe)).
Proof.
  intros function recipe Checked;unfold tb_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tb_source_recipe decoded) as [[[[syntax ids] s] [[[input weight] output] rows]]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
(** A checked recipe has a block-tap shape. *)
Theorem tb_check_recipe_shape : forall function recipe,tb_check_recipe function=Some recipe ->
  tb_shape_validb (tbr_shape recipe)=true.
Proof.
  intros function recipe Checked.
  destruct (tb_check_recipe_sound _ _ Checked) as [_ Source].
  destruct (tb_source_recipe_sound _ _ _ _ _ _ _ _ Source) as [_ [_ [_ [Check _]]]].
  exact (tbf_shape _ _ _ (tb_source_checkb_sound _ _ _ Check)).
Qed.
Theorem tb_check_recipe_facts : forall function recipe,tb_check_recipe function=Some recipe ->
  tb_source_facts (tbr_syntax recipe) (tbr_ids recipe) (tbr_shape recipe).
Proof.
  intros function recipe Checked.
  destruct (tb_check_recipe_sound _ _ Checked) as [_ Source].
  destruct (tb_source_recipe_sound _ _ _ _ _ _ _ _ Source) as [_ [_ [_ [Check _]]]].
  exact (tb_source_checkb_sound _ _ _ Check).
Qed.

(** No premises discharge nothing; a discharging list covers the input and weight positions. *)
Theorem tb_premises_dischargeb_nil : forall function,tb_premises_dischargeb [] function=false.
Proof. intros;unfold tb_premises_dischargeb;destruct (tb_check_recipe function);reflexivity. Qed.
Theorem tb_premises_discharge_covers : forall premises function recipe,
  tb_premises_dischargeb premises function=true -> tb_check_recipe function=Some recipe ->
  tg_premise_coversb premises (tbr_input_position recipe)=true /\ tg_premise_coversb premises (tbr_weight_position recipe)=true.
Proof.
  intros premises function recipe Discharge Recipe;unfold tb_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff;exact Discharge.
Qed.

(** The source plan accepts exactly checked packed sources with a positive caller bound on [rows]. *)
Theorem tb_source_plan_sound : forall parameters schema body s,tb_source_plan parameters schema body=Some s ->
  exists syntax rows_position upper,wf_describe body=Some syntax /\
  tb_source_shape syntax (tb_propose syntax)=Some s /\ tb_source_checkb syntax (tb_propose syntax) s=true /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows_position /\
  native_index_upper Index64 (map snd parameters) schema rows_position=Some upper /\ (0<upper)%Z /\
  tb_shape_validb s=true.
Proof.
  intros parameters schema body s Plan;unfold tb_source_plan in Plan.
  destruct (wf_describe body) as [syntax|];[|discriminate].
  destruct (tb_source_shape syntax (tb_propose syntax)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tb_source_checkb syntax (tb_propose syntax) shape) eqn:Check;[|discriminate].
  destruct (wf_parameter_position parameters (wf_rows syntax)) as [position|] eqn:Position;[|discriminate].
  destruct (native_index_upper Index64 (map snd parameters) schema position) as [upper|] eqn:Upper;[|discriminate].
  destruct (Z.ltb_spec 0 upper) as [Positive|];[|discriminate].
  injection Plan as <-.
  exists syntax,position,upper;repeat split;try assumption.
  exact (tbf_shape _ _ _ (tb_source_checkb_sound _ _ _ Check)).
Qed.
