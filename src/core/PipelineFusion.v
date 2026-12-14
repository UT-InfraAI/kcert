(** * The extracted pipeline-fusion checker (request [pipeline-fusion-check],
    identity [kcert.same-index-fusion/v1]; form F1, flat producer and consumer).

    Input: two exact pipeline components [A] and [B] (consecutive stages of a
    pipeline over one caller), a third component [F] (the fused source, as
    written by the tuner), the mode ([keep]: the store of the intermediate
    stays) and the components that follow [B] in the pipeline ([later]).
    [F]'s parameters are [A]'s followed by [B]'s and its bindings are [A]'s
    followed by [B]'s. The check is [same_index_fusable]; a dropped
    intermediate must, in addition, be bound by no later component.

    The relation reported is [bitwise/v1] when the intermediate is kept (every
    caller byte equal to the pipeline's) and [bitwise-outside/v1] when it is
    dropped (every caller byte equal except those of the intermediate's
    allocation, decision D2 of study/compiler_requests/generic-fusion/PLAN.md).
    Soundness is [pipeline_fusion_check_sound], from
    framework/SourcePipelineFusion.v; it concerns serial source semantics and
    uses no premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm.
From Kcert.Framework Require Import SourcePipeline SourcePipelineFusion.
Import ListNotations.

Definition pipeline_fusion_identity : string := "kcert.same-index-fusion/v1".
Definition pipeline_fusion_relation (keep:bool) : string := if keep then "bitwise/v1" else "bitwise-outside/v1".

Definition pipeline_fusion_check target (cA cB cF:source_pipeline_component target) (keep:bool)
    (later:list (source_pipeline_component target)) : option same_index_plan :=
 match same_index_fusable target cA cB cF keep with
 | Some plan=>if keep || same_index_dead_afterb target cA plan later then Some plan else None
 | None=>None end.

(** The caller position of the intermediate in [A]'s bindings, reported to the caller. *)
Definition pipeline_fusion_intermediate target (cA:source_pipeline_component target) (plan:same_index_plan) : option nat :=
 match nth_error (pipeline_arguments _ cA) (sip_positionT plan) with Some (PipelineArgument k)=>Some k | _=>None end.

Theorem pipeline_fusion_check_sound : forall target (cA cB cF:source_pipeline_component target) keep later plan
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_check target cA cB cF keep later=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros target cA cB cF keep later plan values entries argsA argsB argsF memoryF Check.
 unfold pipeline_fusion_check in Check.
 destruct(same_index_fusable target cA cB cF keep)as[found|]eqn:Fusable;[|discriminate].
 destruct(keep||same_index_dead_afterb target cA found later);[|discriminate].
 injection Check as <-;apply same_index_fusion_refines;exact Fusable.
Qed.

(** A dropped intermediate is bound by no later component of the pipeline. *)
Theorem pipeline_fusion_check_dead : forall target (cA cB cF:source_pipeline_component target) later plan,
 pipeline_fusion_check target cA cB cF false later=Some plan ->
 exists k,nth_error (pipeline_arguments _ cA) (sip_positionT plan)=Some (PipelineArgument k) /\
   forall component,In component later -> ~In (PipelineArgument k) (pipeline_arguments _ component).
Proof.
 intros target cA cB cF later plan Check;unfold pipeline_fusion_check in Check.
 destruct(same_index_fusable target cA cB cF false)as[found|];[|discriminate].
 cbn[orb]in Check;destruct(same_index_dead_afterb target cA found later)eqn:Dead;[|discriminate].
 injection Check as <-;unfold same_index_dead_afterb in Dead.
 destruct(nth_error(pipeline_arguments _ cA)(sip_positionT found))as[[k|value]|];try discriminate.
 exists k;split;[reflexivity|];intros component Member Bound.
 rewrite forallb_forall in Dead;specialize(Dead component Member);rewrite forallb_forall in Dead.
 specialize(Dead _ Bound);cbn in Dead;rewrite Nat.eqb_refl in Dead;discriminate.
Qed.

(** ** The in-place mode ([fusion_mode = "inplace"]): [B] stores its result into the intermediate
    ([U = T]) and [F] stores [B]'s result at [T[i]] only. Relation [bitwise/v1]: every caller byte of
    [F]'s outcome is the pipeline's. Nothing is dropped, so no later stage is consulted. *)
Definition pipeline_fusion_inplace_check target (cA cB cF:source_pipeline_component target) : option same_index_plan :=
 same_index_inplace_fusable target cA cB cF.
Definition pipeline_fusion_inplace_relation : string := "bitwise/v1".

Theorem pipeline_fusion_inplace_check_sound : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_inplace_check target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\ byte_memory_equiv memory memoryF.
Proof. intros;eapply same_index_inplace_fusion_refines;eassumption. Qed.

(** ** The fourth relation in the request: a body that reads its own output at its own index. The request
    first tries the check without it, then the check that admits it: in place, the producer may read the
    intermediate at its index; dropping the intermediate, the consumer may read its output at its index. *)
Definition pipeline_fusion_inplace_check2 target (cA cB cF:source_pipeline_component target) : option same_index_plan :=
 match same_index_inplace_fusable target cA cB cF with
 | Some plan=>Some plan | None=>same_index_inplace_self_fusable target cA cB cF end.
Theorem pipeline_fusion_inplace_check2_sound : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_inplace_check2 target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\ byte_memory_equiv memory memoryF.
Proof.
 intros target cA cB cF plan values entries argsA argsB argsF memoryF Check.
 unfold pipeline_fusion_inplace_check2 in Check.
 destruct(same_index_inplace_fusable target cA cB cF)as[found|]eqn:First.
 - injection Check as <-;eapply same_index_inplace_fusion_refines;exact First.
 - eapply same_index_inplace_self_fusion_refines;exact Check.
Qed.
Definition pipeline_fusion_check2 target (cA cB cF:source_pipeline_component target) (keep:bool)
    (later:list (source_pipeline_component target)) : option same_index_plan :=
 match pipeline_fusion_check target cA cB cF keep later with
 | Some plan=>Some plan
 | None=>if keep then None else
     match same_index_drop_self_fusable target cA cB cF with
     | Some plan=>if same_index_dead_afterb target cA plan later then Some plan else None
     | None=>None end end.
Theorem pipeline_fusion_check2_sound : forall target (cA cB cF:source_pipeline_component target) keep later plan
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_check2 target cA cB cF keep later=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros target cA cB cF keep later plan values entries argsA argsB argsF memoryF Check.
 unfold pipeline_fusion_check2 in Check.
 destruct(pipeline_fusion_check target cA cB cF keep later)as[found|]eqn:First.
 - injection Check as <-;eapply pipeline_fusion_check_sound;exact First.
 - destruct keep;[discriminate|].
   destruct(same_index_drop_self_fusable target cA cB cF)as[found|]eqn:Second;[|discriminate].
   destruct(same_index_dead_afterb target cA found later);[|discriminate].
   injection Check as <-;eapply same_index_drop_self_fusion_refines;exact Second.
Qed.

(** ** Output-fold producers (form F1, milestone M2): the request tries the flat checks first and then the
    nest check of framework/SourcePipelineNestFusion.v ([A] a row/column nest with readonly folds whose
    column body ends in its only store at the row-major output index). It answers the caller position of
    the intermediate in [A]'s bindings. Same relations: [bitwise/v1] when kept, [bitwise-outside/v1] when
    dropped (and then bound by no later component). *)
From Kcert.Analyses.samefusion Require Import SameIndexNestForm InlineForm.
From Kcert.Framework Require Import SourcePipelineNestFusion SourcePipelineInline.
(** Producer inlining (form F3, #1419): when the intermediate is dropped and neither same-index form applies, the
    request tries the inline check of framework/SourcePipelineInline.v ([B] with [A]'s body at every load of [T],
    any loop form for [B]), with the same relation [bitwise-outside/v1] and the same dead-intermediate condition. *)
Definition pipeline_fusion_check3 target (cA cB cF:source_pipeline_component target) (keep:bool)
    (later:list (source_pipeline_component target)) : option nat :=
 match pipeline_fusion_check2 target cA cB cF keep later with
 | Some plan=>Some (sip_positionT plan)
 | None=>match nest_fusable target cA cB cF keep with
   | Some plan=>if keep || nest_dead_afterb target cA plan later then Some (np_positionT plan) else None
   | None=>if keep then None else match inline_fusable target cA cB cF with
     | Some plan=>if inline_dead_afterb target cA plan later then Some (ilp_positionT plan) else None
     | None=>None end end end.
Definition pipeline_fusion_intermediate_at target (cA:source_pipeline_component target) (position:nat) : option nat :=
 match nth_error (pipeline_arguments _ cA) position with Some (PipelineArgument k)=>Some k | _=>None end.

Theorem pipeline_fusion_check3_sound : forall target (cA cB cF:source_pipeline_component target) keep later position
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_check3 target cA cB cF keep later=Some position ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA position=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros target cA cB cF keep later position values entries argsA argsB argsF memoryF Check.
 unfold pipeline_fusion_check3 in Check.
 destruct(pipeline_fusion_check2 target cA cB cF keep later)as[plan|]eqn:Flat.
 - injection Check as <-;eapply pipeline_fusion_check2_sound;exact Flat.
 - destruct(nest_fusable target cA cB cF keep)as[plan|]eqn:Nest.
   + destruct(keep||nest_dead_afterb target cA plan later);[|discriminate].
     injection Check as <-;eapply nest_fusion_refines;exact Nest.
   + destruct keep;[discriminate|].
     destruct(inline_fusable target cA cB cF)as[plan|]eqn:Inline;[|discriminate].
     destruct(inline_dead_afterb target cA plan later);[|discriminate].
     injection Check as <-;intros Arguments ArgumentsF Callers CallerF OutcomeF.
     exact(inline_fusion_refines _ _ _ _ _ _ _ _ _ _ _ Inline Arguments ArgumentsF Callers CallerF OutcomeF).
Qed.

(** A dropped intermediate of the inline form is bound by no later component of the pipeline. *)
Theorem pipeline_fusion_check3_inline_dead : forall target (cA cB cF:source_pipeline_component target) later plan,
 pipeline_fusion_check2 target cA cB cF false later=None -> nest_fusable target cA cB cF false=None ->
 inline_fusable target cA cB cF=Some plan ->
 pipeline_fusion_check3 target cA cB cF false later=Some (ilp_positionT plan) ->
 exists k,nth_error (pipeline_arguments _ cA) (ilp_positionT plan)=Some (PipelineArgument k) /\
   forall component,In component later -> ~In (PipelineArgument k) (pipeline_arguments _ component).
Proof.
 intros target cA cB cF later plan Flat Nest Inline Check;unfold pipeline_fusion_check3 in Check.
 rewrite Flat,Nest,Inline in Check.
 destruct(inline_dead_afterb target cA plan later)eqn:Dead;[|discriminate].
 unfold inline_dead_afterb in Dead.
 destruct(nth_error(pipeline_arguments _ cA)(ilp_positionT plan))as[[k|value]|];try discriminate.
 exists k;split;[reflexivity|];intros component Member Bound.
 rewrite forallb_forall in Dead;specialize(Dead component Member);rewrite forallb_forall in Dead.
 specialize(Dead _ Bound);cbn in Dead;rewrite Nat.eqb_refl in Dead;discriminate.
Qed.

(** A dropped intermediate of the nest form is bound by no later component of the pipeline. *)
Theorem pipeline_fusion_check3_nest_dead : forall target (cA cB cF:source_pipeline_component target) later plan,
 pipeline_fusion_check2 target cA cB cF false later=None -> nest_fusable target cA cB cF false=Some plan ->
 pipeline_fusion_check3 target cA cB cF false later=Some (np_positionT plan) ->
 exists k,nth_error (pipeline_arguments _ cA) (np_positionT plan)=Some (PipelineArgument k) /\
   forall component,In component later -> ~In (PipelineArgument k) (pipeline_arguments _ component).
Proof.
 intros target cA cB cF later plan Flat Nest Check;unfold pipeline_fusion_check3 in Check.
 rewrite Flat,Nest in Check;cbn[orb]in Check.
 destruct(nest_dead_afterb target cA plan later)eqn:Dead;[|discriminate].
 unfold nest_dead_afterb in Dead.
 destruct(nth_error(pipeline_arguments _ cA)(np_positionT plan))as[[k|value]|];try discriminate.
 exists k;split;[reflexivity|];intros component Member Bound.
 rewrite forallb_forall in Dead;specialize(Dead component Member);rewrite forallb_forall in Dead.
 specialize(Dead _ Bound);cbn in Dead;rewrite Nat.eqb_refl in Dead;discriminate.
Qed.

(** In-place flat and output-fold producers both return the caller position of the intermediate. *)
Definition pipeline_fusion_inplace_check3 target (cA cB cF:source_pipeline_component target) : option nat :=
 match pipeline_fusion_inplace_check2 target cA cB cF with
 | Some plan=>Some (sip_positionT plan)
 | None=>option_map np_positionT (nest_mode_fusable true target cA cB cF false)
 end.
Theorem pipeline_fusion_inplace_check3_sound : forall target (cA cB cF:source_pipeline_component target) position
 values entries argsA argsB argsF memoryF,
 pipeline_fusion_inplace_check3 target cA cB cF=Some position ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA position=Some view /\ byte_memory_equiv memory memoryF.
Proof.
 intros target cA cB cF position values entries argsA argsB argsF memoryF Check.
 unfold pipeline_fusion_inplace_check3 in Check.
 destruct(pipeline_fusion_inplace_check2 target cA cB cF)as[flat|]eqn:Flat.
 - injection Check as <-;eapply pipeline_fusion_inplace_check2_sound;exact Flat.
 - destruct(nest_mode_fusable true target cA cB cF false)as[nest|]eqn:Nest;[|discriminate].
   injection Check as <-;eapply (nest_mode_fusion_refines true);exact Nest.
Qed.
