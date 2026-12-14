(** Concrete canonical guarded-dot instantiation of the internal store law.
    Original operand samples and budget are derived from actual executions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR
 FloatingMemoryTotality ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget FloatingResult.
From Kcert.Spec.machine Require Import ByteMemory Memref TypedStorage TypedMemref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.HalfDotNumericalTrace halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Numerics.output Require Import GuardedHalfDotOutputNumerics.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Numerics Require Import CanonicalGuardedDotStore.

(** The slot budget is the immutable original observer's expression. In public
    integration, the compiled source context supplies this equality from its
    original source/input/output-slot relation. It is not caller JSON data. *)
Theorem actual_canonical_guarded_dot_store:forall shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
 source_parent source_after source_truncated candidate_first source_memory candidate_memory upper source_value candidate_value
 slot budget source_view candidate_view source_args candidate_args source_final candidate_final,
 describe_half_dot_body(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))
   (half_dot_form_region(guarded_loop_form shape))=Some(guarded_loop_form shape)->
 readonly_prefix_checkb(half_dot_prefix(guarded_loop_form shape))=true->
 half_dot_left(half_dot_suffix(guarded_loop_form shape))<>half_dot_carry(half_dot_suffix(guarded_loop_form shape))->
 half_dot_right(half_dot_suffix(guarded_loop_form shape))<>half_dot_carry(half_dot_suffix(guarded_loop_form shape))->
 source_parent(guarded_loop_lower shape)=Some(ScalarBinding(Bits Index 0))->
 source_parent(guarded_loop_step shape)=Some(ScalarBinding(Bits Index 1))->
 source_parent(guarded_loop_original_seed shape)=Some source_half_dot_zero->
 original_half_dot_source_bounds iw source_parent(guarded_loop_lower shape)(guarded_loop_upper shape)(guarded_loop_step shape)=Returned(0,upper)->
 (Z.to_nat upper<=256)%nat->
 environments_agree_on[guarded_loop_lower shape;guarded_loop_upper shape;guarded_loop_step shape;guarded_loop_original_seed shape]source_parent candidate_first->
 guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context source_parent candidate_first source_memory candidate_memory->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (guarded_half_dot_source_loop shape)source_parent source_memory=Returned(source_after,source_memory)->
 eval_instruction_in_context iw cfg context truncate_fuel(eval_region_in_context truncate_fuel iw cfg context)
 (FloatingInstruction result(FloatTruncate NearestEven)[guarded_loop_original_result shape])source_after source_memory=
 Returned(source_truncated,source_memory)->
 source_truncated result=Some source_value ->
 eval_region_in_context candidate_fuel iw cfg context YieldExit[FloatingType Binary16]
 (guarded_half_dot_output_region shape guard ids result(RegionEnd YieldExit[result]))candidate_first candidate_memory=
 Returned([candidate_value],candidate_memory)->
 budget slot=original_half_dot_local_budget(guarded_loop_form shape)source_fuel iw cfg context source_parent
   (guarded_loop_induction shape)(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))upper source_memory ->
 typed_view_valid {|typed_view_kind:=FloatingStorage Binary16;typed_view_layout:=source_view|}->
 typed_view_valid {|typed_view_kind:=FloatingStorage Binary16;typed_view_layout:=candidate_view|}->
 output_format slot=Binary16 ->view_allocation source_view=output_allocation slot ->view_allocation candidate_view=output_allocation slot ->
 resolve_memref_access iw source_view source_args=Returned(output_offset slot)->
 resolve_memref_access iw candidate_view candidate_args=Returned(output_offset slot)->
 eval_runtime_memref_store iw cfg(execution_access_context context)source_memory(FloatingMemrefBinding Binary16 source_view)source_args source_value=Returned source_final ->
 eval_runtime_memref_store iw cfg(execution_access_context context)candidate_memory(FloatingMemrefBinding Binary16 candidate_view)candidate_args candidate_value=Returned candidate_final ->
 actual_paired_floating_store iw cfg(execution_access_context context)(execution_access_context context)Binary16 slot budget
   source_memory candidate_memory source_final candidate_final.
Proof.
 intros shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context source_parent source_after source_truncated candidate_first
 source_memory candidate_memory upper source_value candidate_value slot budget source_view candidate_view source_args candidate_args source_final candidate_final
 Described Checked Left Right Lo Delta Zero Bounds Count Agree Coupling Source Truncate Value Candidate Budget SourceView CandidateView Format
 SourceId CandidateId SourceResolve CandidateResolve SourceStore CandidateStore.
 destruct(actual_complete_guarded_dot_output shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
   source_parent source_after source_truncated candidate_first source_memory candidate_memory[candidate_value]candidate_memory upper
   Described Checked Left Right Lo Delta Zero Bounds Count Agree Coupling Source Truncate Candidate)
   as(samples&original&selected&Original&Selected&Final&Length&Collected&Observer&Boundary&Relation).
 assert(OriginalValue:original=source_value)by(congruence).
 assert(SelectedValue:selected=candidate_value)by(congruence).
 subst original selected.
 eapply actual_same_or_budgeted_output_store with(source_view:=source_view)(candidate_view:=candidate_view)
   (source_args:=source_args)(candidate_args:=candidate_args)(original:=source_value)(selected:=candidate_value);try eassumption.
 - rewrite Budget;apply original_half_dot_local_budget_nonnegative.
 - destruct Relation as[Exact|[reference[actual[norm[Reference[Actual[Norm[Finite Bound]]]]]]]].
   + left;exact Exact.
   + right;exists reference,actual;split;[exact Reference|]. split;[exact Actual|].
     rewrite Budget;unfold original_half_dot_local_budget;rewrite Observer,Norm,Finite.
     assert(Nonnegative:0<=norm).
     { unfold source_half_dot_norm in Norm.
       destruct(source_half_dot_terms samples)as[terms|]eqn:Terms;[|discriminate].
       inversion Norm;subst norm;apply half_dot_term_norm_nonnegative. }
     rewrite Z.max_r by exact Nonnegative;exact Bound.
Qed.
