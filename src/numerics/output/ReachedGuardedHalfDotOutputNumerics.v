(** Actual execution extraction for the complete lazy half-dot output constructor. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeTypes
 RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame execution.IterationFootprints readonly.ReadonlyRegion halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.GuardedHalfDotLoopCoupling readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.numerics Require Import GuardedHalfDotMemoryNumerics.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.ir Require Import FloatingNumericalBudget.

From Kcert.Domains.halfdot Require Import GuardedHalfDotOutputExecution.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Domains.halfdot Require Import ReachedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import ReachedCanonicalHalfDotBody.
From Kcert.Domains.halfdot Require Import ReachedGuardedDotConstructorCoupling.

Theorem actual_complete_reached_guarded_dot_output:forall shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
 source_parent source_after source_truncated candidate_first source_memory candidate_memory candidate_values candidate_final upper,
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
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context source_parent candidate_first source_memory candidate_memory upper->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (guarded_half_dot_source_loop shape)source_parent source_memory=Returned(source_after,source_memory)->
 eval_instruction_in_context iw cfg context truncate_fuel(eval_region_in_context truncate_fuel iw cfg context)
 (FloatingInstruction result(FloatTruncate NearestEven)[guarded_loop_original_result shape])source_after source_memory=
 Returned(source_truncated,source_memory)->
 eval_region_in_context candidate_fuel iw cfg context YieldExit[FloatingType Binary16]
 (guarded_half_dot_output_region shape guard ids result(RegionEnd YieldExit[result]))candidate_first candidate_memory=
 Returned(candidate_values,candidate_final)->
 exists samples original selected,
 source_truncated result=Some original /\candidate_values=[selected] /\candidate_final=candidate_memory /\
 List.length samples=Z.to_nat upper /\
 collect_original_half_dot_operand_prefixes(Z.to_nat upper)(guarded_loop_form shape)source_fuel iw cfg context source_parent
 (guarded_loop_induction shape)(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))0 source_memory=Returned samples /\
 produce_original_half_dot_operand_context(guarded_loop_form shape)source_fuel iw cfg context source_parent
 (guarded_loop_induction shape)(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))0 upper source_memory=
 Returned(Z.to_nat upper,source_half_dot_norm samples,source_half_dot_finiteb samples) /\
 (exists boundary_fuel boundary_parent,
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_instructions shape guard ids result)candidate_first candidate_memory=
 Returned(boundary_fuel,(boundary_parent,candidate_memory)) /\boundary_parent result=Some selected /\
 (forall id value,candidate_first id=Some value->boundary_parent id=Some value)) /\
 (selected=original \/exists reference actual norm,
 original=FloatingBinding(FloatBits Binary16 reference) /\selected=FloatingBinding(FloatBits Binary16 actual) /\
 source_half_dot_norm samples=Some norm /\source_half_dot_finiteb samples=true /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16(Z.to_nat upper)norm)reference actual).
Proof.
 intros shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context source_parent source_after source_truncated
 candidate_first source_memory candidate_memory candidate_values candidate_final upper Described Checked LeftId RightId Lo Delta Zero Bounds Count Agree Facts SourceLoop SourceTruncate Candidate.
 destruct(readonly_prefix_checkb_sound _ Checked)as[Supported _].
 assert(Readonly:forallb readonly_primitiveb(half_dot_prefix(guarded_loop_form shape))=true).
 { apply forallb_forall;intros instruction Member;apply forallb_forall with(x:=instruction)in Supported;[|exact Member].
   destruct instruction;cbn in Supported|-*;try discriminate;reflexivity. }
 unfold guarded_half_dot_source_loop in SourceLoop.
 destruct(original_half_dot_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds Zero SourceLoop)as[source_values[SourceRun SourceBind]].
 destruct(bound_runtime_single_arity _ _ _ _ SourceBind)as[accumulator SourceValues];subst source_values.
 pose proof(bind_runtime_single_result _ _ _ _ SourceBind)as SourceResult.
 destruct(actual_floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ SourceTruncate)as(args&stored&Args&Truncated&Fresh&Stored&SourceMemory).
 floating_in_reduce_in Truncated.
 cbn[lookup_bindings]in Args;rewrite SourceResult in Args;cbn[bind_execution]in Args;inversion Args;subst args.
 destruct(actual_guarded_output_frame _ _ _ _ _ _ _ _ _ _ _ _ Readonly Candidate)as[frame _].
 destruct frame as[fast_fuel constants Prefix fast_parent Fast selection_fuel FastFuel selected_parent Selection Lookup Final PreserveFirst].
 destruct(guarded_output_actual_constants _ _ _ _ _ _ _ _ _ _ _ Prefix)as(Half&True&Negative&Positive&ConstantsMemory&PreserveConstants).
 assert(FirstLo:candidate_first(guarded_loop_lower shape)=Some(ScalarBinding(Bits Index 0)))by(rewrite <-(Agree (guarded_loop_lower shape) ltac:(cbn;auto));exact Lo).
 assert(FirstDelta:candidate_first(guarded_loop_step shape)=Some(ScalarBinding(Bits Index 1)))by(rewrite <-(Agree (guarded_loop_step shape) ltac:(cbn;auto));exact Delta).
 assert(FirstZero:candidate_first(guarded_loop_original_seed shape)=Some source_half_dot_zero)by(rewrite <-(Agree (guarded_loop_original_seed shape) ltac:(cbn;auto));exact Zero).
 assert(ConstantsAgree:environments_agree_on[guarded_loop_lower shape;guarded_loop_upper shape;guarded_loop_step shape]source_parent constants).
 { intros id Member;specialize(Agree id ltac:(cbn in *;tauto)).
   destruct(source_parent id)as[value|]eqn:Known.
   - specialize(PreserveConstants id value ltac:(rewrite <-Agree;reflexivity));congruence.
   - destruct Member as[Same|[Same|[Same|Impossible]]];try contradiction;subst id.
     + rewrite Lo in Known;discriminate Known.
     + unfold original_half_dot_source_bounds in Bounds;cbn[lookup_scalars]in Bounds;
       rewrite Lo,Known in Bounds;cbn[bind_execution]in Bounds;discriminate Bounds.
     + rewrite Delta in Known;discriminate Known. }
 assert(ConstantsBounds:original_half_dot_source_bounds iw constants(guarded_loop_lower shape)(guarded_loop_upper shape)(guarded_loop_step shape)=Returned(0,upper))
 by(eapply original_bounds_agree;[exact ConstantsAgree|exact Bounds]).
 assert(FastInitial:lookup_bindings constants[guarded_output_half_zero ids;guarded_output_true ids]=
 Returned[guarded_dot_half_zero;guarded_dot_flag_binding true])by(cbn[lookup_bindings];rewrite Half,True;reflexivity).
 unfold guarded_half_dot_fast_loop in Fast.
 destruct(unit_for_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ConstantsBounds FastInitial Fast)as[fast_values[FastRun FastBind]].
 change(run_runtime_for fast_fuel iw[FloatingType Binary16;ScalarType(Integer W1)]
 (guarded_half_dot_loop_body fast_fuel iw cfg context constants(guarded_loop_induction shape)(guarded_loop_form shape)guard)
 0 upper 1[guarded_dot_half_zero;guarded_dot_flag_binding true]candidate_memory=Returned(fast_values,candidate_memory))in FastRun.
 assert(Pair:observed_half_dot_memory_on_range iw(half_dot_suffix(guarded_loop_form shape))
 (half_dot_source_loop_body source_fuel iw cfg context source_parent(guarded_loop_induction shape)
 (half_dot_carry(half_dot_suffix(guarded_loop_form shape)))(half_dot_form_region(guarded_loop_form shape)))
 (guarded_half_dot_loop_body fast_fuel iw cfg context constants(guarded_loop_induction shape)(guarded_loop_form shape)guard)
 (observe_half_dot_source_loop_body(guarded_loop_form shape)source_fuel iw cfg context source_parent(guarded_loop_induction shape)
 (half_dot_carry(half_dot_suffix(guarded_loop_form shape))))source_memory candidate_memory upper).
 { apply canonical_half_dot_observed_reached_body_pair;[exact Described|exact Checked|].
   intros index Range source_seed half_seed valid original candidate SourceBound CandidateBound.
   destruct(reached_constructor_fast_locals _ _ _ _ _ _ _ _ _ _ _ _ _ Facts fast_fuel constants Prefix
     index Range source_seed half_seed valid original candidate SourceBound CandidateBound)as[LocalAgree[LocalFresh[Raw[Headers Reads]]]].
   split;[split;[exact LocalAgree|split;[exact LocalFresh|split;[exact Raw|split]]]|split;[exact Headers|exact Reads]].
   - eapply bind_runtime_values_preserves_existing;[exact CandidateBound|exact Negative].
   - eapply bind_runtime_values_preserves_existing;[exact CandidateBound|exact Positive]. }
 destruct(paired_runtime_observed_half_dot_reached_loops source_fuel fast_fuel iw _ _ _ _ 0 upper source_half_dot_zero 0 true source_memory candidate_memory
 [accumulator]source_memory fast_values candidate_memory ltac:(lia) Pair SourceRun FastRun)as
 (samples&source_result&half_result&flag&SourceValues&SourceUnchanged&FastValues&FastUnchanged&SourceTrace&FastTrace&Indices&Observed).
 inversion SourceValues;subst source_result.
 subst fast_values.
 destruct(bind_runtime_pair_results _ _ _ _ _ _ FastBind)as[FastHalf FastValid].
 assert(FastLo:fast_parent(guarded_loop_lower shape)=Some(ScalarBinding(Bits Index 0)))
 by(eapply structured_instruction_preserves_existing;[exact Fast|eapply PreserveConstants;exact FirstLo]).
 assert(FastDelta:fast_parent(guarded_loop_step shape)=Some(ScalarBinding(Bits Index 1)))
 by(eapply structured_instruction_preserves_existing;[exact Fast|eapply PreserveConstants;exact FirstDelta]).
 destruct(actual_guarded_selection_branch _ _ _ _ _ _ _ _ _ _ _ _ _ FastLo FastDelta FastHalf FastValid Selection)as
 (branch_fuel&wrapper&selected&SelectionFuel&WrapperBind&WrapperCarry&Selected&SelectedResult&SelectedFast&PreserveFast).
 assert(Output:candidate_values=[selected]).
 { cbn[lookup_bindings]in Lookup;rewrite SelectedResult in Lookup;cbn[bind_execution]in Lookup;inversion Lookup;reflexivity. }
 pose proof(half_dot_coverage_count _ _ _ Indices)as Length;replace(upper-0)with upper in Length by lia.
 assert(PrefixSamples:collect_original_half_dot_operand_prefixes(Z.to_nat upper)(guarded_loop_form shape)source_fuel iw cfg context source_parent
 (guarded_loop_induction shape)(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))0 source_memory=Returned samples).
 { replace upper with(upper-0)at 1 by lia;eapply original_half_dot_prefixes_match_trace;[exact Described|exact LeftId|exact RightId|exact Observed]. }
 assert(ObservedContext:produce_original_half_dot_operand_context(guarded_loop_form shape)source_fuel iw cfg context source_parent
 (guarded_loop_induction shape)(half_dot_carry(half_dot_suffix(guarded_loop_form shape)))0 upper source_memory=
 Returned(Z.to_nat upper,source_half_dot_norm samples,source_half_dot_finiteb samples)).
 { unfold produce_original_half_dot_operand_context;replace(upper-0)with upper by lia;rewrite PrefixSamples;cbn[bind_execution].
   unfold source_half_dot_count;rewrite Length;reflexivity. }
 exists samples,stored,selected.
 split;[exact Stored|]. split;[exact Output|]. split;[exact Final|]. split;[exact Length|].
 split;[exact PrefixSamples|]. split;[exact ObservedContext|].
 split.
 { exists selection_fuel,selected_parent;split.
   - eapply actual_guarded_prefix_boundary;[exact Prefix|exact FastFuel|exact Fast|exact Selection].
   - split;[exact SelectedResult|exact PreserveFirst]. }
 destruct flag.
 - right;specialize(SelectedFast eq_refl);subst selected.
   destruct(guarded_half_dot_complete_stored_output _ _ _ _ _ _ _ (source_half_dot_zero_constant iw)
     SourceTrace FastTrace ltac:(rewrite Length;exact Count) Truncated)as
     (terms&reference&actual&source_units&candidate_units&Terms&TermsLength&Original&Actual&SourceUnits&CandidateUnits&SourceError&CandidateError&Bound).
   exists reference,actual,(half_dot_term_norm terms).
   split;[exact Original|]. split;[exact Actual|].
   assert(SourceTerms:source_half_dot_terms samples=Some terms)by(exact Terms).
   split;[unfold source_half_dot_norm;rewrite SourceTerms;reflexivity|].
   split;[unfold source_half_dot_finiteb;rewrite SourceTerms;reflexivity|].
   rewrite <-Length;exact Bound.
 - left.
   assert(WrapperBounds:original_half_dot_source_bounds iw wrapper(guarded_loop_lower shape)(guarded_loop_upper shape)(guarded_loop_step shape)=Returned(0,upper)).
   { eapply original_bounds_agree;[|exact ConstantsBounds].
     intros id Member;destruct(constants id)as[value|]eqn:Known.
     - specialize(PreserveFast id value (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Fast id value Known));congruence.
     - assert(SourceKnown:source_parent id=None)by(rewrite(ConstantsAgree id Member);exact Known).
       destruct Member as[Same|[Same|[Same|Impossible]]];try contradiction;subst id.
       + rewrite Lo in SourceKnown;discriminate SourceKnown.
       + unfold original_half_dot_source_bounds in Bounds;cbn[lookup_scalars]in Bounds;
         rewrite Lo,SourceKnown in Bounds;cbn[bind_execution]in Bounds;discriminate Bounds.
       + rewrite Delta in SourceKnown;discriminate SourceKnown. }
   assert(WrapperZero:wrapper(guarded_loop_original_seed shape)=Some source_half_dot_zero)
   by(eapply PreserveFast;eapply structured_instruction_preserves_existing;[exact Fast|eapply PreserveConstants;exact FirstZero]).
   destruct(actual_complete_guarded_fallback _ _ _ _ _ _ _ _ _ _ _ WrapperBounds WrapperZero Readonly Selected)as
     (repeated_fuel&repeated_accumulator&repeated_stored&BranchFuel&RepeatedRun&RepeatedTruncate&SelectedValues&RepeatedMemory).
   pose proof(canonical_original_reached_recompute_body_pair _ _ _ source_fuel repeated_fuel iw cfg context source_parent wrapper
     (guarded_loop_induction shape)source_memory candidate_memory upper Described Checked
     (reached_constructor_fallback_locals _ _ _ _ _ _ _ _ _ _ _ _ _ Facts fast_fuel constants fast_parent half_result wrapper Prefix Fast WrapperBind))as Recompute.
   destruct(paired_runtime_original_reached_recomputation source_fuel repeated_fuel iw _ _ 0 upper source_half_dot_zero source_memory candidate_memory
     [accumulator]source_memory[repeated_accumulator]candidate_memory ltac:(lia) Recompute SourceRun RepeatedRun)as[Same [_ _]].
   inversion Same;subst repeated_accumulator.
   assert(stored=repeated_stored)by(congruence);subst repeated_stored.
   inversion SelectedValues;reflexivity.
Qed.
