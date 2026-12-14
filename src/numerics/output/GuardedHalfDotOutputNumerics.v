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

From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
From Kcert.Domains.halfdot Require Import ReachedGuardedDotConstructorCoupling.
From Kcert.Numerics.output Require Import ReachedGuardedHalfDotOutputNumerics.

Theorem actual_complete_guarded_dot_output:forall shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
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
 guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context source_parent candidate_first source_memory candidate_memory->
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
 intros shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
 source_parent source_after source_truncated candidate_first source_memory candidate_memory candidate_values candidate_final upper
 Described Checked Left Right Lower Step Seed Bounds Small Agree Coupling.
 (* Coupling at every index restricts to the reached loop range. *)
 exact(actual_complete_reached_guarded_dot_output shape guard ids result source_fuel truncate_fuel candidate_fuel iw cfg context
 source_parent source_after source_truncated candidate_first source_memory candidate_memory candidate_values candidate_final upper
 Described Checked Left Right Lower Step Seed Bounds Small Agree
 (unrestricted_guarded_constructor_reached shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory upper Coupling)).
Qed.
