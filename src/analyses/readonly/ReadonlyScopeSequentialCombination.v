(** Complete sequential source scopes imply the actual common-scope execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment vector.VectorScalarRenaming execution.RuntimeResultReadFrames execution.StructuredBodyCorrespondence execution.ScopedPairedRegion memory.RenamedReadonlyChains memory.RenamedReadonlyCaptures memory.RenamedReadonlyScopeBody readonly.ReadonlyScopeChecks readonly.ReadonlyScopeSourceCombination.
From Kcert.Analyses Require Import readonly.ReadonlyScopeSequential.
Import ListNotations.
Theorem renamed_common_scope_from_sequential_source:
 forall fuel bound fresh condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands left_results right_results first second first_mapped second_mapped
 iw cfg context parent memory left_outputs right_outputs left_types right_types left_fallback right_fallback values final,
 let left_locals:=left_arguments++runtime_prefix_result_ids first in
 let right_locals:=right_arguments++runtime_prefix_result_ids second in
 let left:=vector_lane_rename bound fresh 0 left_locals in
 let right:=vector_lane_rename bound fresh 1 right_locals in
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 (bound<=fresh)%nat->fresh_above_bound fresh parent->
 identities_below bound left_arguments->identities_below bound right_arguments->
 identities_below bound left_outputs->identities_below bound right_outputs->
 Forall(fun id=>(bound<=id)%nat)left_results->
 (forall id,In id right_operands->~In id left_results)->
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit right_outputs)second)=true->
 Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped->
 Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped->
 eval_region_in_context fuel iw cfg context YieldExit(left_types++right_types)
 (scoped_paired_region condition
 left_arguments left_input_types left_operands left_results left_types
 (fold_right RegionDo(RegionEnd YieldExit left_outputs)first)left_fallback
 right_arguments right_input_types right_operands right_results right_types
 (fold_right RegionDo(RegionEnd YieldExit right_outputs)second)right_fallback)parent memory=Returned(values,final)->
 final=memory/\eval_region_in_context(2+length(interleave_primitive_chains first_mapped second_mapped))iw cfg context YieldExit(left_types++right_types)
 (renamed_common_scope condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs)parent memory=Returned(values,final).
Proof.
 intros fuel bound fresh condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands left_results right_results first second first_mapped second_mapped
 iw cfg context parent memory left_outputs right_outputs left_types right_types left_fallback right_fallback values final
 left_locals right_locals left right Context Truth Fresh Empty LeftArgs RightArgs LeftOutputs RightOutputs
 LeftResults Separate RightBound LeftChecked RightChecked Execute.
 destruct(completed_sequential_readonly_scopes fuel bound iw cfg context condition left_arguments right_arguments
 left_input_types right_input_types left_operands right_operands left_results right_results first second
 left_outputs right_outputs left_types right_types left_fallback right_fallback parent memory values final
 Context Truth(checked_renamed_chain_readonly _ _ _ _ _ LeftChecked)(checked_renamed_chain_readonly _ _ _ _ _ RightChecked)
 LeftResults Separate RightArgs RightBound Execute)
 as[left_values[right_values[left_fuel[right_fuel[Values[Memory[LeftRun RightRun]]]]]]].
 subst values final;split;[reflexivity|].
 exact(proj2(proj2(renamed_common_scope_from_completed_sources bound fresh condition left_arguments right_arguments
 left_input_types right_input_types left_operands right_operands first second first_mapped second_mapped
 left_fuel right_fuel iw cfg context parent memory left_outputs right_outputs left_types right_types
 left_values right_values memory memory Context Truth Fresh Empty LeftArgs RightArgs LeftOutputs RightOutputs
 LeftChecked RightChecked LeftRun RightRun))).
Qed.
