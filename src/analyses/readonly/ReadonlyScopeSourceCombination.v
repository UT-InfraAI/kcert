(** Two complete source scopes supply the dynamic premises of scope combination. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment vector.VectorScalarRenaming execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import memory.RenamedReadonlyChains memory.RenamedReadonlyCaptures memory.RenamedReadonlyScopeBody readonly.ReadonlyScopeSource readonly.ReadonlyScopeChecks.
Import ListNotations.
Theorem renamed_common_scope_from_completed_sources:
 forall bound fresh condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first second first_mapped second_mapped left_fuel right_fuel iw cfg context
 parent memory left_outputs right_outputs left_types right_types left_values right_values first_memory second_memory,
 let left_locals:=left_arguments++runtime_prefix_result_ids first in
 let right_locals:=right_arguments++runtime_prefix_result_ids second in
 let left:=vector_lane_rename bound fresh 0 left_locals in
 let right:=vector_lane_rename bound fresh 1 right_locals in
 check_execution_context iw context=Returned tt->
 lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 (bound<=fresh)%nat->fresh_above_bound fresh parent->
 identities_below bound left_arguments->identities_below bound right_arguments->
 identities_below bound left_outputs->identities_below bound right_outputs->
 Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped->
 Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped->
 eval_region_in_context left_fuel iw cfg context YieldExit left_types
 (captured_readonly_chain condition left_arguments left_input_types left_operands first left_outputs)parent memory=Returned(left_values,first_memory)->
 eval_region_in_context right_fuel iw cfg context YieldExit right_types
 (captured_readonly_chain condition right_arguments right_input_types right_operands second right_outputs)parent memory=Returned(right_values,second_memory)->
 first_memory=memory/\second_memory=memory/\
 eval_region_in_context(2+length(interleave_primitive_chains first_mapped second_mapped))iw cfg context YieldExit(left_types++right_types)
 (renamed_common_scope condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs)parent memory=Returned(left_values++right_values,memory).
Proof.
 intros bound fresh condition left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first second first_mapped second_mapped left_fuel right_fuel iw cfg context
 parent memory left_outputs right_outputs left_types right_types left_values right_values first_memory second_memory
 left_locals right_locals left right Context Truth Fresh Empty LeftArgs RightArgs LeftOutputs RightOutputs LeftChecked RightChecked LeftRun RightRun.
 destruct(completed_captured_readonly_chain_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Truth
 (checked_renamed_chain_readonly _ _ _ _ _ LeftChecked)LeftRun)
 as[left_static[left_local[first_final[first_budget[FirstMemory[LeftLookup[LeftInputTypes[LeftBind[LeftChain[LeftValues[LeftTypes LeftAbsent]]]]]]]]]]].
 destruct(completed_captured_readonly_chain_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Truth
 (checked_renamed_chain_readonly _ _ _ _ _ RightChecked)RightRun)
 as[right_static[right_local[second_final[second_budget[SecondMemory[RightLookup[RightInputTypes[RightBind[RightChain[RightValues[RightTypes RightAbsent]]]]]]]]]]].
 split;[exact FirstMemory|split;[exact SecondMemory|]].
 eapply renamed_common_scope_complete with(first:=first)(second:=second)(left_static:=left_static)(right_static:=right_static)
 (left_local:=left_local)(right_local:=right_local)(first_final:=first_final)(second_final:=second_final)
 (left_fuel:=first_budget)(right_fuel:=second_budget)(first_memory:=memory)(second_memory:=memory);try eassumption.
 - intros id Member;apply in_or_app;left;exact Member.
 - intros id Member;apply in_or_app;left;exact Member.
Qed.
