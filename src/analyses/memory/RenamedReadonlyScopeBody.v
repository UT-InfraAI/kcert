(** Construct a typed common scope from actual source captures and two chains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment vector.VectorScalarRenaming execution.StructuredInstructionChain execution.ScopedRegionApplication execution.ScopedPairedRegion.
From Kcert.Analyses Require Import memory.RenamedReadonlyChains memory.RenamedReadonlyCaptures.
Import ListNotations.
Definition renamed_common_scope condition (left right:nat->nat) left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs:=
 RegionDo(scoped_value_alias condition(map left left_arguments++map right right_arguments)
 (left_input_types++right_input_types)(left_operands++right_operands))
 (fold_right RegionDo(RegionEnd YieldExit(map left left_outputs++map right right_outputs))
 (interleave_primitive_chains first_mapped second_mapped)).
Theorem renamed_common_scope_complete:
 forall bound fresh left_locals right_locals left_arguments right_arguments left_static right_static
 parent left_local right_local condition left_input_types right_input_types left_operands right_operands
 first second first_mapped second_mapped left_fuel right_fuel iw cfg context memory
 first_final first_memory second_final second_memory left_outputs right_outputs left_types right_types left_values right_values,
 let left:=vector_lane_rename bound fresh 0 left_locals in
 let right:=vector_lane_rename bound fresh 1 right_locals in
 check_execution_context iw context=Returned tt->
 lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 (bound<=fresh)%nat->fresh_above_bound fresh parent->
 (forall id,In id left_locals->parent id=None)->(forall id,In id right_locals->parent id=None)->
 identities_below bound left_arguments->identities_below bound right_arguments->
 (forall id,In id left_arguments->In id left_locals)->(forall id,In id right_arguments->In id right_locals)->
 bind_runtime_values parent left_arguments left_static=Returned left_local->
 bind_runtime_values parent right_arguments right_static=Returned right_local->
 lookup_bindings parent left_operands=Returned left_static->lookup_bindings parent right_operands=Returned right_static->
 runtime_arguments_check iw left_input_types left_static=true->runtime_arguments_check iw right_input_types right_static=true->
 Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped->
 Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped->
 completed_instruction_chain left_fuel iw cfg context first left_local memory first_final first_memory->
 completed_instruction_chain right_fuel iw cfg context second right_local memory second_final second_memory->
 identities_below bound left_outputs->identities_below bound right_outputs->
 lookup_bindings first_final left_outputs=Returned left_values->lookup_bindings second_final right_outputs=Returned right_values->
 runtime_arguments_check iw left_types left_values=true->runtime_arguments_check iw right_types right_values=true->
 eval_region_in_context(2+length(interleave_primitive_chains first_mapped second_mapped))iw cfg context YieldExit(left_types++right_types)
 (renamed_common_scope condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs)parent memory=Returned(left_values++right_values,memory).
Proof.
 intros bound fresh left_locals right_locals left_arguments right_arguments left_static right_static
 parent left_local right_local condition left_input_types right_input_types left_operands right_operands
 first second first_mapped second_mapped left_fuel right_fuel iw cfg context memory
 first_final first_memory second_final second_memory left_outputs right_outputs left_types right_types left_values right_values left right
 Context Truth Fresh Empty LeftAbsent RightAbsent LeftArgs RightArgs LeftLocals RightLocals LeftBound RightBound
 LeftLookup RightLookup LeftInputTypes RightInputTypes LeftChecked RightChecked LeftRun RightRun LeftOutputs RightOutputs
 LeftValues RightValues LeftTypes RightTypes.
 destruct(paired_renamed_capture_bindings bound fresh left_locals right_locals left_arguments right_arguments left_static right_static
 parent left_local right_local Fresh Empty LeftAbsent RightAbsent LeftArgs RightArgs LeftLocals RightLocals LeftBound RightBound)
 as[after[Bind[LeftAgreement RightAgreement]]].
 assert(LeftInjective:vector_renaming_injective bound left)by(apply vector_lane_rename_injective;exact Fresh).
 assert(RightInjective:vector_renaming_injective bound right)by(apply vector_lane_rename_injective;exact Fresh).
 pose proof(renamed_readonly_interleaved_outputs first second bound left right iw cfg context left_fuel right_fuel
 first_mapped second_mapped left_local right_local after memory first_final first_memory second_final second_memory
 left_outputs right_outputs left_types right_types left_values right_values Context LeftInjective RightInjective
 LeftAgreement RightAgreement LeftChecked RightChecked LeftRun RightRun LeftOutputs RightOutputs LeftValues RightValues LeftTypes RightTypes)as Run.
 assert(Lookup:lookup_bindings parent(left_operands++right_operands)=Returned(left_static++right_static)).
 { eapply runtime_lookup_append;eassumption. }
 assert(Types:runtime_arguments_check iw(left_input_types++right_input_types)(left_static++right_static)=true).
 { eapply runtime_types_append;eassumption. }
 pose proof(scoped_value_alias_actual(length(interleave_primitive_chains first_mapped second_mapped))iw cfg context condition
 (map left left_arguments++map right right_arguments)(left_input_types++right_input_types)(left_operands++right_operands)
 parent memory(left_static++right_static)after Context Truth Lookup Types Bind)as Alias.
 unfold renamed_common_scope.
 change(bind_execution(check_execution_context iw context)(fun _=>bind_execution
 (eval_instruction_in_context iw cfg context(S(length(interleave_primitive_chains first_mapped second_mapped)))
 (eval_region_in_context(S(length(interleave_primitive_chains first_mapped second_mapped)))iw cfg context)
 (scoped_value_alias condition(map left left_arguments++map right right_arguments)
 (left_input_types++right_input_types)(left_operands++right_operands))parent memory)
 (fun '(local,state)=>eval_region_in_context(S(length(interleave_primitive_chains first_mapped second_mapped)))iw cfg context
 YieldExit(left_types++right_types)
 (fold_right RegionDo(RegionEnd YieldExit(map left left_outputs++map right right_outputs))
 (interleave_primitive_chains first_mapped second_mapped))local state))=Returned(left_values++right_values,memory)).
 rewrite Context;cbn[bind_execution];rewrite Alias;cbn[bind_execution];exact Run.
Qed.
