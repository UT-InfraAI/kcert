(** Lift source-derived scope combination through ordinary carried loops. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.RuntimeResultReadFrames execution.StructuredBindingFrame readonly.ReadonlyPrefixReadSetTransport vector.VectorScalarRenaming execution.ScopedPairedRegion execution.ScopedRegionApplication execution.ScopedReadonlyLoopFusion execution.StructuredFuelMonotonicity execution.TerminalValueLoopExecution memory.RenamedReadonlyChains memory.RenamedReadonlyCaptures memory.RenamedReadonlyScopeBody.
From Kcert.Analyses Require Import readonly.ReadonlyScopeSequentialCombination.
Import ListNotations.
Theorem fresh_above_after_bound_arguments:forall fresh arguments values parent local,
 identities_below fresh arguments->fresh_above_bound fresh parent->
 bind_runtime_values parent arguments values=Returned local->fresh_above_bound fresh local.
Proof.
 intros fresh arguments values parent local Bounds Empty Bind id Above.
 rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind id).
 - apply Empty;exact Above.
 - intros Member;apply Forall_forall with(x:=id)in Bounds;[lia|exact Member].
Qed.
Section Loop.
Variable bound fresh condition:nat.
Variable left_arguments right_arguments left_operands right_operands left_results right_results left_outputs right_outputs left_fallback right_fallback:list nat.
Variable left_input_types right_input_types left_types right_types:list runtime_type.
Variable first second first_mapped second_mapped:list structured_instruction.
Let left:=vector_lane_rename bound fresh 0(left_arguments++runtime_prefix_result_ids first).
Let right:=vector_lane_rename bound fresh 1(right_arguments++runtime_prefix_result_ids second).
Definition scope_reference_body:=scoped_paired_region condition
 left_arguments left_input_types left_operands left_results left_types
 (fold_right RegionDo(RegionEnd YieldExit left_outputs)first)left_fallback
 right_arguments right_input_types right_operands right_results right_types
 (fold_right RegionDo(RegionEnd YieldExit right_outputs)second)right_fallback.
Definition scope_combined_body:=renamed_common_scope condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs.
Let types:=left_types++right_types.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Hypothesis Fresh:(bound<=fresh)%nat.
Hypothesis LeftArgs:identities_below bound left_arguments.
Hypothesis RightArgs:identities_below bound right_arguments.
Hypothesis LeftOutputs:identities_below bound left_outputs.
Hypothesis RightOutputs:identities_below bound right_outputs.
Hypothesis LeftResults:Forall(fun id=>(bound<=id)%nat)left_results.
Hypothesis Separate:forall id,In id right_operands->~In id left_results.
Hypothesis RightBound:bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit right_outputs)second)=true.
Hypothesis LeftChecked:Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped.
Hypothesis RightChecked:Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped.
Theorem combined_scope_loop_evaluation:
 forall source_fuel target_fuel parent induction arguments lower upper step values memory out final,
 (source_fuel<=target_fuel)%nat->(2+length(interleave_primitive_chains first_mapped second_mapped)<=target_fuel)%nat->
 fresh_above_bound fresh parent->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 identities_below fresh(induction::arguments)->
 eval_runtime_for source_fuel iw types(ordinary_terminal_loop_body source_fuel iw cfg context parent induction arguments types scope_reference_body)
 lower upper step values memory=Returned(out,final)->
 eval_runtime_for target_fuel iw types(ordinary_terminal_loop_body target_fuel iw cfg context parent induction arguments types scope_combined_body)
 lower upper step values memory=Returned(out,final).
Proof.
 intros source_fuel target_fuel parent induction arguments lower upper step values memory out final Fuel Budget Empty Truth Args Execute.
 eapply typed_for_evaluation_checked_transport;[exact Fuel| |exact Execute].
 intros iv carried state next written Types Run.
 unfold ordinary_terminal_loop_body in Run|-*.
 destruct(bind_runtime_values parent(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
 as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run|-*;try discriminate.
 assert(LocalEmpty:fresh_above_bound fresh local).
 { eapply fresh_above_after_bound_arguments;eassumption. }
 assert(LocalTruth:lookup_scalar local condition=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in Truth|-*;destruct(parent condition)as[binding|]eqn:Known;[|discriminate].
   rewrite(bind_runtime_values_preserves_existing _ _ _ _ Bind _ _ Known);exact Truth. }
 assert(Common:written=state/\eval_region_in_context(2+length(interleave_primitive_chains first_mapped second_mapped))iw cfg context
 YieldExit types scope_combined_body local state=Returned(next,written)).
 { unfold scope_combined_body,scope_reference_body in *.
   eapply renamed_common_scope_from_sequential_source;try eassumption. }
 eapply region_complete_more_fuel;[exact Budget|exact(proj2 Common)].
Qed.
Theorem combined_scope_actual_for_instruction:
 forall source_fuel target_fuel parent induction arguments lower upper step initial results memory local final,
 (source_fuel<=target_fuel)%nat->(2+length(interleave_primitive_chains first_mapped second_mapped)<=target_fuel)%nat->
 fresh_above_bound fresh parent->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 identities_below fresh(induction::arguments)->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results types scope_reference_body)parent memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results types scope_combined_body)parent memory=Returned(local,final).
Proof.
 intros source_fuel target_fuel parent induction arguments lower upper step initial results memory local final
 Fuel Budget Empty Truth Args Execute.
 unfold eval_instruction_in_context in Execute|-*;rewrite Context in Execute|-*;cbn[bind_execution]in Execute|-*.
 destruct(lookup_scalar parent lower)as[lower_value|reason| |reason|reason]eqn:Lower;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalar parent upper)as[upper_value|reason| |reason|reason]eqn:Upper;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_scalar parent step)as[step_value|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(lookup_bindings parent initial)as[values|reason| |reason|reason]eqn:Initial;cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
 unfold bind_instruction_results in Execute|-*.
 change(bind_execution(eval_runtime_for source_fuel iw types
 (ordinary_terminal_loop_body source_fuel iw cfg context parent induction arguments types scope_reference_body)
 lower_value upper_value step_value values memory)
 (fun '(output,state)=>bind_execution(bind_runtime_values parent results output)(fun after=>Returned(after,state)))=Returned(local,final))in Execute.
 change(bind_execution(eval_runtime_for target_fuel iw types
 (ordinary_terminal_loop_body target_fuel iw cfg context parent induction arguments types scope_combined_body)
 lower_value upper_value step_value values memory)
 (fun '(output,state)=>bind_execution(bind_runtime_values parent results output)(fun after=>Returned(after,state)))=Returned(local,final)).
 destruct(eval_runtime_for source_fuel iw types
 (ordinary_terminal_loop_body source_fuel iw cfg context parent induction arguments types scope_reference_body)
 lower_value upper_value step_value values memory)as[[output state]|reason| |reason|reason]eqn:Run;
 cbn[bind_execution]in Execute;try discriminate.
 rewrite(combined_scope_loop_evaluation _ _ _ _ _ _ _ _ _ _ _ _ Fuel Budget Empty Truth Args Run).
 exact Execute.
Qed.
End Loop.
