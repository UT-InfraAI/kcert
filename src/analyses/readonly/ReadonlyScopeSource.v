(** Read exact captures and local freshness from completed readonly scopes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.ScopedRegionApplication prefix.PrefixExecution fusion.FusedSourceCompletion execution.StructuredInstructionChain execution.RuntimeResultReadFrames readonly.ReadonlyRegion.
From Kcert.Analyses Require Import memory.CompletedReadonlyFreshness.
Import ListNotations.
Theorem completed_value_alias_captures:forall fuel iw cfg context condition arguments types operands parent memory local final,
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (scoped_value_alias condition arguments types operands)parent memory=Returned(local,final)->
 exists values,final=memory/\lookup_bindings parent operands=Returned values/\
 runtime_arguments_check iw types values=true/\bind_runtime_values parent arguments values=Returned local.
Proof.
 intros fuel iw cfg context condition arguments types operands parent memory local final Context Truth Execute.
 unfold scoped_value_alias,eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 rewrite Truth in Execute;cbn[bind_execution]in Execute.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute;
 rewrite scoped_true_scalar_check in Execute;cbn[bind_execution]in Execute.
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Execute;rewrite Context in Execute;cbn[bind_execution exit_eqb]in Execute;[discriminate|].
 destruct(lookup_bindings parent operands)as[values|reason| |reason|reason]eqn:Lookup;
 cbn[check_runtime_region_result check_typed_region_result bind_execution]in Execute;try discriminate.
 destruct(runtime_arguments_check iw types values)eqn:Types;cbn[bind_execution]in Execute;try discriminate.
 cbn[Z.eqb check_typed_region_result bind_execution]in Execute;rewrite Types in Execute;cbn[bind_execution]in Execute.
 destruct(bind_runtime_values parent arguments values)as[after|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;exists values;repeat split;assumption||reflexivity.
Qed.
Definition captured_readonly_chain condition arguments input_types operands instructions outputs:=
 RegionDo(scoped_value_alias condition arguments input_types operands)
 (fold_right RegionDo(RegionEnd YieldExit outputs)instructions).
Theorem completed_captured_readonly_chain_source:
 forall fuel iw cfg context condition arguments input_types operands instructions outputs output_types parent memory values final,
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 forallb readonly_primitiveb instructions=true->
 eval_region_in_context fuel iw cfg context YieldExit output_types
 (captured_readonly_chain condition arguments input_types operands instructions outputs)parent memory=Returned(values,final)->
 exists static local after chain_fuel,
 final=memory/\lookup_bindings parent operands=Returned static/\runtime_arguments_check iw input_types static=true/\
 bind_runtime_values parent arguments static=Returned local/\
 completed_instruction_chain chain_fuel iw cfg context instructions local memory after memory/\
 lookup_bindings after outputs=Returned values/\runtime_arguments_check iw output_types values=true/\
 (forall id,In id(arguments++runtime_prefix_result_ids instructions)->parent id=None).
Proof.
 intros fuel iw cfg context condition arguments input_types operands instructions outputs output_types parent memory values final Context Truth Read Execute.
 unfold captured_readonly_chain in Execute.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)
 as[body_fuel[local[state[Alias Body]]]].
 destruct(completed_value_alias_captures _ _ _ _ _ _ _ _ _ _ _ _ Context Truth Alias)
 as[static[Same[Lookup[Types Bind]]]];subst state.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body)
 as[remaining[after[written[Prefix End]]]].
 assert(Same:written=memory)by(eapply readonly_prefix_memory;eassumption);subst written.
 destruct remaining as[|remaining];cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution exit_eqb]in End;[discriminate|].
 destruct(lookup_bindings after outputs)as[actual|reason| |reason|reason]eqn:Outputs;
 cbn[check_runtime_region_result check_typed_region_result bind_execution]in End;try discriminate.
 destruct(runtime_arguments_check iw output_types actual)eqn:OutputTypes;cbn[bind_execution]in End;try discriminate.
 injection End as <- <-.
 pose proof(returned_prefix_completed_chain _ _ _ _ _ _ _ _ _ _ Prefix)as Chain.
 exists static,local,after,body_fuel;repeat split;try assumption;try reflexivity.
 eapply completed_captured_chain_initial_locals_absent;[exact Bind| |exact Chain].
 apply Forall_forall;intros instruction Member.
 apply forallb_forall with(x:=instruction)in Read;[|exact Member].
 destruct instruction;cbn[readonly_primitiveb]in Read;reflexivity||discriminate.
Qed.
