(** Construct each member's typed static arguments from its original setup.
    Source execution supplies every captured value and its binding order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix fusion.FusedSourceDecode fusion.FusedSourceCompletion execution.StructuredInstructionChain.
From Kcert.Analyses Require Import fusion.FusedSetupExports fusion.FusedPhaseProgram.
Import ListNotations.
Theorem checked_member_static_arguments_from_source:forall bound truth instruction(checked:checked_fusion_member bound truth instruction)
 fuel iw cfg context parent memory final,
 check_execution_context iw context=Returned tt->lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->
 forallb pure_prefix_instruction(fusion_member_setup(checked_fusion_member_source _ _ _ checked))=true->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction parent memory=Returned(parent,final)->
 let member:=checked_fusion_member_source _ _ _ checked in
 exists loop_fuel local loop_env values,
 bind_runtime_values parent(fusion_member_capture_ids member)values=Returned local/\
 runtime_arguments_check iw(fusion_member_capture_types member)values=true/\
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
 (fusion_member_loop member)local memory=Returned(loop_env,memory)/\
 eval_region_in_context loop_fuel iw cfg context YieldExit[](fusion_member_suffix member)loop_env memory=Returned([],final).
Proof.
 intros bound truth instruction checked fuel iw cfg context parent memory final Context Truth Pure Execute.
 destruct(checked_member_source_evaluations bound truth instruction checked fuel iw cfg context parent memory final Context Truth Execute)
 as[outer_fuel[inner_fuel[loop_fuel[outer[inner[loop_env[Outer[Inner[Loop Suffix]]]]]]]]].
 set(budget:=Nat.max outer_fuel inner_fuel).
 assert(Combined:completed_instruction_chain budget iw cfg context
 (fusion_member_setup(checked_fusion_member_source _ _ _ checked))parent memory inner memory).
 { unfold fusion_member_setup;eapply completed_instruction_chain_append.
   - eapply completed_instruction_chain_more_fuel;[exact Outer|unfold budget;lia].
   - eapply completed_instruction_chain_more_fuel;[exact Inner|unfold budget;lia]. }
 destruct(completed_fusion_setup_captures _ _ _ _ _ _ _ _ _ Pure Combined)as[_[values[Bind Types]]].
 exists loop_fuel,inner,loop_env,values;repeat split;assumption.
Qed.
