(** Finite evaluation covers every physical lane for a scalar capture program.
    Read-set and freshness transport connect those tests to actual GPU prefix
    executions. Kernel inputs and floating-point answers are never enumerated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyGlobalPrefixContext ReadonlyAllocationLocalTransport ReadonlyInputAllocationTransport.
From Kcert.Domains.halfdot Require Import GuardedHalfDotDistinctFuel.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
Import ListNotations.
Definition lane_program_context:=LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition lane_program_environment tid lane:runtime_environment:=fun id=>
 if Nat.eqb id tid then Some(ScalarBinding(Bits Index(Z.of_nat lane)))else None.
Definition scalar_capture_instructionb instruction:=match instruction with ScalarInstruction _ _ _=>true|_=>false end.
Definition lane_program_valueb target ty value(environment:runtime_environment):=
 match environment target with Some(ScalarBinding(Bits actual bits))=>scalar_type_eqb ty actual&&Z.eqb value bits|_=>false end.
Definition lane_program_checkb iw tid target ty formula count instructions:=
 readonly_prefix_checkb instructions&&forallb scalar_capture_instructionb instructions&&
 forallb(Nat.eqb tid)(readonly_prefix_required_ids instructions[target])&&
 forallb(fun lane=>match eval_pure_prefix iw lane_program_context instructions(lane_program_environment tid lane)with
 |Returned after=>lane_program_valueb target ty(lane_capture_value formula lane)after|_=>false end)(seq 0 count).
Record checked_lane_program iw tid target ty formula count instructions:={
 lane_program_checked:lane_program_checkb iw tid target ty formula count instructions=true
}.
Definition certify_lane_program iw tid target ty formula count instructions:
 option(checked_lane_program iw tid target ty formula count instructions).
Proof.
 destruct(lane_program_checkb iw tid target ty formula count instructions)eqn:Checked;
 [exact(Some{|lane_program_checked:=Checked|})|exact None].
Defined.
Lemma lane_program_valueb_sound:forall target ty value environment,
 lane_program_valueb target ty value environment=true->environment target=Some(ScalarBinding(Bits ty value)).
Proof.
 intros target ty value environment Checked;unfold lane_program_valueb in Checked.
 destruct(environment target)as[binding|]eqn:Known;[|discriminate].
 destruct binding as[scalar|view|floating|format view];try discriminate;destruct scalar as[actual bits|actual];try discriminate.
 apply Bool.andb_true_iff in Checked as[Ty Value];apply scalar_type_eqb_spec in Ty;apply Z.eqb_eq in Value;subst;reflexivity.
Qed.
Lemma scalar_capture_prefix_properties:forall instructions,
 forallb scalar_capture_instructionb instructions=true->
 forallb pure_prefix_instruction instructions=true/\forallb readonly_prefix_primitiveb instructions=true/\readonly_prefix_views instructions=[].
Proof.
 induction instructions as[|head tail IH];intros Checked;cbn;[auto|].
 apply Bool.andb_true_iff in Checked as[Head Tail];destruct(IH Tail)as[Pure[Readonly Views]].
 destruct head;cbn[scalar_capture_instructionb]in Head;try discriminate.
 change(forallb pure_prefix_instruction tail=true/\forallb readonly_prefix_primitiveb tail=true/\readonly_prefix_views tail=[]).
 exact(conj Pure(conj Readonly Views)).
Qed.
Lemma pure_prefix_instruction_prefix:forall instructions iw cfg context first after memory,
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction instructions=true->
 eval_pure_prefix iw context instructions first=Returned after->
 eval_instruction_prefix(S(length instructions))iw cfg context instructions first memory=Returned(1%nat,(after,memory)).
Proof.
 induction instructions as[|head tail IH];intros iw cfg context first after memory Context Pure Run.
 - cbn[eval_pure_prefix]in Run;injection Run as <-;reflexivity.
 - apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_pure_prefix]in Run.
   destruct(eval_pure_instruction iw context head first)as[local|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   cbn[length eval_instruction_prefix];rewrite Context;cbn[bind_execution].
   rewrite(pure_instruction_memory_independent iw cfg context(S(length tail))
     (eval_region_in_context(S(length tail))iw cfg context)head first memory Head),Step;cbn[bind_execution].
   eapply IH;[exact Context|exact Tail|exact Run].
Qed.
Theorem checked_lane_program_actual_value:forall iw tid target ty formula count instructions
 (checked:checked_lane_program iw tid target ty formula count instructions)lane cfg context environment memory fuel remaining after final,
 (lane<count)%nat->check_execution_context iw context=Returned tt->
 environment tid=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->prefix_results_fresh instructions environment->
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(after,final))->
 after target=Some(ScalarBinding(Bits ty(lane_capture_value formula lane)))/\final=memory.
Proof.
 intros iw tid target ty formula count instructions checked lane cfg context environment memory fuel remaining after final
 Lane Context Tid Fresh Actual.
 pose proof(lane_program_checked _ _ _ _ _ _ _ checked)as Checked.
 unfold lane_program_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[Readonly Scalar]Reads]Cases].
 destruct(scalar_capture_prefix_properties _ Scalar)as[Pure[Primitive Views]].
 apply forallb_forall with(x:=lane)in Cases;[|apply in_seq;lia].
 destruct(eval_pure_prefix iw lane_program_context instructions(lane_program_environment tid lane))
 as[minimal_after|reason| |reason|reason]eqn:Minimal;try discriminate.
 pose proof(lane_program_valueb_sound _ _ _ _ Cases)as Value.
 pose proof(pure_prefix_instruction_prefix instructions iw cfg lane_program_context(lane_program_environment tid lane)
 minimal_after(fun _=>None)eq_refl Pure Minimal)as Reference.
 assert(Agree:environments_agree_on(readonly_prefix_required_ids instructions[target])
   (lane_program_environment tid lane)environment).
 { intros id Included;apply forallb_forall with(x:=id)in Reads;[|exact Included].
   apply Nat.eqb_eq in Reads;subst id;unfold lane_program_environment;rewrite Nat.eqb_refl,Tid;reflexivity. }
 destruct(checked_readonly_allocations_cross_context_transport instructions(S(length instructions))iw cfg lane_program_context context
   (lane_program_environment tid lane)environment(fun _=>None)memory[target]1 minimal_after(fun _=>None)
   Readonly eq_refl Context
   ltac:(intros id binding view Member;rewrite Views in Member;contradiction)Agree Fresh
   ltac:(intros id binding view Member;rewrite Views in Member;contradiction)Reference)
 as[Frame[predicted[Predicted Observed]]].
 destruct(readonly_prefix_success_distinct_fuel instructions(S(length instructions))fuel iw cfg context environment memory
  1 predicted memory remaining after final Primitive Predicted Actual)as[Environment Memory].
 subst predicted final;split;[|reflexivity].
 rewrite <-(Observed target ltac:(cbn;auto));exact Value.
Qed.
