(** Adjacent pure/read movement retains the single memory access event. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import base.EnvironmentAgreement readonly.ReadonlyScheduling scheduling.ScheduledControl.
Import ListNotations.
Lemma scheduled_ordinary_access:forall iw cfg context first second following next expected types env other rest later memory,
 scheduled_instructions first second->environments_agree env other->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo first following)env rest)memory=
 thread_access iw cfg context(ThreadRunning expected types(RegionDo second next)other later)memory.
Proof.
 intros iw cfg context first second following next expected types env other rest later memory Instructions Agree.
 inversion Instructions;subst;try reflexivity;destruct second;try reflexivity;cbn[thread_access].
 - rewrite(agree_lookup_view _ _ _ Agree),(agree_lookup_scalars _ _ _ Agree);reflexivity.
 - rewrite(agree_lookup_view _ _ _ Agree),(agree_lookup_binding _ _ _ Agree),(agree_lookup_scalars _ _ _ Agree);reflexivity.
Qed.
Lemma scheduled_readonly_access:forall iw cfg context instruction id operands env other memory expected types first_tail second_tail first_rest second_rest,
 readonly_signature instruction=Some(id,operands)->environments_agree_on operands env other->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo instruction first_tail)env first_rest)memory=
 thread_access iw cfg context(ThreadRunning expected types(RegionDo instruction second_tail)other second_rest)memory.
Proof.
 intros iw cfg context instruction id operands env other memory expected types first_tail second_tail first_rest second_rest Signature Agree.
 destruct instruction;cbn[readonly_signature]in Signature;try discriminate;try reflexivity.
 injection Signature as <- <-;cbn[thread_access].
 assert(View:lookup_runtime_view env view=lookup_runtime_view other view).
 { unfold lookup_runtime_view;rewrite(Agree view ltac:(left;reflexivity));reflexivity. }
 rewrite View,(agree_on_scalars indices env other ltac:(intros name Member;apply Agree;right;exact Member));reflexivity.
Qed.
Lemma scheduled_crossing_operand_frame:forall iw cfg context first second env memory local final,
 readonly_independence_check first second=true->
 eval_instruction_in_context iw cfg context 0 no_nested_runner first env memory=Returned(local,final)->
 exists id operands,readonly_signature second=Some(id,operands)/\environments_agree_on operands env local.
Proof.
 intros iw cfg context first second env memory local final Check Execute.
 unfold readonly_independence_check in Check;destruct(readonly_signature first)as[[first_id inputs]|]eqn:First;[|discriminate].
 destruct(readonly_signature second)as[[second_id operands]|]eqn:Second;[|discriminate].
 repeat rewrite andb_true_iff in Check;destruct Check as[[_ Absent] _];apply checked_absent_operand in Absent.
 rewrite(readonly_instruction_equation _ _ _ _ _ _ _ _ _ _ First)in Execute;unfold bind_binding_result in Execute.
 destruct(eval_readonly_value _ _ _ _ _ _)as[value|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh _ _ _)as[actual|r| |r|r]eqn:Bind;cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst.
 exists second_id,operands;split;[reflexivity|];eapply binding_preserves_other_operands;eassumption.
Qed.
Theorem scheduled_crossing_access:forall iw cfg context first second env other memory local final expected types first_tail second_tail first_rest second_rest,
 readonly_independence_check first second=true->environments_agree env other->
 eval_instruction_in_context iw cfg context 0 no_nested_runner first env memory=Returned(local,final)->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo second first_tail)local first_rest)memory=
 thread_access iw cfg context(ThreadRunning expected types(RegionDo second second_tail)other second_rest)memory.
Proof.
 intros iw cfg context first second env other memory local final expected types first_tail second_tail first_rest second_rest Check Agree Execute.
 destruct(scheduled_crossing_operand_frame _ _ _ _ _ _ _ _ _ Check Execute)as[id[operands[Signature Frame]]].
 eapply scheduled_readonly_access;[exact Signature|];intros name Member;rewrite <-(Frame name Member);apply Agree.
Qed.
