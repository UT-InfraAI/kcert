(** * Source bindings remain inside a checked identity bound.
    This rule preserves absent generated identities through source prefixes
    and loop entry. Local control-region bindings do not escape to the parent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep KernelArguments.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured.
Import ListNotations.
Definition environment_absent_above bound (env:runtime_environment) := forall id,(bound<=id)%nat -> env id=None.
Theorem bounded_runtime_values_frames_above : forall ids bound env values next,
  identities_below bound ids -> bind_runtime_values env ids values=Returned next ->
  forall id,(bound<=id)%nat -> next id=env id.
Proof.
  intros ids bound env values next Hids E id Hid;eapply bind_runtime_values_frame;[exact E|].
  intros Hin;apply Forall_forall with (x:=id) in Hids;[lia|exact Hin].
Qed.
Theorem bounded_runtime_values_absent_above : forall ids bound env values next,
  identities_below bound ids -> environment_absent_above bound env -> bind_runtime_values env ids values=Returned next ->
  environment_absent_above bound next.
Proof. intros ids bound env values next Hids Henv E id Hid;rewrite (bounded_runtime_values_frames_above _ _ _ _ _ Hids E _ Hid);apply Henv;exact Hid. Qed.
Lemma bounded_binding_result_frames_above : forall bound env result outcome memory local final,
  (result<bound)%nat -> bind_binding_result env result outcome memory=Returned (local,final) ->
  forall id,(bound<=id)%nat -> local id=env id.
Proof.
  intros bound env result outcome memory local final Hr E id Hid;unfold bind_binding_result in E.
  destruct outcome as [value|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_fresh env result value) as [next|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;eapply bind_fresh_frame;[exact Ebind|lia].
Qed.
Lemma bounded_instruction_results_frames_above : forall ids bound env outcome local final,
  identities_below bound ids -> bind_instruction_results env ids outcome=Returned (local,final) ->
  forall id,(bound<=id)%nat -> local id=env id.
Proof.
  intros ids bound env outcome local final Hids E id Hid;unfold bind_instruction_results in E.
  destruct outcome as [[values memory]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (bind_runtime_values env ids values) as [next|reason| |reason|reason] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;eapply bounded_runtime_values_frames_above;eassumption.
Qed.
Theorem bounded_instruction_frames_above : forall instruction bound iw cfg context fuel run env memory local final,
  bounded_structured_instruction bound instruction ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  forall id,(bound<=id)%nat -> local id=env id.
Proof.
  intros instruction bound iw cfg context fuel run env memory local final Hbounds E id Hid.
  destruct instruction;unfold bounded_structured_instruction,identities_below in Hbounds;
    cbn [structured_instruction_identities] in Hbounds;
    repeat rewrite Forall_app in Hbounds;
    repeat match goal with
      | H:_ /\ _ |- _=>destruct H
      | H:Forall _ (_++_) |- _=>apply Forall_app in H as [? ?]
      | H:Forall _ (_::_) |- _=>inversion H;clear H;subst
    end;
    unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  all:try solve [eapply bounded_binding_result_frames_above with (bound:=bound) (result:=result);eassumption].
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context [bind_execution ?outcome _]=>
      lazymatch outcome with
      | bind_fresh _ _ _=>fail
      | bind_runtime_values _ _ _=>fail
      | _=>let payload:=fresh "payload" in let reason:=fresh "reason" in let equation:=fresh "Epart" in
        destruct outcome as [payload|reason| |reason|reason] eqn:equation;cbn [bind_execution] in E;try discriminate
      end end.
  all:try solve [eapply bounded_instruction_results_frames_above with (bound:=bound) (ids:=results);eassumption].
  all:try solve [destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));
    [eapply bounded_instruction_results_frames_above with (bound:=bound) (ids:=results);eassumption|discriminate]].
  all:try solve [inversion E;reflexivity].
  all:try solve [match type of E with
    | context [bind_fresh ?parent ?result ?value]=>
      destruct (bind_fresh parent result value) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E;try discriminate;inversion E;subst;eapply bind_fresh_frame;[exact Ebind|lia]
    end].
Qed.
Theorem bounded_instruction_absent_above : forall instruction bound iw cfg context fuel run env memory local final,
  bounded_structured_instruction bound instruction -> environment_absent_above bound env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  environment_absent_above bound local.
Proof.
  intros instruction bound iw cfg context fuel run env memory local final Hbounds Henv E id Hid.
  rewrite (bounded_instruction_frames_above _ _ _ _ _ _ _ _ _ _ _ Hbounds E _ Hid);apply Henv;exact Hid.
Qed.
Theorem bounded_arguments_absent_above : forall bound parameters values arguments,
  identities_below bound (map fst parameters) -> attach_arguments parameters values=Returned arguments ->
  environment_absent_above bound (argument_environment arguments).
Proof.
  intros bound parameters values arguments Hbounds E id Hid.
  apply lookup_argument_absent.
  destruct (attach_arguments_exact _ _ _ E) as [Hsignature _].
  assert (Hids:argument_ids arguments=map fst parameters).
  { unfold argument_ids;rewrite <-Hsignature;unfold argument_signature;rewrite map_map;reflexivity. }
  rewrite Hids;intros Hin;apply Forall_forall with (x:=id) in Hbounds;[lia|exact Hin].
Qed.
