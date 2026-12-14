(** * Shared checked quotient and remainder dispatch for serial and mapped indices. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.IndexQuotientAdmission admission.IndexRemainderAdmission.
Import ListNotations.
Definition generated_index_division_rule iw facts instruction :=
  match generated_index_quotient_rule iw facts instruction with
  | Some result=>Some result
  | None=>generated_index_remainder_rule iw facts instruction end.
Theorem generated_index_division_rule_total : forall iw cfg context fuel run base facts env memory instruction result fact next,
  check_execution_context iw context=Returned tt ->
  generated_index_division_rule iw facts instruction=Some (result,fact) ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  admission_bind facts result fact=Some next ->
  exists local,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
    admission_environment_models iw cfg (execution_access_context context) base next local.
Proof.
  intros iw cfg context fuel run base facts env memory instruction result fact next Hcontext Hrule Henv Hbind.
  unfold generated_index_division_rule in Hrule.
  destruct (generated_index_quotient_rule iw facts instruction) as [[id derived]|] eqn:E.
  - inversion Hrule;subst;eapply generated_index_quotient_rule_total;eassumption.
  - eapply generated_index_remainder_rule_total;eassumption.
Qed.

