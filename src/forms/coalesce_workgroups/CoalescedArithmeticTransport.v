(** Unchanged scalar and floating arithmetic uses the same observed operands. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedIdentityTransport.
From Kcert.Analyses Require Import coalesce.CoalescedObservationBindings.
Import ListNotations.
Theorem coalesced_scalar_arithmetic_transport:forall iw first_context second_context observations result operation operands first second local,
 check_execution_context iw first_context=Returned tt->check_execution_context iw second_context=Returned tt->
 environments_agree_on observations first second->In result observations->
 (forall id,In id operands->In id observations)->
 eval_pure_instruction iw first_context(ScalarInstruction result operation operands)first=Returned local->
 exists after,eval_pure_instruction iw second_context(ScalarInstruction result operation operands)second=Returned after /\
 environments_agree_on observations local after.
Proof.
 intros iw first_context second_context observations result operation operands first second local First Second Agree Result Operands Execute.
 unfold eval_pure_instruction in Execute|-*;rewrite First in Execute;rewrite Second;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_lookup_scalars_transport _ _ _ _ Operands Agree).
 destruct(lookup_scalars first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_scalar iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 eapply coalesced_agree_bind_fresh;eassumption.
Qed.
Theorem coalesced_floating_arithmetic_transport:forall iw first_context second_context observations result operation operands first second local,
 check_execution_context iw first_context=Returned tt->check_execution_context iw second_context=Returned tt->
 environments_agree_on observations first second->In result observations->
 (forall id,In id operands->In id observations)->
 eval_pure_instruction iw first_context(FloatingInstruction result operation operands)first=Returned local->
 exists after,eval_pure_instruction iw second_context(FloatingInstruction result operation operands)second=Returned after /\
 environments_agree_on observations local after.
Proof.
 intros iw first_context second_context observations result operation operands first second local First Second Agree Result Operands Execute.
 unfold eval_pure_instruction in Execute|-*;rewrite First in Execute;rewrite Second;cbn[bind_execution]in Execute|-*.
 rewrite <-(coalesced_lookup_bindings_transport _ _ _ _ Operands Agree).
 destruct(lookup_bindings first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 destruct(eval_floating iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
 eapply coalesced_agree_bind_fresh;eassumption.
Qed.
