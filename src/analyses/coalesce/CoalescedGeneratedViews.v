(** Generated scalar addresses cannot introduce extra memref descriptors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import FixedViews LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints base.BoundedBindingDomain base.BoundedEnvironment prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import coalesce.CoalescedObservationBindings.
Import ListNotations.
Definition coalesced_generated_no_views base(environment:runtime_environment):=forall id binding,
 (base<=id)%nat->environment id=Some binding->binding_views(fun _=>False)binding.
Lemma coalesced_generated_views_initial:forall base environment,
 environment_absent_above base environment->coalesced_generated_no_views base environment.
Proof. intros base environment Absent id binding Bound Known;rewrite(Absent id Bound)in Known;discriminate. Qed.
Lemma coalesced_bind_generated_view_frame:forall base environment result value after,
 coalesced_generated_no_views base environment->binding_views(fun _=>False)value->
 bind_fresh environment result value=Returned after->coalesced_generated_no_views base after.
Proof.
 intros base environment result value after Original Scalar Bound id binding Above Known.
 destruct(Nat.eq_dec id result)as[Same|Different].
 - subst id;rewrite(bind_fresh_lookup _ _ _ _ Bound)in Known;inversion Known;subst binding;exact Scalar.
 - rewrite(bind_fresh_frame _ _ _ _ _ Bound Different)in Known;eapply Original;eassumption.
Qed.
Lemma coalesced_bind_original_view_frame:forall base environment result value after,
 (result<base)%nat->coalesced_generated_no_views base environment->
 bind_fresh environment result value=Returned after->coalesced_generated_no_views base after.
Proof.
 intros base environment result value after Below Original Bound id binding Above Known.
 rewrite(bind_fresh_frame environment result value after id Bound ltac:(lia))in Known;eapply Original;eassumption.
Qed.
Lemma coalesced_carried_view_frame:forall ids base environment values after,
 identities_below base ids->coalesced_generated_no_views base environment->
 bind_runtime_values environment ids values=Returned after->coalesced_generated_no_views base after.
Proof.
 intros ids base environment values after Below Original Bound id binding Above Known.
 rewrite(bounded_runtime_values_frames_above _ _ _ _ _ Below Bound _ Above)in Known;eapply Original;eassumption.
Qed.
Theorem coalesced_pure_generated_views:forall iw context instruction base environment after,
 pure_prefix_instruction instruction=true->coalesced_generated_no_views base environment->
 eval_pure_instruction iw context instruction environment=Returned after->coalesced_generated_no_views base after.
Proof.
 intros iw context instruction base environment after Pure Original Execute.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;
 unfold eval_pure_instruction in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 all:try(destruct context;[discriminate|]).
 all:repeat match type of Execute with
 |context[bind_execution ?outcome _]=>lazymatch outcome with
 |bind_fresh _ _ _=>fail
 |_=>let payload:=fresh "payload" in let reason:=fresh "reason" in let Equation:=fresh "Equation" in
 destruct outcome as[payload|reason| |reason|reason]eqn:Equation;cbn[bind_execution]in Execute;try discriminate end end.
 all:eapply coalesced_bind_generated_view_frame;[exact Original| |exact Execute];try exact I.
 first[eapply floating_result_views;eassumption
  |eapply(floating_result_views _ HardwareArithmetic.fp32_witness_hardware);apply eval_floating_in_reference;eassumption].
Qed.
Theorem coalesced_prefix_generated_views:forall instructions iw context base environment after,
 forallb pure_prefix_instruction instructions=true->coalesced_generated_no_views base environment->
 eval_pure_prefix iw context instructions environment=Returned after->coalesced_generated_no_views base after.
Proof.
 induction instructions as[|instruction rest IH];intros iw context base environment after Pure Original Execute;
 cbn[eval_pure_prefix]in Execute.
 - inversion Execute;subst after;exact Original.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   destruct(eval_pure_instruction iw context instruction environment)as[local|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Execute;try discriminate.
   eapply IH;[exact Tail|eapply coalesced_pure_generated_views;eassumption|exact Execute].
Qed.
Theorem coalesced_integer_view_property_transport:forall base roots first second(P:Memref.memref_descriptor->Prop),
 (forall id descriptor,first id=Some(MemrefBinding descriptor)->P descriptor)->
 (forall id descriptor,In id roots->second id=Some(MemrefBinding descriptor)->P descriptor)->
 coalesced_generated_no_views base second->
 environments_agree_on(coalesced_observation_ids roots base)first second->
 forall id descriptor,second id=Some(MemrefBinding descriptor)->P descriptor.
Proof.
 intros base roots first second P Source Roots Generated Agree id descriptor Known.
 destruct(Nat.lt_ge_cases id base)as[Below|Above].
 - destruct(in_dec Nat.eq_dec id roots)as[Root|Original];[eapply Roots;eassumption|].
   apply Source with(id:=id);rewrite(Agree id ltac:(apply coalesced_observation_ids_spec;auto));exact Known.
 - exfalso;exact(Generated id(MemrefBinding descriptor)ltac:(lia)Known).
Qed.
