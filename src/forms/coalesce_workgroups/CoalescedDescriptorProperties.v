(** Pure address prefixes preserve properties of every integer memref descriptor. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationFootprints coalesce.CoalescedMacroProgress.
Import ListNotations.
Definition coalesced_descriptor_property (P:memref_descriptor->Prop)(environment:runtime_environment):=
 forall id descriptor,environment id=Some(MemrefBinding descriptor)->P descriptor.
Lemma coalesced_descriptor_bind_scalar:forall P environment result value after,
 coalesced_descriptor_property P environment->(forall descriptor,value<>MemrefBinding descriptor)->
 bind_fresh environment result value=Returned after->coalesced_descriptor_property P after.
Proof.
 intros P environment result value after Property Scalar Bound id descriptor Known.
 destruct(Nat.eq_dec id result)as[Same|Different].
 - subst id;rewrite(bind_fresh_lookup _ _ _ _ Bound)in Known;inversion Known;subst value.
   exfalso;exact(Scalar descriptor eq_refl).
 - rewrite(bind_fresh_frame _ _ _ _ _ Bound Different)in Known;eapply Property;exact Known.
Qed.
Theorem coalesced_pure_descriptor_property:forall iw context instruction P environment after,
 pure_prefix_instruction instruction=true->coalesced_descriptor_property P environment->
 eval_pure_instruction iw context instruction environment=Returned after->coalesced_descriptor_property P after.
Proof.
 intros iw context instruction P environment after Pure Property Execute.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;
 unfold eval_pure_instruction in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 all:try(destruct context;[discriminate|]).
 all:repeat match type of Execute with
 |context[bind_execution ?outcome _]=>lazymatch outcome with
 |bind_fresh _ _ _=>fail
 |_=>let payload:=fresh "payload" in let reason:=fresh "reason" in let Equation:=fresh "Equation" in
 destruct outcome as[payload|reason| |reason|reason]eqn:Equation;cbn[bind_execution]in Execute;try discriminate end end.
 all:eapply coalesced_descriptor_bind_scalar;[exact Property| |exact Execute];try(intros;discriminate).
 intros descriptor;eapply eval_floating_no_memref;eassumption.
Qed.
Theorem coalesced_prefix_descriptor_property:forall instructions iw context P environment after,
 forallb pure_prefix_instruction instructions=true->coalesced_descriptor_property P environment->
 eval_pure_prefix iw context instructions environment=Returned after->coalesced_descriptor_property P after.
Proof.
 induction instructions as[|instruction rest IH];intros iw context P environment after Pure Property Execute;
 cbn[eval_pure_prefix]in Execute.
 - inversion Execute;subst after;exact Property.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   destruct(eval_pure_instruction iw context instruction environment)as[local|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Execute;try discriminate.
   eapply IH;[exact Tail|eapply coalesced_pure_descriptor_property;eassumption|exact Execute].
Qed.
Theorem coalesced_history_descriptor_property:forall iw context instructions following initial expected types rest control P,
 forallb pure_prefix_instruction instructions=true->coalesced_descriptor_property P initial->
 coalesced_macro_history iw context instructions following initial expected types rest control->
 match control with ThreadRunning _ _ _ environment _=>coalesced_descriptor_property P environment|ThreadFinished=>True end.
Proof.
 intros iw context instructions following initial expected types rest control P Pure Property
 [done[remaining[environment[Syntax[Remaining[Execute Shape]]]]]];subst control;cbn.
 rewrite Syntax,forallb_app in Pure;apply andb_true_iff in Pure as[Done Tail].
 exact(coalesced_prefix_descriptor_property done iw context P initial environment Done Property Execute).
Qed.
