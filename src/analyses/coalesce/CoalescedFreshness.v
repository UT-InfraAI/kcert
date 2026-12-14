(** Fresh macro identities survive caller entry and structured saved environments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.IterationFootprints execution.StructuredControlFrame coalesce.CoalescedSetup.
Import ListNotations.
Lemma coalesced_absent_above_weaken:forall first second environment,
 (first<=second)%nat->environment_absent_above first environment->environment_absent_above second environment.
Proof. intros first second environment Bound Absent id Later;apply Absent;lia. Qed.
Lemma coalesced_bind_fresh_scope:forall bound environment result value after,
 (result<bound)%nat->environment_absent_above bound environment->bind_fresh environment result value=Returned after->
 environment_absent_above bound after.
Proof.
 intros bound environment result value after Result Absent Bound id Later.
 rewrite(bind_fresh_frame _ _ _ _ _ Bound)by lia;apply Absent;exact Later.
Qed.
Theorem coalesced_attributions_scope:forall declarations bound environment instances owner after,
 identities_below bound(map attribution_identity declarations)->environment_absent_above bound environment->
 bind_attributions environment declarations instances owner=Returned after->environment_absent_above bound after.
Proof.
 induction declarations as[|declaration rest IH];intros bound environment instances owner after Ids Absent Bound;
 cbn[bind_attributions]in Bound.
 - inversion Bound;subst after;exact Absent.
 - inversion Ids as[|head tail Here Later];subst head tail.
   destruct(lookup_instance instances(attribution_key declaration owner))as[instance|]eqn:Instance;[|discriminate].
   destruct(bind_fresh environment(attribution_identity declaration)(attribution_binding declaration(instance_reservation instance)))
   as[middle|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Bound;try discriminate.
   eapply IH;[exact Later|eapply coalesced_bind_fresh_scope;eassumption|exact Bound].
Qed.
Theorem coalesced_setup_bindings_frame:forall groups base physical,
 environment_frame_property(coalesced_setup_bindings groups base physical).
Proof.
 intros groups base physical before after Existing[Groups[Thread Slot]].
 split;[apply Existing;exact Groups|];split;[apply Existing;exact Thread|apply Existing;exact Slot].
Qed.
Definition coalesced_root_bindings roots(initial:runtime_environment)environment:=forall id,
 In id roots->environment id=initial id.
Lemma coalesced_root_bindings_frame:forall roots initial,
 (forall id,In id roots->exists value,initial id=Some value)->
 environment_frame_property(coalesced_root_bindings roots initial).
Proof.
 intros roots initial Present before after Existing Roots id Member.
 destruct(Present id Member)as[value Value];rewrite Value;apply Existing;rewrite(Roots id Member);exact Value.
Qed.
