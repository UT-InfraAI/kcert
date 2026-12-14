(** Original SSA observations exclude the root scratch descriptors that change layout. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedIRRewrite coalesce.CoalescedIdentityTransport readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Definition coalesced_observation_ids scratch bound:=filter(fun id=>negb(coalesced_scratch_id scratch id))(seq 0 bound).
Lemma coalesced_scratch_id_spec:forall scratch id,
 coalesced_scratch_id scratch id=true<->In id scratch.
Proof.
 intros;unfold coalesced_scratch_id;rewrite existsb_exists;split.
 - intros[other[Member Equal]];apply Nat.eqb_eq in Equal;congruence.
 - intros Member;exists id;split;[exact Member|apply Nat.eqb_refl].
Qed.
Theorem coalesced_observation_ids_spec:forall scratch bound id,
 In id(coalesced_observation_ids scratch bound)<->(id<bound)%nat /\~In id scratch.
Proof.
 intros;unfold coalesced_observation_ids;rewrite filter_In,in_seq,negb_true_iff.
 split.
 - intros[[Lower Upper]Absent];split;[lia|intro Member;apply coalesced_scratch_id_spec in Member;congruence].
 - intros[Upper Absent];split;[lia|].
   destruct(coalesced_scratch_id scratch id)eqn:Known;[apply coalesced_scratch_id_spec in Known;contradiction|reflexivity].
Qed.
Theorem coalesced_scalar_ids_sound:forall scratch ids,
 coalesced_scalar_ids scratch ids=true->forall id,In id ids->~In id scratch.
Proof.
 intros scratch ids Checked id Member;unfold coalesced_scalar_ids in Checked.
 apply forallb_forall with(x:=id)in Checked;[|exact Member];apply negb_true_iff in Checked.
 intro Present;apply coalesced_scratch_id_spec in Present;congruence.
Qed.
Theorem coalesced_scalar_ids_observed:forall scratch bound ids,
 identities_below bound ids->coalesced_scalar_ids scratch ids=true->
 forall id,In id ids->In id(coalesced_observation_ids scratch bound).
Proof.
 intros scratch bound ids Bounded Safe id Member;apply coalesced_observation_ids_spec;split.
 - apply Forall_forall with(x:=id)in Bounded;assumption.
 - eapply coalesced_scalar_ids_sound;eassumption.
Qed.
Theorem coalesced_bind_runtime_values_transport:forall ids observations first second values local,
 (forall id,In id ids->In id observations)->environments_agree_on observations first second->
 bind_runtime_values first ids values=Returned local->
 exists after,bind_runtime_values second ids values=Returned after /\environments_agree_on observations local after.
Proof.
 induction ids as[|id rest IH];intros observations first second[|value values]local Included Agree Bound;
 cbn[bind_runtime_values]in Bound|-*;try discriminate.
 - inversion Bound;subst local;exists second;auto.
 - destruct(bind_fresh first id value)as[middle|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Bound;try discriminate.
   destruct(coalesced_agree_bind_fresh _ _ _ _ _ _ Agree(Included id(or_introl eq_refl))Bind)as[next[Next Related]].
   rewrite Next;cbn[bind_execution].
   eapply IH;[intros other Member;apply Included;now right|exact Related|exact Bound].
Qed.
Theorem coalesced_lookup_scalars_transport:forall observations ids first second,
 (forall id,In id ids->In id observations)->environments_agree_on observations first second->
 lookup_scalars first ids=lookup_scalars second ids.
Proof. intros;apply readset_lookup_scalars;intros id Member;apply H0,H,Member. Qed.
Theorem coalesced_lookup_bindings_transport:forall observations ids first second,
 (forall id,In id ids->In id observations)->environments_agree_on observations first second->
 lookup_bindings first ids=lookup_bindings second ids.
Proof. intros;apply readset_lookup_bindings;intros id Member;apply H0,H,Member. Qed.
