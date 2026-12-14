(** Exact parent facts identify every existing binding. Agreement on the
    admitted names therefore transfers its actual value to the worker. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
Import ListNotations.

Lemma admission_lookup_name_member:forall facts id fact,
 admission_lookup facts id=Some fact->In id(map fst facts).
Proof.
 induction facts as[|[key known]following IH];intros id fact Lookup;[discriminate|].
 cbn[admission_lookup]in Lookup;cbn[map fst In].
 destruct(Nat.eqb id key)eqn:Same.
 - apply Nat.eqb_eq in Same;left;symmetry;exact Same.
 - right;eapply IH;exact Lookup.
Qed.

Theorem actual_admitted_parent_binding_agrees:forall iw cfg owner base facts source worker id value,
 admission_environment_models iw cfg owner base facts source->environments_agree_on(map fst facts)source worker->
 source id=Some value->worker id=Some value.
Proof.
 intros iw cfg owner base facts source worker id value Models Agree Known.
 assert(Member:In id(map fst facts)).
 { specialize(Models id);destruct(admission_lookup facts id)as[fact|]eqn:Lookup.
   - eapply admission_lookup_name_member;exact Lookup.
   - congruence. }
 rewrite <-(Agree id Member);exact Known.
Qed.
