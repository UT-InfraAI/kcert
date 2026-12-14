(** * Numerical observations survive the projection to caller allocations
    when every observed slot lies in a listed caller allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource FloatingObservation NumericalObservation.
Import ListNotations.

Definition caller_listedb input id := existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input).
Lemma lookup_allocation_listed : forall entries id allocation,
  lookup_allocation entries id=Some allocation -> existsb (fun entry=>Nat.eqb id (entry_identity entry)) entries=true.
Proof.
  induction entries as [|entry rest IH];intros id allocation Lookup;cbn in Lookup|-*;[discriminate|].
  destruct (Nat.eqb id (entry_identity entry));[reflexivity|exact (IH _ _ Lookup)].
Qed.
Theorem caller_projection_numerical : forall order slots budget input left right,
  (forall slot,In slot slots -> caller_listedb input (output_allocation slot)=true) ->
  numerical_memory_observation order slots budget left right ->
  numerical_memory_observation order slots budget (caller_result input left) (caller_result input right).
Proof.
  intros order slots budget input left right Listed [Headers [Frame Observe]].
  split;[|split].
  - intros id;unfold caller_result;destruct (existsb _ _);[apply Headers|exact I].
  - intros id address Outside;unfold caller_result;destruct (existsb _ _);[apply Frame,Outside|exact I].
  - intros slot Inside;destruct (Observe slot Inside) as [x [y [Left [Right Bound]]]].
    exists x,y;unfold floating_slot_value,caller_result in *.
    pose proof (Listed slot Inside) as L;unfold caller_listedb in L;rewrite L;auto.
Qed.
