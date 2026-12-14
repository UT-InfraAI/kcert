(** * Exact SSA environment agreement below a checked identity bound.
    Generated bindings above the bound cannot change original operands. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
Import ListNotations.

Definition environments_agree_below bound (first second:runtime_environment) :=
  forall id,(id<bound)%nat -> first id=second id.
Definition identities_below bound ids := Forall (fun id=>(id<bound)%nat) ids.
Lemma environments_agree_below_refl : forall bound env,environments_agree_below bound env env.
Proof. intros bound env id H;reflexivity. Qed.
Lemma environments_agree_below_sym : forall bound first second,
  environments_agree_below bound first second -> environments_agree_below bound second first.
Proof. intros bound first second H id Hi;symmetry;apply H;exact Hi. Qed.
Lemma environments_agree_below_trans : forall bound first second third,
  environments_agree_below bound first second -> environments_agree_below bound second third ->
  environments_agree_below bound first third.
Proof. intros bound first second third Hfirst Hsecond id Hi;rewrite (Hfirst _ Hi),(Hsecond _ Hi);reflexivity. Qed.

Lemma bounded_lookup_scalar : forall bound first second id,
  environments_agree_below bound first second -> (id<bound)%nat -> lookup_scalar first id=lookup_scalar second id.
Proof. intros;unfold lookup_scalar;rewrite (H _ H0);reflexivity. Qed.
Lemma bounded_lookup_binding : forall bound first second id,
  environments_agree_below bound first second -> (id<bound)%nat -> lookup_binding first id=lookup_binding second id.
Proof. intros;unfold lookup_binding;rewrite (H _ H0);reflexivity. Qed.
Lemma bounded_lookup_view : forall bound first second id,
  environments_agree_below bound first second -> (id<bound)%nat -> lookup_runtime_view first id=lookup_runtime_view second id.
Proof. intros;unfold lookup_runtime_view;rewrite (H _ H0);reflexivity. Qed.
Lemma bounded_lookup_scalars : forall ids bound first second,
  environments_agree_below bound first second -> identities_below bound ids -> lookup_scalars first ids=lookup_scalars second ids.
Proof.
  induction ids as [|id rest IH];intros bound first second Henv Hids;[reflexivity|].
  inversion Hids;subst;cbn [lookup_scalars];rewrite (Henv _ H1),(IH bound first second Henv H2);reflexivity.
Qed.
Lemma bounded_lookup_bindings : forall ids bound first second,
  environments_agree_below bound first second -> identities_below bound ids -> lookup_bindings first ids=lookup_bindings second ids.
Proof.
  induction ids as [|id rest IH];intros bound first second Henv Hids;[reflexivity|].
  inversion Hids;subst;cbn [lookup_bindings];rewrite (Henv _ H1),(IH bound first second Henv H2);reflexivity.
Qed.
Theorem bounded_bind_fresh : forall bound first second id value local,
  environments_agree_below bound first second -> (id<bound)%nat -> bind_fresh first id value=Returned local ->
  exists after,bind_fresh second id value=Returned after /\ environments_agree_below bound local after.
Proof.
  intros bound first second id value local Hagree Hid E;unfold bind_fresh in E.
  destruct (first id) as [binding|] eqn:Efirst;[discriminate|].
  inversion E;subst local.
  exists (fun other=>if Nat.eqb other id then Some value else second other);split.
  - unfold bind_fresh;rewrite <-(Hagree _ Hid),Efirst;reflexivity.
  - intros other Hother;destruct (Nat.eqb other id);[reflexivity|apply Hagree;exact Hother].
Qed.
Theorem fresh_binding_preserves_below : forall bound env id value after,
  (bound<=id)%nat -> bind_fresh env id value=Returned after -> environments_agree_below bound env after.
Proof.
  intros bound env id value after Hbound E other Hother;symmetry;apply (bind_fresh_frame _ _ _ _ _ E);lia.
Qed.
