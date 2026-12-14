(** Agreement on checked source identities includes values and absent bindings.
    Unused source temporaries can differ between two region entry environments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import execution.BoundedStructured.
Import ListNotations.
Definition environments_agree_in_scope (scope:nat->Prop) (first second:runtime_environment) :=
  forall id,scope id -> first id=second id.
Definition identities_in_scope (scope:nat->Prop) ids := Forall (fun id=>scope id) ids.
Lemma environments_agree_in_scope_refl : forall scope env,environments_agree_in_scope scope env env.
Proof. intros scope env id H;reflexivity. Qed.
Lemma environments_agree_in_scope_sym : forall scope first second,
  environments_agree_in_scope scope first second -> environments_agree_in_scope scope second first.
Proof. intros scope first second H id Hi;symmetry;apply H;exact Hi. Qed.
Lemma environments_agree_in_scope_trans : forall scope first second third,
  environments_agree_in_scope scope first second -> environments_agree_in_scope scope second third ->
  environments_agree_in_scope scope first third.
Proof. intros scope first second third Hfirst Hsecond id Hi;rewrite (Hfirst _ Hi),(Hsecond _ Hi);reflexivity. Qed.

Lemma scoped_lookup_scalar : forall scope first second id,
  environments_agree_in_scope scope first second -> scope id -> lookup_scalar first id=lookup_scalar second id.
Proof. intros;unfold lookup_scalar;rewrite (H _ H0);reflexivity. Qed.
Lemma scoped_lookup_binding : forall scope first second id,
  environments_agree_in_scope scope first second -> scope id -> lookup_binding first id=lookup_binding second id.
Proof. intros;unfold lookup_binding;rewrite (H _ H0);reflexivity. Qed.
Lemma scoped_lookup_view : forall scope first second id,
  environments_agree_in_scope scope first second -> scope id -> lookup_runtime_view first id=lookup_runtime_view second id.
Proof. intros;unfold lookup_runtime_view;rewrite (H _ H0);reflexivity. Qed.
Lemma scoped_lookup_scalars : forall ids scope first second,
  environments_agree_in_scope scope first second -> identities_in_scope scope ids -> lookup_scalars first ids=lookup_scalars second ids.
Proof.
  induction ids as [|id rest IH];intros scope first second Henv Hids;[reflexivity|].
  inversion Hids;subst;cbn [lookup_scalars];rewrite (Henv _ H1),(IH scope first second Henv H2);reflexivity.
Qed.
Lemma scoped_lookup_bindings : forall ids scope first second,
  environments_agree_in_scope scope first second -> identities_in_scope scope ids -> lookup_bindings first ids=lookup_bindings second ids.
Proof.
  induction ids as [|id rest IH];intros scope first second Henv Hids;[reflexivity|].
  inversion Hids;subst;cbn [lookup_bindings];rewrite (Henv _ H1),(IH scope first second Henv H2);reflexivity.
Qed.
Theorem scoped_bind_fresh : forall scope first second id value local,
  environments_agree_in_scope scope first second -> scope id -> bind_fresh first id value=Returned local ->
  exists after,bind_fresh second id value=Returned after /\ environments_agree_in_scope scope local after.
Proof.
  intros scope first second id value local Hagree Hid E;unfold bind_fresh in E.
  destruct (first id) as [binding|] eqn:Efirst;[discriminate|].
  inversion E;subst local.
  exists (fun other=>if Nat.eqb other id then Some value else second other);split.
  - unfold bind_fresh;rewrite <-(Hagree _ Hid),Efirst;reflexivity.
  - intros other Hother;destruct (Nat.eqb other id);[reflexivity|apply Hagree;exact Hother].
Qed.

Definition scoped_structured_region scope region:=identities_in_scope scope(structured_region_identities region).
Definition scoped_structured_instruction scope instruction:=identities_in_scope scope(structured_instruction_identities instruction).
Lemma scoped_structured_do:forall scope instruction following,
 scoped_structured_region scope(RegionDo instruction following)<->
 scoped_structured_instruction scope instruction/\scoped_structured_region scope following.
Proof. intros;unfold scoped_structured_region,scoped_structured_instruction,identities_in_scope;
 cbn[structured_region_identities];apply Forall_app. Qed.
