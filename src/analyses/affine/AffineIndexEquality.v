(** * Checked equality of source-derived affine memory indices.
    The runtime model retains modular index arithmetic. Equal affine facts
    give equal stored scalar bits at either index width, including wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import memory.IndexProvenance.
Import ListNotations.

Definition affine_index_equalb first second :=
  Z.eqb (affine_row first) (affine_row second) && Z.eqb (affine_column first) (affine_column second) &&
    Z.eqb (affine_constant first) (affine_constant second).
Theorem affine_index_equalb_spec : forall first second,affine_index_equalb first second=true <-> first=second.
Proof.
  intros [fr fc fk] [sr sc sk];unfold affine_index_equalb;cbn.
  rewrite !Bool.andb_true_iff,!Z.eqb_eq;split.
  - intros [[-> ->] ->];reflexivity.
  - intros H;inversion H;auto.
Qed.
Definition affine_identity_equal_check facts first second :=
  Nat.eqb first second || match affine_lookup facts first,affine_lookup facts second with
    | Some lhs,Some rhs=>affine_index_equalb lhs rhs | _,_=>false end.
Theorem affine_identity_equal_check_sound : forall facts first second iw row column env,
  affine_identity_equal_check facts first second=true -> affine_environment_models iw row column facts env ->
  env first=env second.
Proof.
  intros facts first second iw row column env H Henv;unfold affine_identity_equal_check in H.
  apply Bool.orb_true_iff in H as [H|H].
  - apply Nat.eqb_eq in H;subst;reflexivity.
  - destruct (affine_lookup facts first) as [lhs|] eqn:El;[|discriminate].
    destruct (affine_lookup facts second) as [rhs|] eqn:Er;[|discriminate].
    apply affine_index_equalb_spec in H;subst rhs.
    rewrite (Henv first lhs (affine_lookup_member _ _ _ El)),(Henv second lhs (affine_lookup_member _ _ _ Er));reflexivity.
Qed.
Fixpoint affine_indices_equal_check facts first second := match first,second with
  | [],[]=>true
  | id::ids,other::others=>affine_identity_equal_check facts id other && affine_indices_equal_check facts ids others
  | _,_=>false end.
Theorem affine_indices_equal_check_sound : forall first second facts iw row column env,
  affine_indices_equal_check facts first second=true -> affine_environment_models iw row column facts env ->
  lookup_scalars env first=lookup_scalars env second.
Proof.
  induction first as [|id ids IH];intros [|other others] facts iw row column env H Henv;cbn in H;try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in H as [Hfirst Hrest];cbn [lookup_scalars].
  rewrite (affine_identity_equal_check_sound _ _ _ _ _ _ _ Hfirst Henv),(IH _ _ _ _ _ _ Hrest Henv);reflexivity.
Qed.
Definition affine_memory_instruction_check facts first second := match first,second with
  | LoadInstruction result view indices,LoadInstruction other_result other_view other_indices=>
      Nat.eqb result other_result && Nat.eqb view other_view && affine_indices_equal_check facts indices other_indices
  | StoreInstruction view value indices,StoreInstruction other_view other_value other_indices=>
      Nat.eqb view other_view && Nat.eqb value other_value && affine_indices_equal_check facts indices other_indices
  | _,_=>false end.
Theorem affine_memory_instruction_check_sound : forall facts first second iw row column env cfg context fuel run memory,
  affine_memory_instruction_check facts first second=true -> affine_environment_models iw row column facts env ->
  eval_instruction_in_context iw cfg context fuel run first env memory=
    eval_instruction_in_context iw cfg context fuel run second env memory.
Proof.
  intros facts first second iw row column env cfg context fuel run memory H Henv.
  destruct first;destruct second;cbn [affine_memory_instruction_check] in H;try discriminate.
  all:apply Bool.andb_true_iff in H as [Hp Hindices];apply Bool.andb_true_iff in Hp as [Hfirst Hsecond];
    apply Nat.eqb_eq in Hfirst;apply Nat.eqb_eq in Hsecond;subst;
    unfold eval_instruction_in_context;rewrite (affine_indices_equal_check_sound _ _ _ _ _ _ _ Hindices Henv);reflexivity.
Qed.
