(** * Affine row facts remain independent of the column coordinate.
    Constants and scalar arithmetic preserve a zero column coefficient.
    The row seed therefore supplies the inner-loop rebind premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Analyses Require Import memory.IndexProvenance mapping.NestedOwnership mapping.NestedIndexOwnership.
Import ListNotations.
Open Scope Z_scope.
Lemma affine_column_free_lookup : forall facts id expression,
  affine_column_freeb facts=true -> affine_lookup facts id=Some expression -> affine_column expression=0.
Proof.
  intros facts id expression H E;unfold affine_column_freeb in H.
  apply forallb_forall with (x:=(id,expression)) in H;[cbn in H;apply Z.eqb_eq;exact H|eapply affine_lookup_member;exact E].
Qed.
Lemma derive_affine_binary_column_free : forall facts opcode first second expression,
  affine_column_freeb facts=true -> derive_affine_binary facts opcode first second=Some expression -> affine_column expression=0.
Proof.
  intros facts opcode first second expression H E;unfold derive_affine_binary in E.
  destruct (affine_lookup facts first) as [lhs|] eqn:El;[|discriminate].
  destruct (affine_lookup facts second) as [rhs|] eqn:Er;[|discriminate].
  pose proof (affine_column_free_lookup _ _ _ H El) as Hl;pose proof (affine_column_free_lookup _ _ _ H Er) as Hr.
  destruct opcode;try discriminate;try (inversion E;subst;cbn;rewrite Hl,Hr;ring).
  unfold affine_multiply in E;destruct (affine_constantb lhs);[inversion E;subst;cbn;rewrite Hr;ring|].
  destruct (affine_constantb rhs);[inversion E;subst;cbn;rewrite Hl;ring|discriminate].
Qed.
Lemma derive_affine_scalar_column_free : forall facts operation operands expression,
  affine_column_freeb facts=true -> derive_affine_scalar facts operation operands=Some expression -> affine_column expression=0.
Proof.
  intros facts operation operands expression H E;unfold derive_affine_scalar in E.
  destruct (scalar_result operation);[discriminate|].
  destruct (scalar_instruction operation);try discriminate.
  - destruct operands;[inversion E;reflexivity|discriminate].
  - destruct operands as [|first [|second [|extra tail]]];try discriminate.
    eapply derive_affine_binary_column_free;eassumption.
Qed.
Theorem affine_instruction_column_free : forall facts instruction,
  affine_column_freeb facts=true -> affine_column_freeb (affine_instruction_facts facts instruction)=true.
Proof.
  intros facts instruction H;destruct instruction;cbn [affine_instruction_facts];try exact H.
  destruct (derive_affine_scalar facts operation operands) as [expression|] eqn:E;[|exact H].
  unfold affine_column_freeb;cbn [forallb snd];rewrite (derive_affine_scalar_column_free _ _ _ _ H E);cbn;exact H.
Qed.
Theorem affine_prefix_column_free : forall prefix facts,
  affine_column_freeb facts=true -> affine_column_freeb (affine_prefix_facts facts prefix)=true.
Proof.
  induction prefix as [|instruction following IH];intros facts H;[exact H|].
  cbn [affine_prefix_facts];apply IH;apply affine_instruction_column_free;exact H.
Qed.
Theorem nested_row_affine_column_free : forall ids prefix setup,
  affine_column_freeb (nested_row_affine ids prefix setup)=true.
Proof.
  intros ids prefix setup;unfold nested_row_affine;apply affine_prefix_column_free.
  unfold nested_row_seed,affine_column_freeb;cbn [forallb snd affine_column affine_row_index Z.eqb];
    change (affine_column_freeb (nested_prefix_affine prefix)=true).
  unfold nested_prefix_affine;apply affine_prefix_column_free;reflexivity.
Qed.
