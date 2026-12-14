(** * Modeled block barrier requirements
    Capability data do not establish physical device or compiler conformance. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar.
Import ListNotations.

Record barrier_capabilities := {
  block_barrier_supported : bool;
  barrier_workgroup_visibility : bool;
  barrier_global_visibility : bool;
}.
Definition barrier_capabilities_check (c : barrier_capabilities) :=
  block_barrier_supported c && barrier_workgroup_visibility c && barrier_global_visibility c.
Definition barrier_capabilities_satisfy (c : barrier_capabilities) : Prop :=
  block_barrier_supported c = true /\ barrier_workgroup_visibility c = true /\ barrier_global_visibility c = true.
Lemma barrier_capabilities_check_spec : forall c,
  barrier_capabilities_check c = true <-> barrier_capabilities_satisfy c.
Proof. intros. unfold barrier_capabilities_check, barrier_capabilities_satisfy. rewrite !Bool.andb_true_iff. tauto. Qed.

Record barrier_operation := {
  barrier_site : N;
  barrier_operand_types : list scalar_type;
  barrier_result_types : list scalar_type;
  barrier_properties : list string;
}.
Definition barrier_declaration_check (o : barrier_operation) :=
  match barrier_operand_types o, barrier_result_types o, barrier_properties o with
  | [], [], [] => true | _, _, _ => false end.
Lemma barrier_declaration_check_spec : forall o,
  barrier_declaration_check o = true <->
  barrier_operand_types o = [] /\ barrier_result_types o = [] /\ barrier_properties o = [].
Proof.
  intros [s operands results properties]. unfold barrier_declaration_check; cbn.
  destruct operands, results, properties; split; intros H; try discriminate; intuition discriminate.
Qed.
(** A grid barrier: no operands or results, and the single property ["grid"]. Its semantics is
    [spec/machine/GridRelease.v]; the collective machine of [spec/machine/Barrier.v] never steps it. *)
Definition barrier_grid_properties : list string := ["grid"%string].
Definition barrier_grid_check (o : barrier_operation) :=
  match barrier_operand_types o, barrier_result_types o, barrier_properties o with
  | [], [], [p] => String.eqb p "grid" | _, _, _ => false end.
Lemma barrier_grid_check_spec : forall o,
  barrier_grid_check o = true <->
  barrier_operand_types o = [] /\ barrier_result_types o = [] /\ barrier_properties o = barrier_grid_properties.
Proof.
  intros [s operands results properties]. unfold barrier_grid_check; cbn.
  destruct operands, results; [|split; intros H; try discriminate; intuition discriminate..].
  destruct properties as [|p [|q rest]]; split; intros H; try discriminate; try (intuition discriminate).
  - apply String.eqb_eq in H; subst p; auto.
  - destruct H as [_ [_ H]]; injection H as ->; reflexivity.
Qed.
